import Conjectures.Goldbach.Anon16Fermat5p19.PlaceGamma
import Conjectures.Goldbach.Anon16Fermat5p19.StripFubini
import Conjectures.Goldbach.Anon16Fermat5p19.DigammaBound
import Conjectures.Goldbach.Anon16Fermat5p19.EulerNorm
import Conjectures.Goldbach.Anon16Fermat5p19.ArchTotal
import Conjectures.Goldbach.Anon16Fermat5p19.ArchNumeric
import Conjectures.Goldbach.Anon16Fermat5p19.OddIntegral
import Conjectures.Goldbach.Anon16Fermat5p19.RootSignature
import Conjectures.Goldbach.Anon16Fermat5p19.C19Dirichlet

section
namespace Fermat519.Euler
open NumberField NumberField.InfinitePlace Fermat519.Mixed Fermat519.Strip Fermat519.Analytic
open Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {s D : ℝ}

theorem gamma19 (hR : nrRealPlaces K = 1) (hC : nrComplexPlaces K = 9) (z : ℂ) :
    gammaProd K z = placeGamma 1 z * placeGamma 2 z ^ 9 := by
  rw [gammaProd,prod_eq_prod_mul_prod]
  simp_rw [mult_isReal,mult_isComplex,
    Finset.prod_const,Finset.card_univ]
  change placeGamma 1 z ^ nrRealPlaces K * placeGamma 2 z ^ nrComplexPlaces K = _
  rw [hR,hC,pow_one]

theorem normInv_base {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖(1 / (a:ℂ)) ^ z‖ = exp (-(z.re*log a)) := by
  rw [one_div,← Complex.ofReal_inv,Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr ha),
    Real.rpow_def_of_pos (inv_pos.mpr ha),Real.log_inv,neg_mul,mul_comm (log a)]

theorem placeNorm1 (z : ℂ) :
    ‖placeGamma 1 z‖ = (2:ℝ)⁻¹ * (exp (-(z.re/2*log π)) * ‖Complex.Gamma (z/2)‖) := by
  simp only [placeGamma,Nat.cast_one,mul_one,one_mul,norm_mul,norm_inv,Complex.norm_ofNat,
    normInv_base Real.pi_pos,Complex.div_ofNat_re]

theorem placeNorm2 (z : ℂ) :
    ‖placeGamma 2 z‖ = (2:ℝ)⁻¹ * (exp (-(z.re*log (2*π))) * ‖Complex.Gamma z‖) := by
  have he : (2:ℂ)*z/2 = z := by ring
  simp only [placeGamma,Nat.cast_ofNat,he,mul_comm π (2:ℝ),norm_mul,norm_inv,Complex.norm_ofNat,
    normInv_base (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos)]

theorem norm_disc (hd : 0 < D) (z : ℂ) :
    ‖(↑(Real.sqrt D):ℂ) ^ z‖ = exp (z.re/2*log D) := by
  have hh := Real.sqrt_pos.mpr hd
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hh,Real.rpow_def_of_pos hh,Real.log_sqrt hd.le]
  congr 1;ring

theorem gamma_norm (hs : 0 < s) :
    ‖Complex.Gamma (s:ℂ)‖ = exp (log (Gamma s)) := by
  rw [Complex.Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Gamma_pos_of_pos hs),
    Real.exp_log (Gamma_pos_of_pos hs)]

theorem half_h (s t : ℝ) : atHeight t s / 2 = atHeight (t/2) (s/2) := by
  unfold atHeight
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

theorem gamma_discriminant (hR : nrRealPlaces K = 1) (hC : nrComplexPlaces K = 9)
    (hd : 0 < D) (hs : 0 < s) (t : ℝ) :
    ‖(↑(Real.sqrt D):ℂ) ^ (atHeight t s)‖ * ‖gammaProd K (atHeight t s)‖ =
      exp (archReal D s - 10*log 2 + archLog s t) := by
  have hr : exp (-(10*log 2)) = (2:ℝ)⁻¹ ^ 10 := by
    rw [exp_neg,show (10:ℝ)=↑(10:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num),inv_pow]
  have h9 (x : ℝ) : exp (9*x) = exp x ^ 9 := by
    simpa using Real.exp_nat_mul x 9
  rw [gamma19 hR hC,norm_mul,norm_pow,placeNorm1,placeNorm2,norm_disc hd,
    atHeight_re,half_h,archReal]
  rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,show -(9*s*log (2*π))=9*(-(s*log (2*π))) by ring]
  simp only [Real.exp_add,hr,h9,mul_pow]
  have hh := gamma_archLog hs t
  rw [gamma_norm (by positivity),gamma_norm hs] at hh
  linear_combination ((2:ℝ)⁻¹^10 * exp (s/2*log D) * exp (-(s/2*log π)) *
    exp (-(s*log (2*π)))^9) * hh

end
end Fermat519.Euler
end

section
namespace Fermat519.Euler
open NumberField NumberField.InfinitePlace Fermat519.Mixed Fermat519.Strip Fermat519.Analytic
open Real
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable {s D b c L : ℝ} {C : ℂ} {χ : ClassGroup (𝓞 K) →* ℂ}

def offset (D : ℝ) (C : ℂ) (s : ℝ) := log ‖C‖ + (archReal D s - 10*log 2)

theorem offset_deriv (D : ℝ) (C : ℂ) (hb : 0 < b) :
    HasDerivAt (offset D C) (archSlope D b) b :=
  ((archReal_hasDerivAt D hb).sub_const (10*log 2)).const_add (log ‖C‖)

def completion (χ : ClassGroup (𝓞 K) →* ℂ) (D : ℝ) (C z : ℂ) :=
  C * (↑(Real.sqrt D):ℂ)^z * gammaProd K z * (∑' I, euler χ z I)

theorem completion_boundary (hR : nrRealPlaces K = 1) (hC : nrComplexPlaces K = 9)
    (hd : 0 < D) (hn : C ≠ 0) (hq : ∀ g, χ g ^ 2 = 1) (hs : 1 < s) (t : ℝ)
    (hsum : Summable (euler χ (atHeight t s))) :
    ‖completion χ D C (atHeight t s)‖ = exp (rightLog Y (H χ) (offset D C) s t) := by
  rw [completion,norm_mul,norm_mul,norm_mul,mul_assoc ‖C‖,
    gamma_discriminant hR hC hd (by linarith) t,euler_boundary hq hs hsum,rightLog,offset,add_assoc (log ‖C‖)]
  simp only [Real.exp_add,Real.exp_log (norm_pos_iff.mpr hn)]

theorem ideal_fejer (hR : nrRealPlaces K = 1) (hC : nrComplexPlaces K = 9)
    (hd : 0 < D) (hn : C ≠ 0) (hq : ∀ g, χ g ^ 2 = 1)
    (hb : 1 < b) (hL : 0 < L) (hsum : ∀ z : ℂ, 1 < z.re → Summable (euler χ z))
    (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hs : ∀ z : ℂ, ‖F (1-z)‖ = ‖F z‖)
    (hB : ∀ u v : ℝ, ∃ B : ℝ, ∀ z : ℂ, u ≤ z.re → z.re ≤ v → ‖F z‖ ≤ B)
    (he : ∀ z : ℂ, 1 < z.re → F z = completion χ D C z) :
    Summable (termCut Y (H χ) b L) ∧
    (∑' i, termCut Y (H χ) b L i) ≤
      archSlope D b + ∫ x, bulk b x * (1-(1+tanh ((b-1/2)*x))*tent L x) ∂posMeasure := by
  let c := (b+1)/2
  have hc : c < b := by unfold c;linarith
  have h1 : 1 < (c:ℂ).re := by rw [Complex.ofReal_re]; unfold c;linarith
  let : Countable (Place K) := places_countable K
  have hh := seriesControl hq (hsum c h1)
  refine ⟨hh.termCut_summable hb hc hL,hecke_fejer hb hc hh hL
    (offset_deriv D C (by linarith)) F hf hs hB ?_⟩
  intro s t hst
  have hz : 1 < (atHeight t s).re := by rwa [atHeight_re]
  rw [he _ hz,completion_boundary hR hC hd hn hq hst t (hsum _ hz)]

end
end Fermat519.Euler
end

section
namespace Fermat519.Euler
open NumberField NumberField.InfinitePlace Fermat519.Mixed Fermat519.Strip Fermat519.Analytic
open Real
open scoped Classical nonZeroDivisors
noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable {D : ℝ} {C : ℂ} {χ : ClassGroup (𝓞 K) →* ℂ}

theorem analytic_upper (hR : nrRealPlaces K = 1) (hC : nrComplexPlaces K = 9)
    (hd : 0 < D) (hD : D ≤ 19^19*2^18) (hn : C ≠ 0) (hq : ∀ g, χ g ^ 2 = 1)
    (hsum : ∀ z : ℂ, 1 < z.re → Summable (euler χ z))
    (F : ℂ → ℂ) (hf : Differentiable ℂ F)
    (hs : ∀ z : ℂ, ‖F (1-z)‖ = ‖F z‖)
    (hB : ∀ u v : ℝ, ∃ B : ℝ, ∀ z : ℂ, u ≤ z.re → z.re ≤ v → ‖F z‖ ≤ B)
    (he : ∀ z : ℂ, 1 < z.re → F z = completion χ D C z) :
    Summable (termCut Y (H χ) (1001/1000) (13*log 2)) ∧
    2*(∑' i, termCut Y (H χ) (1001/1000) (13*log 2) i) < 1387/100 := by
  have hL : 0 < 13*log 2 := by positivity
  obtain ⟨hi,hl⟩ := ideal_fejer hR hC hd hn hq (b:=1001/1000) (by norm_num) hL hsum F hf hs hB he
  refine ⟨hi, (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_lt ?_⟩
  exact (archBound_1001 D (13*log 2) hL integrableOn_x_oddExp integral_x_oddExp).trans_lt
    (arch_numeric hd hD)

end
end Fermat519.Euler
end

section
namespace Fermat519.Euler
open NumberField Fermat519.Mixed Fermat519.Strip Real
open scoped Classical nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem class_upper (pb : PowerBasis ℚ K) (hd : pb.dim = 19)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^19 = 2)
    (he : ¬ Odd (Nat.card (ClassGroup (𝓞 K)))) :
    ∃ χ : ClassGroup (𝓞 K) →* ℂ,
      (∀ I : (Ideal (𝓞 K))⁰, I.val.IsPrime → I.val.absNorm < 8192 →
        χ (ClassGroup.mk0 I) = 1) ∧
      Summable (termCut Y (H χ) (1001/1000) (13*log 2)) ∧
      2*(∑' i, termCut Y (H χ) (1001/1000) (13*log 2) i) < 1387/100 := by
  obtain ⟨hR,hC,hp,hD⟩ := analyticData pb hd b hgen hb
  obtain ⟨χ,F,hsmall,hq,_,hf,hbound,_,hs,hB⟩ := class_hecke pb hd b hgen hb he
  have hn : (classVolume K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (classVolume_pos K).ne'
  refine ⟨χ,hsmall,analytic_upper hR hC hp hD hn hq ?_ F hf hs hB ?_⟩
  · exact fun _ hz => summable_class_ideal χ hq hz
  · exact hbound

end
end Fermat519.Euler
end
