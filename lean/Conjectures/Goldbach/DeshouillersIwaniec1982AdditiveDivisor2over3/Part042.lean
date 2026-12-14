import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part041
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part039
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part037

section
namespace DiAdditiveResearch
open MeasureTheory Set Complex Erdos287 Erdos287.BesselTransform
noncomputable section

/-- The size of either Gamma coefficient in the actual K-series for large
imaginary order. This supplies the half-power beyond the two integrations. -/
theorem gamma_imaginary_decay {y : ℝ} (hy : 1 ≤ y) :
    ‖Complex.Gamma ((y:ℂ)*Complex.I)‖^2 ≤ 4*Real.pi*Real.exp (-(Real.pi*y))/y := by
  have hy0 : 0 < y := by linarith
  have hn : (y:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne') Complex.I_ne_zero
  have h := norm_Gamma_one_add_imag_sq hy0.ne'
  rw [add_comm (1:ℂ),Complex.Gamma_add_one _ hn,norm_mul,norm_mul,Complex.norm_I,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy0,mul_pow] at h
  have hsp := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy0)
  refine (le_of_eq ?_).trans (imaginary_gamma_sinh_prefactor hy).2
  apply (eq_div_iff (mul_ne_zero hy0.ne' hsp.ne')).2
  have h1 := (eq_div_iff hsp.ne').mp h
  apply (mul_left_cancel₀ hy0.ne')
  nlinarith only [h1]

/-- Explicit bound at zero order and throughout the full complementary
range permitted by the level-one spectral support used here. -/
theorem oscillatory_K_small_argument {a b τ v W : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hτ : 0 < τ) (hx : τ*a ≤ 1/100) (hv : v ≠ 0) (N : ℕ)
    (w : ℕ → ℝ → ℂ) (hw0 : Continuous (w 0))
    (hw : ∀ j < N, ∀ t ∈ Icc a b, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc a b))
    (hzero : ∀ j < N, w j a = 0 ∧ w j b = 0) (hW : ∀ t ∈ Icc a b, ‖w N t‖ ≤ W)
    (ν : ℂ) (hν : |ν.re| ≤ 1/2) :
    ‖∫ t in a..b, w 0 t * Complex.exp (((v*t:ℝ):ℂ)*I) * K ν (τ*t)‖ ≤
      ((b-a)*W/|v|^N)*((Real.log (2/(τ*a))+2)*(2/(τ*a))^|ν.re|) := by
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW a (left_mem_Icc.mpr hab))
  refine (oscillatory_K_integral ha hab hτ hv N w hw0 hw hc hzero hW ν).trans ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hab) hW0) (pow_nonneg (abs_nonneg _) _))
  rw [← Erdos287.ClassicalDI.Bessel.realK_abs_order ν.re]
  exact Erdos287.ClassicalDI.Bessel.realK_small_upper (mul_pos hτ ha) hx (abs_nonneg _) hν

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch
open MeasureTheory Set Complex Erdos287.BesselTransform

noncomputable section

set_option maxHeartbeats 700000 in
theorem norm_branchFactor {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ‖branchFactor τ r‖ = ‖Complex.Gamma ((r:ℂ)*I)‖/2 := by
  rw [branchFactor,norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Erdos287.SpectralProbe.norm_Gamma_neg_imag]
  norm_num

set_option maxHeartbeats 700000 in
theorem gamma_two_branch_bound {τ y : ℝ} (hτ : 0 < τ) (A B : ℂ) {D : ℝ}
    (hA : ‖A‖ ≤ D) (hB : ‖B‖ ≤ D) :
    ‖branchFactor τ (-y)*A + branchFactor τ y*B‖ ≤ ‖Complex.Gamma ((y:ℂ)*I)‖*D := by
  have he : ‖branchFactor τ (-y)‖ = ‖Complex.Gamma ((y:ℂ)*I)‖/2 := by
    rw [norm_branchFactor hτ,Complex.ofReal_neg,neg_mul,Erdos287.SpectralProbe.norm_Gamma_neg_imag]
  calc _ ≤ ‖branchFactor τ (-y)*A‖ + ‖branchFactor τ y*B‖ := norm_add_le _ _
       _ ≤ (‖Complex.Gamma ((y:ℂ)*I)‖/2)*D + (‖Complex.Gamma ((y:ℂ)*I)‖/2)*D := by
              rw [norm_mul,norm_mul,he,norm_branchFactor hτ]
              gcongr
       _ = _ := by ring

set_option maxHeartbeats 700000 in
/-- Resonant and off-resonant estimates for the physical K integral
itself, retaining the exponential Gamma decay from the imaginary order. -/
theorem physical_K_decay {τ y : ℝ} (hτ : 0 < τ) (hsmall : 8*τ < 1/4)
    (hy : 1 ≤ y) (v : ℝ) (w w' w'' : ℝ → ℂ) {W : ℝ}
    (hw : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w' (w'' t) t) (hc : ContinuousOn w'' (Icc (1:ℝ) 8))
    (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W ∧ ‖w' t‖ ≤ W ∧ ‖w'' t‖ ≤ W)
    (ha : w 1 = 0 ∧ w' 1 = 0) (hb : w 8 = 0 ∧ w' 8 = 0) :
    let L := ‖∫ t in (1:ℝ)..8, w t*Complex.exp (((v*t:ℝ):ℂ)*I)*K ((y:ℂ)*I) (τ*t)‖
    let C := Real.sqrt (4*Real.pi*Real.exp (-(Real.pi*y))/y)*Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖)
    L ≤ C*(7168*W/Real.sqrt y) ∧
      ((2*y ≤ |v| ∨ 16*|v| ≤ y) → L ≤ C*(291312*W/(|v|+y)^2)) := by
  have hy0 : 0 < y := by linarith
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 1 (by constructor <;> norm_num)).1
  have hs (r : ℝ) := summed_bessel_oscillation (((4*τ:ℝ):ℂ)^2) v r w w' w'' hw hw' hc hW ha hb
  have hg : ‖Complex.Gamma ((y:ℂ)*I)‖ ≤ Real.sqrt (4*Real.pi*Real.exp (-(Real.pi*y))/y) :=
    Real.le_sqrt_of_sq_le (gamma_imaginary_decay hy)
  have hct : ContinuousOn w (Icc (1:ℝ) 8) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  dsimp only
  rw [integrate_physical_K_branches hτ hsmall hy0.ne' v w hct (fun t ht => (hW t ht).1)]
  have htransfer {D : ℝ} (hD : 0 ≤ D)
      (hminus : ‖branchSum τ v (-y) w‖ ≤ D*Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖))
      (hplus : ‖branchSum τ v y w‖ ≤ D*Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖)) :=
    (gamma_two_branch_bound hτ _ _ hminus hplus (y:=y)).trans
       (mul_le_mul_of_nonneg_right hg (mul_nonneg hD (Real.exp_pos _).le))
  constructor
  · have h1 := (hs (-y)).1 (neg_ne_zero.mpr hy0.ne')
    have h2 := (hs y).1 hy0.ne'
    simp only [abs_neg,abs_of_pos hy0] at h1 h2
    exact (htransfer (by positivity) h1 h2).trans_eq (by ring)
  · intro hsep
    have hsum : 0 < |v| + y := add_pos_of_nonneg_of_pos (abs_nonneg _) hy0
    have hr (r : ℝ) (hr : |r| = y) := (hs r).2 (by rwa [hr]) (by rwa [hr])
    have h1 := hr (-y) (by rw [abs_neg,abs_of_pos hy0])
    have h2 := hr y (abs_of_pos hy0)
    simp only [abs_neg,abs_of_pos hy0] at h1 h2
    exact (htransfer (by positivity) h1 h2).trans_eq (by ring)

end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Set Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform
noncomputable section

set_option maxHeartbeats 650000 in
/-- Fixed physical window scaled to [1,8]. The 1/t factor is part of the
amplitude and the modulation changes from v to v*τ. -/
theorem multiplier_normalized {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ)) (v r : ℝ) :
    multOpp (modulateWindow g v).physical r =
    2 * ∫ t in (1:ℝ)..8, (g.physical (τ*t) / (t:ℂ)) *
      Complex.exp ((((v*τ)*t:ℝ):ℂ)*Complex.I) * K (2*spectralOrder r) (τ*t) := by
  let f (x : ℝ) := ((kerK r x/x:ℝ):ℂ)*(modulateWindow g v).physical x
  let F (t : ℝ) := (g.physical (τ*t)/(t:ℂ)) *
    Complex.exp ((((v*τ)*t:ℝ):ℂ)*Complex.I) * K (2*spectralOrder r) (τ*t)
  have hz (t : ℝ) (ht : t ∉ Icc (1:ℝ) 8) : F t = 0 := by
    have hg : g.physical (τ*t) = 0 := by
      by_contra hn
      have hsup := BlueMod.SearsW.SpectralProbe.logTest_physical_support g hτ hn
      apply ht
      constructor
      · exact (le_of_mul_le_mul_left (a:=τ) (by simpa using hsup.1) hτ)
      · exact (le_of_mul_le_mul_left (a:=τ) (by simpa [mul_comm] using hsup.2) hτ)
    simp [F,hg]
  have hpt (t : ℝ) : (τ:ℂ)* f (τ*t) = F t := by
    dsimp only [f,F]
    rw [modulate_physical,Complex.ofReal_div,← KuzOpp.K_eq_kerK,Complex.ofReal_mul]
    have he : Complex.I * (v:ℂ) * ((τ:ℂ)*t) = ((((v*τ)*t:ℝ):ℂ)*Complex.I) := by push_cast; ring
    rw [he]
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [Complex.ofReal_ne_zero.mpr hτ.ne',Complex.ofReal_ne_zero.mpr ht] <;> ring
  have hfull : (∫ t in Ioi (0:ℝ), F t) = ∫ t in (1:ℝ)..8,F t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 8),← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hz
    intro h
    exact ht (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) h.1)
  change 2 * (∫ x in Ioi (0:ℝ),f x) = 2 * ∫ t in (1:ℝ)..8,F t
  congr 1
  have hscale := integral_comp_mul_left_Ioi' f 0 hτ
  simp only [mul_zero] at hscale
  rw [← hscale,Complex.real_smul,← integral_const_mul]
  exact (setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)).trans hfull

end
end DiAdditiveResearch.Signed
end
