import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part017
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.NormBounds
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsTransforms
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsEntireFunctionsCenteredPoles
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

section
namespace DiAdditiveResearch.Signed
open DISoft DISoft.SR Complex MeasureTheory
open scoped UpperHalfPlane ComplexConjugate InnerProductSpace
noncomputable section

def weightedVec (M : ℕ) (a : ℕ → ℂ) (w : ℂ) : L2F :=
  ∑ m ∈ Finset.Icc 1 M, (a m * (m:ℂ)^(w-1/2)) • PL2 m w

def correctedBlock (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
    (a m*(m:ℂ)^(s-1/2)) * (b n*(n:ℂ)^(s-1/2)) *
      (A s * continuedNegZeta m n s + ∑' c, oppRemTerm m (-(n:ℤ)) ((m:ℝ)*n) c s)

theorem correctedBlock_pairing (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : 1/2 < s.re) :
    correctedBlock M N a b s = (4*(Real.pi:ℂ)*s) * productPair
      (res Tc (lam s) (weightedVec M a (s+1))) (weightedVec N b (s+2)) := by
  unfold correctedBlock weightedVec
  simp only [map_sum,ContinuousLinearMap.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  have mshift : (m:ℂ)^(s+1-1/2) = (m:ℂ)^(s-1/2)*m := by
    rw [show s+1-1/2 = s-1/2+1 by ring,Complex.cpow_add _ _ hm0,Complex.cpow_one]
  have nshift : (n:ℂ)^(s+2-1/2) = (n:ℂ)^(s-1/2)*(n:ℂ)^2 := by
    rw [show s+2-1/2 = s-1/2+2 by ring,Complex.cpow_add _ _ hn0,Complex.cpow_two]
  unfold continuedNegZeta continuedVector
  rw [← mul_assoc (A s),mul_inv_cancel₀ (A_ne_zero (by linarith : 0 < s.re)),one_mul,sub_add_cancel,mshift,nshift]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- Uniform bound for the spectral contribution to the opposite-sign block,
with the explicit subtracted kernel remainder restored on the left. -/
theorem correctedBlock_bound (M N : ℕ) (a b : ℕ → ℂ) {κ δ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2)
    (hδ : 0 < δ) {s : ℂ} (h1 : 1/2+δ ≤ s.re) (h2 : s.re ≤ 3/2) :
    ‖correctedBlock M N a b s‖ ≤ ‖4*(Real.pi:ℂ)*s‖ *
      ((‖productPair‖ * ((1/δ^2) * (Real.sqrt ((625/κ)*(M:ℝ)^(1+κ))*l2n M a))) *
        (Real.sqrt ((625/κ)*(N:ℝ)^(1+κ))*l2n N b)) := by
  have hs : 1/2 < s.re := by linarith
  have hz : lam s ∈ slit (1/4) := lam_mem_slit (by intro h; linarith)
  have hd := sq_le_slitDist_lam hs
  have hδs : δ^2 ≤ (s.re-1/2)^2 := pow_le_pow_left₀ hδ.le (by linarith) 2
  have hres : ‖res Tc (lam s)‖ ≤ 1/δ^2 :=
    (norm_res_Tc_le hz).trans (one_div_le_one_div_of_le (by positivity) (hδs.trans hd))
  have bound (L : ℕ) (v : ℕ → ℂ) (w : ℂ) (hlo : 3/2 ≤ w.re) (hhi : w.re ≤ 7/2) :
      ‖weightedVec L v w‖ ≤ Real.sqrt ((625/κ)*(L:ℝ)^(1+κ))*l2n L v :=
    norm_PL2comb_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hlo hhi L v
  have hU := bound M a (s+1) (by simp; linarith) (by simp; linarith)
  have hV := bound N b (s+2) (by simp; linarith) (by simp; linarith)
  let X := res Tc (lam s) (weightedVec M a (s+1))
  let Y := weightedVec N b (s+2)
  have hX : ‖X‖ ≤ 1/δ^2 * (Real.sqrt ((625/κ)*(M:ℝ)^(1+κ))*l2n M a) :=
    ((res Tc (lam s)).le_opNorm _).trans (mul_le_mul hres hU (norm_nonneg _) (by positivity))
  rw [correctedBlock_pairing M N a b hs,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    ‖productPair X Y‖ ≤ ‖productPair X‖ * ‖Y‖ := (productPair X).le_opNorm Y
    _ ≤ _ := mul_le_mul ((productPair.le_opNorm X).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))) hV
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg X).trans hX))

end
end DiAdditiveResearch.Signed
end

section
-- Ported from AnalyticNumberTheory.AnalyticTools.IntegratedPoleTransform in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped FourierTransform Topology
namespace AnalyticNumberTheory.AnalyticTools

def laplaceDamped (σ : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator (fun t : ℝ => Complex.exp (-(σ:ℂ)*t)*f t)

theorem fourier_laplaceDamped (f : ℝ → ℂ) (σ ξ : ℝ) :
    𝓕 (laplaceDamped σ f) ξ = laplaceTransform f ((σ:ℂ)+((2*Real.pi*ξ:ℝ):ℂ)*I) := by
  rw [laplaceTransform,Real.fourier_eq',←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t∈Ioi (0:ℝ)
  · simp only [laplaceDamped,indicator_of_mem ht,smul_eq_mul,RCLike.inner_apply,conj_trivial,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
    rw [←mul_assoc,←Complex.exp_add];congr 2;ring
  · simp [laplaceDamped,indicator_of_notMem ht]

def bromwichIntegral (F : ℂ → ℂ) (σ x : ℝ) : ℂ :=
  (∫ t : ℝ, Complex.exp (((σ:ℂ)+(t:ℂ)*I)*x)*F ((σ:ℂ)+(t:ℂ)*I))/(2*Real.pi)

theorem bromwichIntegral_eq_damped {f : ℝ → ℂ} {σ x : ℝ}
    (hf : IntegrableOn (fun u : ℝ => Complex.exp (-(σ:ℂ)*u)*f u) (Ioi 0))
    (hF : Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I)))
    (hx : ContinuousAt (laplaceDamped σ f) x) :
    bromwichIntegral (laplaceTransform f) σ x =
      Complex.exp ((σ:ℂ)*x)*laplaceDamped σ f x := by
  let g := laplaceDamped σ f
  let G (t : ℝ) := Complex.exp ((t:ℂ)*x*I)*laplaceTransform f ((σ:ℂ)+t*I)
  have hg : Integrable g := hf.integrable_indicator measurableSet_Ioi
  have h₂ : 0 < 2*Real.pi := by positivity
  have hG : Integrable (𝓕 g) := by
    apply (hF.comp_mul_left' h₂.ne').congr
    exact ae_of_all _ fun ξ => (fourier_laplaceDamped f σ ξ).symm
  have H := hg.fourierInv_fourier_eq hG hx
  rw [Real.fourierInv_eq'] at H
  have he (ξ : ℝ) : Complex.exp (((2*Real.pi*inner ℝ ξ x : ℝ):ℂ)*I) • 𝓕 g ξ = G ((2*Real.pi)*ξ) := by
    rw [show 𝓕 g ξ = _ from fourier_laplaceDamped f σ ξ]
    simp only [G,smul_eq_mul,RCLike.inner_apply,conj_trivial,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 2;ring
  simp_rw [he] at H
  rw [Measure.integral_comp_mul_left G,abs_of_pos (inv_pos.mpr h₂),Complex.real_smul] at H
  have hterm (t : ℝ) : Complex.exp (((σ:ℂ)+(t:ℂ)*I)*x)*laplaceTransform f ((σ:ℂ)+t*I)
      = Complex.exp ((σ:ℂ)*x)*G t := by
    dsimp only [G];rw [←mul_assoc,←Complex.exp_add];congr 2;ring
  unfold bromwichIntegral;simp_rw [hterm]
  rw [integral_const_mul]
  change _ = Complex.exp ((σ:ℂ)*x)*g x
  rw [←H]
  push_cast;ring

theorem laplace_inversion {f : ℝ → ℂ} {σ x : ℝ} (hx : 0<x) (hcont : ContinuousAt f x)
    (hf : IntegrableOn (fun u : ℝ => Complex.exp (-(σ:ℂ)*u)*f u) (Ioi 0))
    (hF : Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I))) :
    bromwichIntegral (laplaceTransform f) σ x = f x := by
  have he : laplaceDamped σ f =ᶠ[𝓝 x] fun t : ℝ => Complex.exp (-(σ:ℂ)*t)*f t := by
    filter_upwards [lt_mem_nhds hx] with t ht using indicator_of_mem ht _
  have hc : ContinuousAt (laplaceDamped σ f) x := ((by fun_prop : ContinuousAt
    (fun t : ℝ => Complex.exp (-(σ:ℂ)*t)) x).mul hcont).congr he.symm
  rw [bromwichIntegral_eq_damped hf hF hc,he.eq_of_nhds,←mul_assoc,←Complex.exp_add]
  simp

theorem laplace_inversion_neg {f : ℝ → ℂ} {σ x : ℝ} (hx : x<0)
    (hf : IntegrableOn (fun u : ℝ => Complex.exp (-(σ:ℂ)*u)*f u) (Ioi 0))
    (hF : Integrable (fun t : ℝ => laplaceTransform f ((σ:ℂ)+t*I))) :
    bromwichIntegral (laplaceTransform f) σ x = 0 := by
  have he : laplaceDamped σ f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds hx] with t ht using indicator_of_notMem (not_lt_of_gt ht) _
  rw [bromwichIntegral_eq_damped hf hF (continuousAt_const.congr he.symm),he.eq_of_nhds,mul_zero]

end AnalyticNumberTheory.AnalyticTools

end

end

section


noncomputable section

open Filter MeasureTheory Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools
open EntireFunctions

def integratedPole (ω : ℂ) (u : ℝ) : ℂ := (Complex.exp (ω * (max u 0 : ℝ)) - 1) / ω^2

theorem norm_integratedPole_le {ω : ℂ} {b : ℝ} (hω : ω.re ≤ b) (u : ℝ) :
    ‖integratedPole ω u‖ ≤ (Real.exp (b * max u 0) + 1) * (‖ω‖^2)⁻¹ := by
  rw [integratedPole, norm_div, norm_pow, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (norm_sub_le ..).trans
  rw [Complex.norm_exp, norm_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω (le_max_right u 0))) le_rfl

theorem summable_integratedPole {a : ℕ → ℂ} {b : ℝ} (hb : ∀ n, (a n).re ≤ b)
    (hS : Summable fun n => (‖a n‖^2)⁻¹) (u : ℝ) :
    Summable fun n => integratedPole (a n) u :=
  (hS.mul_left _).of_norm_bounded fun n => norm_integratedPole_le (hb n) u

theorem continuous_tsum_integratedPole {a : ℕ → ℂ} {b : ℝ} (h₀ : 0 ≤ b)
    (hb : ∀ n, (a n).re ≤ b) (hS : Summable fun n => (‖a n‖^2)⁻¹) :
    Continuous fun u : ℝ => ∑' n, integratedPole (a n) u := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_tsum_of_dominated_convergence (hS.mul_left (Real.exp (b * max (u+1) 0)+1))
  · intro n
    apply ContinuousAt.tendsto
    unfold integratedPole
    fun_prop
  · filter_upwards [gt_mem_nhds (lt_add_one u)] with v hv n
    apply (norm_integratedPole_le (hb n) v).trans
    exact mul_le_mul_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (max_le_max hv.le le_rfl) h₀)) le_rfl) (by positivity)

theorem integrableOn_damped_integratedPole {ω s : ℂ} (hs : 0 < s.re) (hωs : ω.re < s.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-s*u) * integratedPole ω u) (Ioi 0) := by
  have h₁ : (ω-s).re < 0 := by simpa using sub_neg.mpr hωs
  have h₂ : (-s).re < 0 := by simpa using hs
  apply (((integrableOn_exp_mul_complex_Ioi h₁ 0).sub
    (integrableOn_exp_mul_complex_Ioi h₂ 0)).div_const (ω^2)).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  change 0 < u at hu
  simp only [integratedPole, max_eq_left hu.le, ←mul_div_assoc, mul_sub, mul_one, ←Complex.exp_add]
  rw [show -s*(u : ℂ)+ω*u=(ω-s)*u by ring]
  rfl

theorem laplaceTransform_integratedPole {ω s : ℂ} (hω : ω ≠ 0) (hs : 0 < s.re)
    (hωs : ω.re < s.re) :
    laplaceTransform (integratedPole ω) s = centeredPole ω s / s^2 := by
  have h₁ : (ω-s).re < 0 := by simpa using sub_neg.mpr hωs
  have h₂ : (-s).re < 0 := by simpa using hs
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
  have hsω : ω - s ≠ 0 := fun h => by simp [h] at h₁
  have hω' : s - ω ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hsω).symm
  rw [laplaceTransform]
  calc
    _ = ∫ u in Ioi (0 : ℝ), (Complex.exp ((ω-s)*u) - Complex.exp (-s*u))/ω^2 := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change 0 < u at hu
      simp only [integratedPole, max_eq_left hu.le, ← mul_div_assoc, mul_sub, mul_one,
        ← Complex.exp_add]
      rw [show -s*(u : ℂ)+ω*u=(ω-s)*u by ring]
    _ = _ := by
      rw [integral_div, integral_sub (integrableOn_exp_mul_complex_Ioi h₁ _)
        (integrableOn_exp_mul_complex_Ioi h₂ _), integral_exp_mul_complex_Ioi h₁,
        integral_exp_mul_complex_Ioi h₂, centeredPole]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [hω, hs₀, hsω, hω']
      ring

private def poleEnvelope (b σ u : ℝ) := Real.exp ((b-σ)*u) + Real.exp (-σ*u)

private theorem integrableOn_poleEnvelope {b : ℝ} {s : ℂ} (h₀ : 0 ≤ b) (hs : b < s.re) :
    IntegrableOn (poleEnvelope b s.re) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).add
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (h₀.trans_lt hs)) 0)

private theorem norm_damped_integratedPole_le {ω s : ℂ} {b u : ℝ} (hb : ω.re ≤ b) (hu : 0 ≤ u) :
    ‖Complex.exp (-s*u) * integratedPole ω u‖ ≤ poleEnvelope b s.re u * (‖ω‖^2)⁻¹ := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  apply (mul_le_mul_of_nonneg_left (norm_integratedPole_le hb u) (Real.exp_pos _).le).trans_eq
  rw [max_eq_left hu]
  dsimp [poleEnvelope]
  rw [←mul_assoc, mul_add, mul_one, ← Real.exp_add]
  congr 3
  ring

theorem integrableOn_damped_tsum_integratedPole {a : ℕ → ℂ} {b : ℝ} (h₀ : 0 ≤ b)
    (hb : ∀ n, (a n).re ≤ b) (hS : Summable fun n => (‖a n‖^2)⁻¹) {s : ℂ} (hs : b < s.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-s*u) * ∑' n, integratedPole (a n) u) (Ioi 0) := by
  apply ((integrableOn_poleEnvelope h₀ hs).mul_const (∑' n, (‖a n‖^2)⁻¹)).mono'
  · exact ((by fun_prop : Continuous (fun u : ℝ => Complex.exp (-s*u))).mul
      (continuous_tsum_integratedPole h₀ hb hS)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hS.hasSum.mul_left _) fun n => norm_damped_integratedPole_le (hb n) hu.le

theorem laplaceTransform_tsum_integratedPole {a : ℕ → ℂ} {b : ℝ} (h₀ : 0 ≤ b)
    (ha : ∀ n, a n ≠ 0) (hb : ∀ n, (a n).re ≤ b) (hS : Summable fun n => (‖a n‖^2)⁻¹)
    {s : ℂ} (hs : b < s.re) :
    laplaceTransform (fun u => ∑' n, integratedPole (a n) u) s =
      (∑' n, centeredPole (a n) s)/s^2 := by
  let f (n : ℕ) (u : ℝ) := Complex.exp (-s*u) * integratedPole (a n) u
  let E := poleEnvelope b s.re
  let B (n : ℕ) := (‖a n‖^2)⁻¹
  have hE : IntegrableOn E (Ioi 0) := integrableOn_poleEnvelope h₀ hs
  have hbound (n : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖f n u‖ ≤ E u * B n :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => norm_damped_integratedPole_le (hb n) hu.le
  have hi (n : ℕ) : IntegrableOn (f n) (Ioi 0) :=
    (hE.mul_const (B n)).mono' (by unfold f integratedPole; fun_prop) (hbound n)
  have hsum : Summable fun n => ∫ u in Ioi (0 : ℝ), ‖f n u‖ := by
    refine (hS.mul_left (∫ u in Ioi (0 : ℝ), E u)).of_nonneg_of_le
      (fun n => integral_nonneg fun u => norm_nonneg _) fun n => ?_
    simpa only [integral_mul_const] using integral_mono_ae (hi n).norm (hE.mul_const (B n)) (hbound n)
  rw [laplaceTransform]
  simp_rw [← tsum_mul_left]
  change (∫ t in Ioi (0 : ℝ), ∑' n, f n t) = _
  rw [← integral_tsum_of_summable_integral_norm hi hsum, ← tsum_div_const]
  exact tsum_congr fun n => laplaceTransform_integratedPole (ha n) (h₀.trans_lt hs) ((hb n).trans_lt hs)

end AnalyticNumberTheory.AnalyticTools

end

end
end

section
-- Ported from AnalyticNumberTheory.AnalyticTools.IntegratedPartialFractions in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


open Complex Real Filter MeasureTheory Set
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools

noncomputable def gammaLaplaceKernel (s : ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z*t) * (t:ℂ)^(s-1)

theorem norm_gammaLaplaceKernel (s : ℂ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖gammaLaplaceKernel s z t‖ = t^(s.re-1) * Real.exp (-z.re*t) := by
  rw [gammaLaplaceKernel,norm_mul,Complex.norm_exp,Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp [Complex.mul_re,mul_comm]

private theorem integrable_gammaBound {r b : ℝ} (hr : -1 < r) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^r*Real.exp (-b*t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hr zero_lt_one hb

theorem integrable_gammaLaplaceKernel {s : ℂ} (hs : 0 < s.re) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (gammaLaplaceKernel s z) (Ioi 0) := by
  refine (integrable_gammaBound (by linarith : -1 < s.re-1) hz).mono' ?_ ?_
  · unfold gammaLaplaceKernel; fun_prop
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => (norm_gammaLaplaceKernel s z ht).le

private theorem differentiableAt_gammaLaplace {s : ℂ} (hs : 0 < s.re) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => ∫ t in Ioi (0:ℝ), gammaLaplaceKernel s w t) z := by
  let D (w : ℂ) (t : ℝ) := -(t:ℂ) * gammaLaplaceKernel s w t
  let U := {w : ℂ | z.re/2 < w.re}
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [U]; linarith)
  have hd (w : ℂ) (t : ℝ) : HasDerivAt (fun w => gammaLaplaceKernel s w t) (D w t) w := by
    have h := (((hasDerivAt_id w).neg.mul_const (t:ℂ)).cexp.mul_const ((t:ℂ)^(s-1)))
    convert h using 1 <;> dsimp [D, gammaLaplaceKernel]; ring
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := gammaLaplaceKernel s) (F' := D) (bound := fun t : ℝ => t^s.re*Real.exp (-(z.re/2)*t)) hU
    (Eventually.of_forall fun w => by unfold gammaLaplaceKernel; fun_prop)
    (integrable_gammaLaplaceKernel hs hz) (by dsimp only [D]; unfold gammaLaplaceKernel; fun_prop) ?_
    (integrable_gammaBound (by linarith) (half_pos hz)) (ae_of_all _ fun t w _ => hd w t)
  · exact hint.2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro w hw
    change ‖-(t:ℂ) * gammaLaplaceKernel s w t‖ ≤ _
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_gammaLaplaceKernel _ _ ht,
      ← mul_assoc, show t * t^(s.re-1) = t^s.re by nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
    rw [Real.exp_le_exp]
    change z.re/2 < w.re at hw
    nlinarith [mul_pos (sub_pos.mpr hw) ht]

theorem integral_gammaLaplaceKernel_rightHalfPlane {s : ℂ} (hs : 0 < s.re) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z*t) * (t:ℂ)^(s-1)) =
      z^(-s) * Complex.Gamma s := by
  let f (w : ℂ) := ∫ t : ℝ in Ioi 0, gammaLaplaceKernel s w t
  let g (w : ℂ) := w^(-s) * Complex.Gamma s
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ f U := DifferentiableOn.analyticOnNhd (fun _ hw =>
    (differentiableAt_gammaLaplace hs hw).differentiableWithinAt) hU
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    exact ((differentiableAt_id.cpow_const (Or.inl hw)).mul_const _).differentiableWithinAt
  have hreal {x : ℝ} (hx : 0 < x) : f x = g x := by
    have he := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a:=s) hs hx
    dsimp only [f,g,gammaLaplaceKernel]
    have hcon (t : ℝ) : Complex.exp (-(x:ℂ)*t) * (t:ℂ)^(s-1) =
        (t:ℂ)^(s-1) * Complex.exp (-((x:ℂ)*(t:ℂ))) := by rw [neg_mul,mul_comm]
    simp_rw [hcon]
    rw [he,one_div,Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),Complex.cpow_neg]
  apply hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1)
    (by simp [U]) _ hz
  have hr : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    simpa using ht.ne'
  have he : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  exact hr.frequently (he.frequently.mono fun t ht => hreal (zero_lt_one.trans ht))

end AnalyticNumberTheory.AnalyticTools


end

section


noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.AnalyticTools

def integratedPartialFractions (p c : ℂ) (a b : ℕ → ℂ) (u : ℝ) : ℂ :=
  integratedPole p u+c*(u:ℂ)-(∑' n, integratedPole (a n) u)-∑' n, integratedPole (b n) u

theorem continuous_integratedPartialFractions (p c : ℂ) {a b : ℕ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, (a n).re ≤ M) (hb : ∀ n, (b n).re ≤ M)
    (hA : Summable fun n => (‖a n‖^2)⁻¹) (hB : Summable fun n => (‖b n‖^2)⁻¹) :
    Continuous (integratedPartialFractions p c a b) := by
  have hp : Continuous (integratedPole p) := by unfold integratedPole; fun_prop
  exact (((hp.add (continuous_const.mul Complex.continuous_ofReal)).sub
    (continuous_tsum_integratedPole hM ha hA)).sub (continuous_tsum_integratedPole hM hb hB))

theorem laplaceTransform_integratedPartialFractions {p s : ℂ} (c : ℂ) {a b : ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hp : p ≠ 0) (hpM : p.re ≤ M) (ha₀ : ∀ n, a n ≠ 0) (hb₀ : ∀ n, b n ≠ 0)
    (ha : ∀ n, (a n).re ≤ M) (hb : ∀ n, (b n).re ≤ M)
    (hA : Summable fun n => (‖a n‖^2)⁻¹) (hB : Summable fun n => (‖b n‖^2)⁻¹) (hs : M < s.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-s*u)*integratedPartialFractions p c a b u) (Ioi 0) ∧
    laplaceTransform (integratedPartialFractions p c a b) s =
      (c+centeredPole p s-(∑' n,centeredPole (a n) s)-∑' n,centeredPole (b n) s)/s^2 := by
  let E (u : ℝ) := Complex.exp (-s*u)
  have hs₀ := hM.trans_lt hs
  have h₁ : IntegrableOn (fun u : ℝ => E u*integratedPole p u) (Ioi 0) := integrableOn_damped_integratedPole (ω := p) hs₀ (hpM.trans_lt hs)
  have h₂ : IntegrableOn (fun u : ℝ => E u*(u:ℂ)) (Ioi 0) := by
    have h := integrable_gammaLaplaceKernel (s := 2) (by norm_num) hs₀
    change IntegrableOn (fun u : ℝ => E u*(u:ℂ)^((2:ℂ)-1)) (Ioi 0) at h
    simpa only [show (2:ℂ)-1=1 by norm_num,Complex.cpow_one] using h
  have h₃ : IntegrableOn (fun u : ℝ => E u*∑' n,integratedPole (a n) u) (Ioi 0) := integrableOn_damped_tsum_integratedPole hM ha hA hs
  have h₄ : IntegrableOn (fun u : ℝ => E u*∑' n,integratedPole (b n) u) (Ioi 0) := integrableOn_damped_tsum_integratedPole hM hb hB hs
  have hlin : (∫ u : ℝ in Ioi 0, E u*(u:ℂ)) = 1/s^2 := by
    have hΓ : Complex.Gamma 2 = 1 := by
      rw [show (2:ℂ)=1+1 by norm_num,Complex.Gamma_add_one 1 one_ne_zero,Complex.Gamma_one,mul_one]
    simpa [E,show (2:ℂ)-1=1 by norm_num,Complex.cpow_neg,hΓ,one_div] using
      (integral_gammaLaplaceKernel_rightHalfPlane (s := 2) (by norm_num) hs₀)
  have he : (fun u => E u*integratedPartialFractions p c a b u) = (fun u : ℝ =>
      E u*integratedPole p u+c*(E u*(u:ℂ))-E u*(∑' n,integratedPole (a n) u)-
      E u*(∑' n,integratedPole (b n) u)) := by
    funext u
    unfold integratedPartialFractions
    ring
  have h₂c : IntegrableOn (fun u : ℝ => c*(E u*(u:ℂ))) (Ioi 0) := h₂.const_mul c
  have h₁₂ : IntegrableOn (fun u : ℝ => E u*integratedPole p u+c*(E u*(u:ℂ))) (Ioi 0) := h₁.add h₂c
  have h₁₂₃ : IntegrableOn (fun u : ℝ => E u*integratedPole p u+c*(E u*(u:ℂ))-
      E u*(∑' n,integratedPole (a n) u)) (Ioi 0) := h₁₂.sub h₃
  constructor
  · change IntegrableOn (fun u => E u*integratedPartialFractions p c a b u) _
    rw [he]
    exact (h₁₂.sub h₃).sub h₄
  · change (∫ u : ℝ in Ioi 0, E u*integratedPartialFractions p c a b u) = _
    rw [he,integral_sub h₁₂₃ h₄,integral_sub h₁₂ h₃,integral_add h₁ h₂c,
      integral_const_mul,hlin]
    change laplaceTransform (integratedPole p) s + c*(1/s^2) -
      laplaceTransform (fun u => ∑' n,integratedPole (a n) u) s -
      laplaceTransform (fun u => ∑' n,integratedPole (b n) u) s = _
    rw [laplaceTransform_integratedPole hp hs₀ (hpM.trans_lt hs),
      laplaceTransform_tsum_integratedPole hM ha₀ ha hA hs,laplaceTransform_tsum_integratedPole hM hb₀ hb hB hs]
    ring

end AnalyticNumberTheory.AnalyticTools

end

end
end
