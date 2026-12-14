import Conjectures.Tfc.Tf009.P2FractionalConstants
import Conjectures.Tfc.Tf009.P2FractionalExtensionKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The actual Gamma-normalized Poisson mass integral

F044 / TF006, Caffarelli--Silvestre Section 2.3 and Cabre--Sire 3.4.
The scalar Laplace-Gamma formula and the proved Euclidean Gaussian integral
evaluate the actual bracket integral. Joint L1 is paid before swapping its
integrals. No normalizing mass or fractional inversion is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem laplaceGamma_row_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-(b * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := a - 1) (b := b) (by linarith) zero_lt_one hb
  simpa only [Real.rpow_one, neg_mul] using h

theorem laplaceGamma_row_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(b * t))) =
      b ^ (-a) * Real.Gamma a := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb, one_div,
    ← Real.rpow_neg_eq_inv_rpow]

theorem bracketGamma_integrable (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Space N => (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)))
      (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hn : (Module.finrank ℝ (Space N) : ℝ) < (N : ℝ) + 2 * s := by
    simp only [finrank_euclideanSpace_fin]
    linarith
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  simpa only [he] using
    (integrable_rpow_neg_one_add_norm_sq (μ := lebesgue N) hn)

set_option maxHeartbeats 800000 in
/-- Actual product L1; the norm-row integral is explicitly evaluated. -/
theorem gammaGaussian_joint_integrable (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable
      (fun p : Space N × ℝ => p.2 ^ ((N : ℝ) / 2 + s - 1) *
        Real.exp (-((1 + ‖p.1‖ ^ 2) * p.2)))
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have ha : 0 < (N : ℝ) / 2 + s := by positivity
  let f : Space N × ℝ → ℝ := fun p =>
    p.2 ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-((1 + ‖p.1‖ ^ 2) * p.2))
  have hm : Measurable f := by dsimp [f]; fun_prop
  apply (integrable_prod_iff (μ := lebesgue N) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := f) hm.aestronglyMeasurable).2
  constructor
  · apply Eventually.of_forall
    intro x
    change IntegrableOn (fun t : ℝ => t ^ ((N : ℝ)/2+s-1) *
      Real.exp (-((1 + ‖x‖ ^ 2) * t))) (Ioi 0)
    exact laplaceGamma_row_integrable (a := (N : ℝ)/2+s) (b := 1 + ‖x‖ ^ 2) ha (by positivity)
  · have hrow : ∀ x : Space N,
        (∫ t : ℝ in Ioi 0, ‖f (x, t)‖) =
          Real.Gamma ((N : ℝ) / 2 + s) *
            (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
      intro x
      calc
        _ = ∫ t : ℝ in Ioi 0, t ^ ((N : ℝ) / 2 + s - 1) *
            Real.exp (-((1 + ‖x‖ ^ 2) * t)) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          dsimp [f]
          exact Real.norm_of_nonneg (mul_nonneg
            (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
        _ = _ := by
          rw [laplaceGamma_row_integral ha (by positivity : 0 < 1 + ‖x‖ ^ 2)]
          ring
    apply ((bracketGamma_integrable N hs).const_mul (Real.Gamma ((N : ℝ) / 2 + s))).congr
    exact Eventually.of_forall fun x => (hrow x).symm

/-- The Gamma coefficient is derived from genuine finite integrals in every dimension. -/
theorem bracketGamma_integral (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : Space N, (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N) =
      Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s / Real.Gamma ((N : ℝ) / 2 + s) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have ha : 0 < (N : ℝ) / 2 + s := by positivity
  have hGa : Real.Gamma ((N : ℝ) / 2 + s) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  let f : Space N → ℝ → ℝ := fun x t =>
    t ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-((1 + ‖x‖ ^ 2) * t))
  have hf : Integrable (Function.uncurry f)
      ((lebesgue N).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    gammaGaussian_joint_integrable N hs
  have hleft : (∫ x : Space N, (∫ t : ℝ in Ioi 0, f x t) ∂lebesgue N) =
      Real.Gamma ((N : ℝ) / 2 + s) *
        (∫ x : Space N, (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N) := by
    calc
      _ = ∫ x : Space N, Real.Gamma ((N : ℝ) / 2 + s) *
          (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) ∂lebesgue N := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        dsimp [f]
        rw [laplaceGamma_row_integral ha (by positivity : 0 < 1 + ‖x‖ ^ 2)]
        ring
      _ = _ := integral_const_mul _ _
  have hright : (∫ t : ℝ in Ioi 0, ∫ x : Space N, f x t ∂lebesgue N) =
      Real.pi ^ ((N : ℝ) / 2) * Real.Gamma s := by
    calc
      _ = ∫ t : ℝ in Ioi 0,
          Real.pi ^ ((N : ℝ) / 2) * (t ^ (s - 1) * Real.exp (-t)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have htpos : 0 < t := mem_Ioi.mp ht
        have hg : (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2) ∂lebesgue N) =
            (Real.pi / t) ^ ((N : ℝ) / 2) := by
          change (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2)) = _
          simpa only [finrank_euclideanSpace_fin] using
            (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space N) htpos)
        calc
          _ = (t ^ ((N : ℝ) / 2 + s - 1) * Real.exp (-t)) *
              (∫ x : Space N, Real.exp (-t * ‖x‖ ^ 2) ∂lebesgue N) := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            apply Eventually.of_forall
            intro x
            dsimp [f]
            rw [show -((1 + ‖x‖ ^ 2) * t) = -t + (-t * ‖x‖ ^ 2) by ring,
              Real.exp_add]
            ring
          _ = _ := by
            rw [hg, Real.div_rpow Real.pi_pos.le htpos.le,
              div_eq_mul_inv (Real.pi ^ ((N : ℝ) / 2)) (t ^ ((N : ℝ) / 2)),
              ← Real.rpow_neg htpos.le]
            have hp : t ^ ((N : ℝ) / 2 + s - 1) * t ^ (-((N : ℝ) / 2)) =
                t ^ (s - 1) := by
              rw [← Real.rpow_add htpos]
              congr 1
              ring
            calc
              _ = Real.pi ^ ((N : ℝ) / 2) *
                  (t ^ ((N : ℝ) / 2 + s - 1) * t ^ (-((N : ℝ) / 2))) *
                  Real.exp (-t) := by ring
              _ = _ := by rw [hp]; ring
      _ = _ := by
        rw [integral_const_mul, Real.Gamma_eq_integral hs]
        congr 1
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        ring
  have heq := hleft.symm.trans ((integral_integral_swap hf).trans hright)
  apply (eq_div_iff hGa).2
  simpa only [mul_comm] using heq

end TfcTf000.P2Fractional
end
end


section

/-!
# Exact mass of the literal Poisson kernel at every positive height

F044 / TF006, CS Section 2.3 and Cabre--Sire 3.4. The original Gamma
coefficient is kept fixed. The unit-height Gamma integral and the actual
Haar dilation prove mass one. No Poisson normalization is a premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem poissonKernel_pos (N : ℕ) {s : ℝ} (hs : 0 < s)
    (x : Space N) {y : ℝ} (hy : 0 < y) : 0 < poissonKernel N s x y := by
  unfold poissonKernel
  apply mul_pos (mul_pos (poissonConstant_pos (N := N) hs) (Real.rpow_pos_of_pos hy _))
  apply Real.rpow_pos_of_pos
  nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]

theorem poissonKernel_continuous (N : ℕ) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : Space N => poissonKernel N s x y) := by
  have hb : Continuous (fun x : Space N => ‖x‖ ^ 2 + y ^ 2) :=
    (continuous_norm.pow 2).add continuous_const
  have hc := hb.rpow_const (p := -((N : ℝ) + 2 * s) / 2) (fun x =>
    Or.inl (show ‖x‖ ^ 2 + y ^ 2 ≠ 0 by
      have : 0 < ‖x‖ ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
      exact this.ne'))
  exact hc.const_mul (poissonConstant N s * y ^ (2 * s))

theorem poissonKernel_smul (N : ℕ) (s : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    poissonKernel N s (y • x) y = y ^ (-(N : ℝ)) * poissonKernel N s x 1 := by
  have hbase : (y * ‖x‖) ^ 2 + y ^ 2 = y ^ 2 * (‖x‖ ^ 2 + 1) := by ring
  have hp : y ^ (2 * s) * (y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2) =
      y ^ (-(N : ℝ)) := by
    calc
      _ = y ^ (2 * s) * y ^ (2 * (-((N : ℝ) + 2 * s) / 2)) := by
        rw [← Real.rpow_two y, ← Real.rpow_mul hy.le]
      _ = y ^ (2 * s + 2 * (-((N : ℝ) + 2 * s) / 2)) :=
        (Real.rpow_add hy _ _).symm
      _ = _ := by congr 1; ring
  unfold poissonKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy, hbase,
    Real.mul_rpow (sq_nonneg y) (by positivity : 0 ≤ ‖x‖ ^ 2 + 1)]
  simp only [Real.one_rpow, one_pow, mul_one]
  calc
    _ = (y ^ (2 * s) * (y ^ 2) ^ (-((N : ℝ) + 2 * s) / 2)) *
        (poissonConstant N s * (‖x‖ ^ 2 + 1) ^ (-((N : ℝ) + 2 * s) / 2)) := by ring
    _ = _ := by rw [hp]

theorem poissonKernel_inv_smul (N : ℕ) (s : ℝ) (x : Space N)
    {y : ℝ} (hy : 0 < y) :
    poissonKernel N s x y = y ^ (-(N : ℝ)) *
      poissonKernel N s (y⁻¹ • x) 1 := by
  simpa only [smul_smul, mul_inv_cancel₀ hy.ne', one_smul] using
    poissonKernel_smul N s (y⁻¹ • x) hy

theorem poissonKernel_integrable_one (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Space N => poissonKernel N s x 1) (lebesgue N) := by
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  have hrepr : (fun x : Space N => poissonKernel N s x 1) =
      fun x => poissonConstant N s * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
    funext x
    simp only [poissonKernel, Real.one_rpow, one_pow, mul_one]
    rw [add_comm, he]
  rw [hrepr]
  exact (bracketGamma_integrable N hs).const_mul _

theorem poissonKernel_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : Space N => poissonKernel N s x y) (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have h : Integrable (fun x : Space N =>
      y ^ (-(N : ℝ)) * poissonKernel N s (y⁻¹ • x) 1) (lebesgue N) :=
    ((poissonKernel_integrable_one N hs).comp_smul (inv_ne_zero hy.ne')).const_mul _
  apply h.congr
  exact Eventually.of_forall fun x => (poissonKernel_inv_smul N s x hy).symm

theorem poissonKernel_integral_one (N : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x : Space N, poissonKernel N s x 1 ∂lebesgue N) = 1 := by
  have he : -((N : ℝ) + 2 * s) / 2 = -((N : ℝ) / 2 + s) := by ring
  have hrepr : (fun x : Space N => poissonKernel N s x 1) =
      fun x => poissonConstant N s * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2 + s)) := by
    funext x
    simp only [poissonKernel, Real.one_rpow, one_pow, mul_one]
    rw [add_comm, he]
  rw [hrepr, integral_const_mul, bracketGamma_integral N hs]
  unfold poissonConstant
  have hGa : Real.Gamma ((N : ℝ) / 2 + s) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : 0 < (N : ℝ) / 2 + s)).ne'
  have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hpi : Real.pi ^ ((N : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hGa, hGs, hpi]

/-- Literal positive-height mass, derived through the canonical Haar measure. -/
theorem poissonKernel_integral (N : ℕ) {s : ℝ} (hs : 0 < s)
    {y : ℝ} (hy : 0 < y) :
    (∫ x : Space N, poissonKernel N s x y ∂lebesgue N) = 1 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  calc
    _ = ∫ x : Space N, y ^ (-(N : ℝ)) *
        poissonKernel N s (y⁻¹ • x) 1 ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => poissonKernel_inv_smul N s x hy
    _ = y ^ (-(N : ℝ)) * (y ^ N *
        (∫ x : Space N, poissonKernel N s x 1 ∂lebesgue N)) := by
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg
        (lebesgue N) (fun x : Space N => poissonKernel N s x 1) hy.le]
      simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    _ = 1 := by
      rw [poissonKernel_integral_one N hs, mul_one, Real.rpow_neg hy.le,
        Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero N hy.ne')]

end TfcTf000.P2Fractional
end
end
