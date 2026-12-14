import Conjectures.Tfc.Tf010.P2FractionalConstants
import Conjectures.Tfc.Tf010.P2FractionalDensity
import Conjectures.Tfc.Tf010.P2FractionalExtensionKernel
import Conjectures.Tfc.Tf010.P2FractionalHeightDerivative
import Conjectures.Tfc.Tf010.P2FractionalKernelBounds
import Conjectures.Tfc.Tf010.P2FractionalParameters
import Conjectures.Tfc.Tf010.P2FractionalSpatialConvolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Genuine Poisson convolution trace and finite bounded rows

F044 / TF006, CS Section 2.4 and Cabre--Sire Proposition 3.7.
The canonical Haar dilation puts every row on a fixed unit-height kernel.
Bounded continuous original density then gives a true DCT approximate
identity, including every support-boundary point. Value at height zero
is not silently identified with the boundary limit.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def poissonExtension {N : ℕ} (s : ℝ) (f : Profile N) (x : Space N) (y : ℝ) : ℝ :=
  ∫ z, poissonKernel N s z y * f (x - z) ∂lebesgue N

theorem poissonExtension_eq_source_row (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) (y : ℝ) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s (x - z) y * f z ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  unfold poissonExtension
  have h := integral_sub_left_eq_self
    (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) x
  simpa only [sub_sub_cancel] using h.symm

/-- An actual invertible Haar substitution, with its full Jacobian. -/
theorem poissonExtension_scaled (N : ℕ) (s : ℝ) (f : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    poissonExtension s f x y =
      ∫ z, poissonKernel N s z 1 * f (x - y • z) ∂lebesgue N := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  let G : Space N → ℝ := fun z => poissonKernel N s z 1 * f (x - y • z)
  have he : (fun z : Space N => poissonKernel N s z y * f (x - z)) =
      fun z => y ^ (-(N : ℝ)) * G (y⁻¹ • z) := by
    funext z
    dsimp [G]
    rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul, poissonKernel_inv_smul N s z hy]
    ring
  unfold poissonExtension
  rw [he, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg (lebesgue N) G hy.le]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  rw [Real.rpow_neg hy.le, Real.rpow_natCast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero N hy.ne'), one_mul]

theorem poissonExtension_row_integrable (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N s z y * f (x - z)) (lebesgue N) := by
  have hk := poissonKernel_integrable N hs hy
  have hm : AEStronglyMeasurable
      (fun z : Space N => poissonKernel N s z y * f (x - z)) (lebesgue N) :=
    (poissonKernel_continuous N s hy).aestronglyMeasurable.mul
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply (hk.const_mul C).mono' hm
  apply Eventually.of_forall
  intro z
  rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
  exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
    (mul_comm _ _)

theorem poissonExtension_bound (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) {y : ℝ} (hy : 0 < y) : ‖poissonExtension s f x y‖ ≤ C := by
  have hi := poissonExtension_row_integrable N hs hf hC x hy
  have hk := poissonKernel_integrable N hs hy
  calc
    _ ≤ ∫ z, ‖poissonKernel N s z y * f (x - z)‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * poissonKernel N s z y ∂lebesgue N := by
      apply integral_mono_ae hi.norm (hk.const_mul C)
      apply Eventually.of_forall
      intro z
      change ‖poissonKernel N s z y * f (x - z)‖ ≤ C * poissonKernel N s z y
      rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z hy).le]
      exact (mul_le_mul_of_nonneg_left (hC (x - z)) (poissonKernel_pos N hs z hy).le).trans_eq
        (mul_comm _ _)
    _ = C := by rw [integral_const_mul, poissonKernel_integral N hs hy, mul_one]

/-- No L1 assumption on f: its actual continuous bounded class suffices. -/
theorem poissonExtension_tendsto_trace (N : ℕ) {s : ℝ} (hs : 0 < s)
    {f : Profile N} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (x : Space N) :
    Tendsto (fun y : ℝ => poissonExtension s f x y) (𝓝[>] 0) (𝓝 (f x)) := by
  have hmeas : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun z : Space N => poissonKernel N s z 1 * f (x - y • z))
        (lebesgue N) := by
    apply Eventually.of_forall
    intro y
    have hshift : Continuous (fun z : Space N => x - y • z) := by fun_prop
    have hfshift : Continuous (fun z : Space N => f (x - y • z)) := hf.comp hshift
    have hk : Continuous (fun z : Space N => poissonKernel N s z 1) :=
      poissonKernel_continuous N s zero_lt_one
    have hprod : Continuous (fun z : Space N => poissonKernel N s z 1 * f (x - y • z)) :=
      hk.mul hfshift
    exact hprod.aestronglyMeasurable
  have hbound : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), ∀ᵐ z ∂lebesgue N,
      ‖poissonKernel N s z 1 * f (x - y • z)‖ ≤ C * poissonKernel N s z 1 := by
    apply Eventually.of_forall
    intro y
    apply Eventually.of_forall
    intro z
    rw [norm_mul, Real.norm_of_nonneg (poissonKernel_pos N hs z zero_lt_one).le]
    exact (mul_le_mul_of_nonneg_left (hC (x - y • z))
      (poissonKernel_pos N hs z zero_lt_one).le).trans_eq (mul_comm _ _)
  have hpoint : ∀ᵐ z ∂lebesgue N,
      Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f x)) := by
    apply Eventually.of_forall
    intro z
    have hshift : Continuous (fun y : ℝ => x - y • z) := by fun_prop
    have hfshift : Continuous (fun y : ℝ => f (x - y • z)) := hf.comp hshift
    have hc : Continuous (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z)) :=
      hfshift.const_mul (poissonKernel N s z 1)
    have ht : Tendsto (fun y : ℝ => poissonKernel N s z 1 * f (x - y • z))
        (𝓝 0) (𝓝 (poissonKernel N s z 1 * f (x - (0 : ℝ) • z))) :=
      hc.continuousAt.tendsto
    simpa only [zero_smul, sub_zero] using ht
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun z : Space N => C * poissonKernel N s z 1) hmeas hbound
    ((poissonKernel_integrable_one N hs).const_mul C) hpoint
  rw [integral_mul_const, poissonKernel_integral_one N hs, one_mul] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (poissonExtension_scaled N s f x (mem_Ioi.mp hy)).symm

theorem ground_poissonExtension_tendsto_density {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) {s : ℝ} (hs : 0 < s) (x : Space params.N) :
    Tendsto (fun y : ℝ => poissonExtension s (plasmaDensity (params := params) w) x y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp2
  exact poissonExtension_tendsto_trace params.N hs (plasmaDensity_continuous w hu hp2) hC x

end TfcTf000.P2Fractional
end
end


section

/-!
# Actual normalized boundary flux of the original Riesz extension

F044 / TF006, CS duality and Cabre--Sire Proposition 3.9/Remark 3.11.
The actual convolution derivative precedes the kernel normalization.
The genuine dual Poisson trace then gives the original density flux at
every point. Its mass-one bound also pays the actual near-boundary
height-gradient estimate. No fractional inversion theorem is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem dualPoisson_source_row_integrable {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => poissonKernel N (1 - s) (x - z) y * rho z) (lebesgue N) := by
  have hI := (rieszExtension_hasDerivAt_height (by linarith : 0 < 2 * s) hN hrho x hy).1
  apply (hI.const_mul (-extensionConstant s * y ^ (1 - 2 * s))).congr
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

/-- Literal derivative of U, rather than a postulated extension flux. -/
theorem rieszExtension_normalized_flux_eq_poisson {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    -extensionConstant s * y ^ (1 - 2 * s) *
        deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y =
      poissonExtension (1 - s) rho x y := by
  rw [rieszExtension_deriv_height (by linarith : 0 < 2 * s) hN hrho x hy,
    poissonExtension_eq_source_row N (1 - s) rho x y]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (-extensionConstant s * y ^ (1 - 2 * s)) *
    (extendedRieszHeightDerivative N (2 * s) (x - z) y * rho z) =
      poissonKernel N (1 - s) (x - z) y * rho z
  rw [← mul_assoc, extendedRieszKernel_normalized_dual hs hs1 hN (x - z) hy]

theorem rieszExtension_tendsto_normalized_flux {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) :
    Tendsto (fun y : ℝ => -extensionConstant s * y ^ (1 - 2 * s) *
      deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y)
      (𝓝[>] 0) (𝓝 (rho x)) := by
  have h := poissonExtension_tendsto_trace N (sub_pos.mpr hs1) hcont hC x
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x (mem_Ioi.mp hy)).symm

theorem rieszExtension_deriv_height_bound {N : ℕ} {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hN : 2 * s < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hcont : Continuous rho)
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      (C / extensionConstant s) * y ^ (2 * s - 1) := by
  have hd : 0 < extensionConstant s := extensionConstant_pos hs hs1
  have hp : 0 < y ^ (1 - 2 * s) := Real.rpow_pos_of_pos hy _
  have h := poissonExtension_bound N (sub_pos.mpr hs1) hcont hC x hy
  rw [← rieszExtension_normalized_flux_eq_poisson hs hs1 hN hrho x hy] at h
  simp only [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hd, abs_of_pos hp] at h
  have hquot : ‖deriv (fun t : ℝ => rieszExtension (2 * s) rho x t) y‖ ≤
      C / (extensionConstant s * y ^ (1 - 2 * s)) := by
    apply (le_div_iff₀ (mul_pos hd hp)).2
    simpa only [Real.norm_eq_abs, mul_comm] using h
  have hinv : (y ^ (1 - 2 * s))⁻¹ = y ^ (2 * s - 1) := by
    rw [← Real.rpow_neg hy.le]
    congr 1
    ring
  calc
    _ ≤ C / (extensionConstant s * y ^ (1 - 2 * s)) := hquot
    _ = _ := by
      rw [div_mul_eq_div_div,
        div_eq_mul_inv (C / extensionConstant s) (y ^ (1 - 2 * s)), hinv]

/-- Every original ground satisfies the genuine normalized conormal limit. -/
theorem ground_rieszExtension_tendsto_normalized_flux {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (x : Space params.N) :
    Tendsto (fun y : ℝ => -extensionConstant (fractionalOrder params.alpha) * y ^ (1 - params.alpha) *
      deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y)
      (𝓝[>] 0) (𝓝 (plasmaDensity (params := params) w x)) := by
  obtain ⟨C, hCpos, hC⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  have h := rieszExtension_tendsto_normalized_flux hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hC x
  simpa only [hAlpha] using h

/-- Actual uniform-in-space near-boundary height-gradient control. -/
theorem ground_rieszExtension_height_gradient_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ≤
        C * y ^ (params.alpha - 1) := by
  obtain ⟨K, hK, hb⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hs := hp.order_pos_lt_one
  have hd := extensionConstant_pos hs.1 hs.2
  have hAlpha : 2 * fractionalOrder params.alpha = params.alpha := by
    unfold fractionalOrder
    ring
  refine ⟨K / extensionConstant (fractionalOrder params.alpha), div_nonneg hK hd.le, ?_⟩
  intro x y hy
  have h := rieszExtension_deriv_height_bound hs.1 hs.2 hp.dimension_gt_twice_order
    (plasmaDensity_integrable w hu hp.p_eq_two) (plasmaDensity_continuous w hu hp.p_eq_two) hb x hy
  simpa only [hAlpha] using h

end TfcTf000.P2Fractional
end
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Kernel bounds actually consumed by finite weighted extension energy

F044 / TF006. The same Gamma kernel is bounded by its full radial-gradient
power. A derived auxiliary order between alpha/2 and min(alpha,1) supplies
a unit-mass Poisson majorant at the boundary. Its weighted squares have
genuine finite height integrals. These are inputs to the actual energy
proof, not an assumed energy class or a completed Hamiltonian result.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

def energyNearExponent (alpha : ℝ) : ℝ := 2 * alpha / (alpha + 2)

def rieszGradientEnvelope (N : ℕ) (alpha : ℝ) (x : Space N) (y : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2)

def energyKernelPoissonCoefficient (N : ℕ) (alpha nu : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) * 2 ^ ((alpha - nu) / 2) /
    poissonConstant N ((1 - nu) / 2)

theorem energyNearExponent_bounds {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    0 < energyNearExponent alpha ∧ alpha / 2 < energyNearExponent alpha ∧
      energyNearExponent alpha < alpha ∧ energyNearExponent alpha < 1 := by
  have hden : 0 < alpha + 2 := by linarith
  dsimp only [energyNearExponent]
  refine ⟨div_pos (by linarith) hden, ?_, ?_, ?_⟩
  · apply (lt_div_iff₀ hden).2
    nlinarith [mul_pos ha (sub_pos.mpr ha2)]
  · apply (div_lt_iff₀ hden).2
    nlinarith [sq_pos_of_pos ha]
  · apply (div_lt_iff₀ hden).2
    linarith

private theorem gradient_power_half_step {B : ℝ} (hB : 0 < B) (p : ℝ) :
    B ^ (p - 1) * Real.sqrt B = B ^ (p - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB]
  congr 1
  ring

theorem extendedRieszSpatialGradient_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszSpatialGradient N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hx : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt (norm_nonneg x) hB.le).2 (by nlinarith [sq_nonneg y])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszSpatialGradient_norm ha haN x hy]
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

theorem extendedRieszHeightDerivative_energy_bound {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖extendedRieszHeightDerivative N alpha x y‖ ≤ rieszGradientEnvelope N alpha x y := by
  have hB : 0 < ‖x‖ ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hyB : y ≤ Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
    (Real.le_sqrt hy.le hB.le).2 (by nlinarith [sq_nonneg ‖x‖])
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  rw [extendedRieszHeightDerivative_norm ha haN x hy]
  calc
    _ = rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) * y := by ring
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1) *
          Real.sqrt (‖x‖ ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_left hyB (mul_nonneg hc (Real.rpow_nonneg hB.le _))
    _ = rieszGradientEnvelope N alpha x y := by
      rw [mul_assoc, gradient_power_half_step hB]
      unfold rieszGradientEnvelope
      congr 2
      ring

/-- Actual positive-height Poisson factor, with its proved nonzero coefficient. -/
theorem energyPower_poisson_factorization (N : ℕ) {nu : ℝ} (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) =
      y ^ (nu - 1) / poissonConstant N ((1 - nu) / 2) *
        poissonKernel N ((1 - nu) / 2) x y := by
  have hc : poissonConstant N ((1 - nu) / 2) ≠ 0 :=
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2)).ne'
  have he : -((N : ℝ) + 2 * ((1 - nu) / 2)) / 2 =
      (nu - (N : ℝ) - 1) / 2 := by ring
  have hpy : y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2)) = 1 := by
    rw [← Real.rpow_add hy, show nu - 1 + 2 * ((1 - nu) / 2) = 0 by ring,
      Real.rpow_zero]
  unfold poissonKernel
  rw [he]
  calc
    _ = (y ^ (nu - 1) * y ^ (2 * ((1 - nu) / 2))) *
        (poissonConstant N ((1 - nu) / 2) / poissonConstant N ((1 - nu) / 2)) *
        (‖x‖ ^ 2 + y ^ 2) ^ ((nu - (N : ℝ) - 1) / 2) := by
      rw [hpy, div_self hc]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      ring

theorem energyKernelPoissonCoefficient_pos {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu1 : nu < 1) :
    0 < energyKernelPoissonCoefficient N alpha nu := by
  unfold energyKernelPoissonCoefficient
  exact div_pos (mul_pos (mul_pos (rieszConstant_pos ha haN) (sub_pos.mpr haN))
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _))
    (poissonConstant_pos (N := N) (by linarith : 0 < (1 - nu) / 2))

/-- The auxiliary order is later discharged by energyNearExponent_bounds. -/
theorem rieszGradientEnvelope_poisson_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha x y ≤ rieszConstant N alpha * ((N : ℝ) - alpha) +
      energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
        poissonKernel N ((1 - nu) / 2) x y := by
  let B : ℝ := ‖x‖ ^ 2 + y ^ 2
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg ‖x‖, sq_pos_of_pos hy]
  have hdelta : 0 ≤ (alpha - nu) / 2 := by linarith
  have hpow : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤
      1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
    by_cases hb : B ≤ 2
    · have he : B ^ ((alpha - (N : ℝ) - 1) / 2) =
          B ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hB]
        congr 1
        ring
      rw [he]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB.le hb hdelta)
        (Real.rpow_nonneg hB.le _)).trans (by linarith)
    · have hb1 : 1 ≤ B := by linarith
      have hsmall : B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le hb1
            (show (alpha - (N : ℝ) - 1) / 2 ≤ 0 by linarith)
      have hpos : 0 ≤ 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hB.le _)
      linarith
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  change rieszConstant N alpha * ((N : ℝ) - alpha) * B ^ ((alpha - (N : ℝ) - 1) / 2) ≤ _
  calc
    _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) *
        (1 + 2 ^ ((alpha - nu) / 2) * B ^ ((nu - (N : ℝ) - 1) / 2)) :=
      mul_le_mul_of_nonneg_left hpow hc
    _ = _ := by
      dsimp only [B]
      rw [energyPower_poisson_factorization N hnu1 x hy]
      simp only [energyKernelPoissonCoefficient, div_eq_mul_inv]
      ring

/-- Both near-boundary square weights have actual finite improper integrals. -/
theorem energyNear_square_weights_integrable {alpha : ℝ} (ha : 0 < alpha) (ha2 : alpha < 2) :
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) *
      (1 + y ^ (energyNearExponent alpha - 1)) ^ 2) (Ioc 0 1) ∧
    IntegrableOn (fun y : ℝ => y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2) (Ioc 0 1) := by
  have hnu := (energyNearExponent_bounds ha ha2).2.1
  have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h2 : IntegrableOn (fun y : ℝ => y ^ (energyNearExponent alpha - alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  have h3 : IntegrableOn (fun y : ℝ => y ^ (2 * energyNearExponent alpha - alpha - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
  constructor
  · apply (h1.add ((h2.const_mul 2).add h3)).congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (1 - alpha) + (2 * y ^ (energyNearExponent alpha - alpha) +
      y ^ (2 * energyNearExponent alpha - alpha - 1)) =
        y ^ (1 - alpha) * (1 + y ^ (energyNearExponent alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hp1 : y ^ (1 - alpha) * y ^ (energyNearExponent alpha - 1) =
        y ^ (energyNearExponent alpha - alpha) := by
      rw [← Real.rpow_add hypos]
      congr 1
      ring
    have hp2 : y ^ (1 - alpha) * (y ^ (energyNearExponent alpha - 1)) ^ 2 =
        y ^ (2 * energyNearExponent alpha - alpha - 1) := by
      rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
      congr 1
      ring
    calc
      _ = y ^ (1 - alpha) + (2 * (y ^ (1 - alpha) *
          y ^ (energyNearExponent alpha - 1)) + y ^ (1 - alpha) *
          (y ^ (energyNearExponent alpha - 1)) ^ 2) := by rw [hp1, hp2]
      _ = _ := by ring
  · have h : IntegrableOn (fun y : ℝ => y ^ (alpha - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1
    apply h.congr_fun _ measurableSet_Ioc
    intro y hy
    change y ^ (alpha - 1) = y ^ (1 - alpha) * (y ^ (alpha - 1)) ^ 2
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    rw [pow_two, ← mul_assoc, ← Real.rpow_add hypos, ← Real.rpow_add hypos]
    congr 1
    ring

theorem energyFar_height_weight_integrable {N : ℕ} {alpha : ℝ}
    (haN : alpha < (N : ℝ)) :
    IntegrableOn (fun y : ℝ => y ^ (alpha - (N : ℝ) - 1)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

end TfcTf000.P2Fractional
end
end


section

/-!
# Actual original convolution gradients at the energy boundary

F044 / TF006. The signed L1 row, genuine Frechet derivative and actual
unit-mass Poisson row precede the norm inequality. The original consumer
discharges every density and auxiliary-order hypothesis and gives an
actual finite height majorant for the weighted gradient-square sum.
No joint space-height integrability or finite energy is asserted yet.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

theorem rieszExtension_spatial_gradient_energy_bound {N : ℕ} {alpha nu : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hnu : nu ≤ alpha) (hnu1 : nu < 1)
    {rho : Profile N} (hrho : Integrable rho (lebesgue N))
    {C : ℝ} (hC : ∀ z, ‖rho z‖ ≤ C) (x : Space N) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun w : Space N => rieszExtension alpha rho w y) x‖ ≤
      rieszConstant N alpha * ((N : ℝ) - alpha) * (∫ z, ‖rho z‖ ∂lebesgue N) +
        energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hs : 0 < (1 - nu) / 2 := by linarith
  have hrow := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hPk : Integrable (fun z : Space N => poissonKernel N ((1 - nu) / 2) (x - z) y)
      (lebesgue N) := (poissonKernel_integrable N hs hy).comp_sub_left x
  have hA := hrho.norm.const_mul (rieszConstant N alpha * ((N : ℝ) - alpha))
  have hB := hPk.const_mul (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1))
  rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
  calc
    _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
        (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N := by
      apply integral_mono_ae hrow.norm (hA.add hB)
      apply Eventually.of_forall
      intro z
      change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤
        rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
          (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
            poissonKernel N ((1 - nu) / 2) (x - z) y
      rw [norm_smul]
      have hcoef : 0 ≤ energyKernelPoissonCoefficient N alpha nu :=
        (energyKernelPoissonCoefficient_pos ha haN hnu1).le
      have hprod : 0 ≤ energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
          poissonKernel N ((1 - nu) / 2) (x - z) y :=
        mul_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hy.le _))
          (poissonKernel_pos N hs (x - z) hy).le
      calc
        _ ≤ ‖rho z‖ * (rieszConstant N alpha * ((N : ℝ) - alpha) +
            energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) :=
          mul_le_mul_of_nonneg_left
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans
              (rieszGradientEnvelope_poisson_bound ha haN hnu hnu1 (x - z) hy))
            (norm_nonneg _)
        _ = rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * ‖rho z‖ := by ring
        _ ≤ rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ +
            (energyKernelPoissonCoefficient N alpha nu * y ^ (nu - 1) *
              poissonKernel N ((1 - nu) / 2) (x - z) y) * C := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC z) hprod)
        _ = _ := by ring
    _ = (∫ z, rieszConstant N alpha * ((N : ℝ) - alpha) * ‖rho z‖ ∂lebesgue N) +
        (∫ z, (energyKernelPoissonCoefficient N alpha nu * C * y ^ (nu - 1)) *
          poissonKernel N ((1 - nu) / 2) (x - z) y ∂lebesgue N) := by
      simpa only [Pi.add_apply] using integral_add hA hB
    _ = _ := by
      rw [integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun z : Space N => poissonKernel N ((1 - nu) / 2) z y)
          (lebesgue N) x,
        poissonKernel_integral N hs hy, mul_one]

/-- The auxiliary order and both density hypotheses are derived for every original ground. -/
theorem ground_rieszExtension_spatial_gradient_energy_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N, ∀ y : ℝ, 0 < y →
      ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
        C * (1 + y ^ (energyNearExponent params.alpha - 1)) := by
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hnu := energyNearExponent_bounds ha ha2
  obtain ⟨K, hK, hKbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  let A : ℝ := rieszConstant params.N params.alpha * ((params.N : ℝ) - params.alpha) *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let B : ℝ := energyKernelPoissonCoefficient params.N params.alpha
    (energyNearExponent params.alpha) * K
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le)
      (integral_nonneg fun _ => norm_nonneg _)
  have hB : 0 ≤ B :=
    mul_nonneg (energyKernelPoissonCoefficient_pos ha haN hnu.2.2.2).le hK
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  intro x y hy
  have h := rieszExtension_spatial_gradient_energy_bound ha haN hnu.2.2.1.le hnu.2.2.2
    (plasmaDensity_integrable w hu hp.p_eq_two) hKbound x hy
  change ‖fderiv ℝ (fun z : Space params.N =>
    rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ≤
      (A + B) * (1 + y ^ (energyNearExponent params.alpha - 1))
  calc
    _ ≤ A + B * y ^ (energyNearExponent params.alpha - 1) := h
    _ ≤ _ := by nlinarith [mul_nonneg hA (Real.rpow_nonneg hy.le (energyNearExponent params.alpha - 1))]

/-- An actual finite height majorant for the two original weighted gradient squares.
Joint spatial-height measurability and the spatial far tail are separate later obligations. -/
theorem ground_weighted_gradient_near_majorant {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioc 0 1) ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ b y) ∧
      ∀ x : Space params.N, ∀ y ∈ Ioc (0 : ℝ) 1,
        y ^ (1 - params.alpha) *
          (‖fderiv ℝ (fun z : Space params.N =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 +
            ‖deriv (fun t : ℝ =>
              rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2) ≤ b y := by
  obtain ⟨C, hC, hCbound⟩ := ground_rieszExtension_spatial_gradient_energy_bound hp w hu
  obtain ⟨D, hD, hDbound⟩ := ground_rieszExtension_height_gradient_bound hp w hu
  have ha := hp.isAdmissible.alpha_pos
  have ha2 : params.alpha < 2 := hp.2.2.1
  have hI := energyNear_square_weights_integrable ha ha2
  let b : ℝ → ℝ := fun y =>
    C ^ 2 * (y ^ (1 - params.alpha) * (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
    D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
  refine ⟨b, ?_, ?_, ?_⟩
  · convert (hI.1.const_mul (C ^ 2)).add (hI.2.const_mul (D ^ 2)) using 1 <;> rfl
  · intro y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    change 0 ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact add_nonneg
      (mul_nonneg (sq_nonneg C) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
      (mul_nonneg (sq_nonneg D) (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)))
  · intro x y hy
    have hypos : 0 < y := (mem_Ioc.mp hy).1
    have hg := hCbound x y hypos
    have hh := hDbound x y hypos
    have hgsq : ‖fderiv ℝ (fun z : Space params.N =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) z y) x‖ ^ 2 ≤
        (C * (1 + y ^ (energyNearExponent params.alpha - 1))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hg 2
    have hhsq : ‖deriv (fun t : ℝ =>
          rieszExtension params.alpha (plasmaDensity (params := params) w) x t) y‖ ^ 2 ≤
        (D * y ^ (params.alpha - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hh 2
    have h := mul_le_mul_of_nonneg_left (add_le_add hgsq hhsq)
      (Real.rpow_nonneg hypos.le (1 - params.alpha))
    change _ ≤ C ^ 2 * (y ^ (1 - params.alpha) *
      (1 + y ^ (energyNearExponent params.alpha - 1)) ^ 2) +
        D ^ 2 * (y ^ (1 - params.alpha) * (y ^ (params.alpha - 1)) ^ 2)
    exact h.trans_eq (by ring)

end TfcTf000.P2Fractional
end
end


section

/-!
# Actual joint gradient energy near the boundary on bounded spatial sets

F044 / TF006. The explicit kernel rows are jointly measurable. Their
already proved finite positive-height rows identify the literal spatial
and height derivatives. The actual original-ground height majorant then
pays the joint integral on every closed spatial ball and 0 < y <= 1.
Spatial infinity, large heights and full weighted energy are separate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- The actual squared derivatives, with the source extension weight. -/
def weightedGradientEnergyDensity {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (p : Space N × ℝ) : ℝ :=
  p.2 ^ (1 - alpha) *
    (‖fderiv ℝ (fun x : Space N => rieszExtension alpha rho x p.2) p.1‖ ^ 2 +
      ‖deriv (fun y : ℝ => rieszExtension alpha rho p.1 y) p.2‖ ^ 2)

theorem weightedGradientEnergyDensity_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N)
    (x : Space N) {y : ℝ} (hy : 0 < y) :
    0 ≤ weightedGradientEnergyDensity alpha rho (x, y) := by
  exact mul_nonneg (Real.rpow_nonneg hy.le _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem joint_gradient_rows_stronglyMeasurable {N : ℕ} (alpha : ℝ)
    {rho : Profile N} (hrho : Continuous rho) :
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N) ∧
    StronglyMeasurable (fun p : Space N × ℝ =>
      ∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  have hx : Measurable (fun p : (Space N × ℝ) × Space N => p.1.1 - p.2) :=
    measurable_fst.fst.sub measurable_snd
  have hy : Measurable (fun p : (Space N × ℝ) × Space N => p.1.2) :=
    measurable_fst.snd
  have hB : Measurable (fun p : (Space N × ℝ) × Space N =>
      ‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) :=
    (hx.norm.pow_const (2 : ℕ)).add (hy.pow_const (2 : ℕ))
  have hR : Measurable (fun p : (Space N × ℝ) × Space N => rho p.2) :=
    hrho.measurable.comp measurable_snd
  have hscale : Measurable (fun p : (Space N × ℝ) × Space N =>
      rieszConstant N alpha * (alpha - (N : ℝ)) *
        (‖p.1.1 - p.2‖ ^ 2 + p.1.2 ^ 2) ^ ((alpha - (N : ℝ)) / 2 - 1)) :=
    measurable_const.mul (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))
  have hinner : Measurable (fun p : (Space N × ℝ) × Space N =>
      innerSL ℝ (p.1.1 - p.2)) :=
    (innerSL ℝ).continuous.measurable.comp hx
  have hG : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      rho p.2 • extendedRieszSpatialGradient N alpha (p.1.1 - p.2) p.1.2) := by
    convert (hR.smul (hscale.smul hinner)).stronglyMeasurable using 1 <;> rfl
  have hD : StronglyMeasurable (fun p : (Space N × ℝ) × Space N =>
      extendedRieszHeightDerivative N alpha (p.1.1 - p.2) p.1.2 * rho p.2) := by
    convert (((measurable_const.mul hy).mul
      (hB.pow_const ((alpha - (N : ℝ)) / 2 - 1))).mul hR).stronglyMeasurable using 1 <;> rfl
  exact ⟨hG.integral_prod_right', hD.integral_prod_right'⟩

/-- Joint measurability of the literal derivatives on any positive-height measurable set.
The explicit row integrals are finite before they are substituted for derivatives. -/
theorem weightedGradientEnergyDensity_aestronglyMeasurable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hrhoC : Continuous rho)
    (mu : Measure (Space N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable (weightedGradientEnergyDensity alpha rho)
      (mu.prod (volume.restrict T)) := by
  obtain ⟨hG, hD⟩ := joint_gradient_rows_stronglyMeasurable alpha hrhoC
  have hJ : Measurable (fun p : Space N × ℝ =>
      p.2 ^ (1 - alpha) *
        (‖∫ z, rho z • extendedRieszSpatialGradient N alpha (p.1 - z) p.2 ∂lebesgue N‖ ^ 2 +
          ‖∫ z, extendedRieszHeightDerivative N alpha (p.1 - z) p.2 * rho z ∂lebesgue N‖ ^ 2)) :=
    (measurable_snd.pow_const (1 - alpha)).mul
      ((hG.norm.measurable.pow_const (2 : ℕ)).add
        (hD.norm.measurable.pow_const (2 : ℕ)))
  have hAE : ∀ᵐ p : Space N × ℝ ∂mu.prod (volume.restrict T), p.2 ∈ T :=
    (Measure.ae_prod_iff_ae_ae (hT.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem hT)
  apply hJ.stronglyMeasurable.aestronglyMeasurable.congr
  filter_upwards [hAE] with p hp
  rw [weightedGradientEnergyDensity,
    rieszExtension_fderiv_spatial ha haN hrho p.1 (hTpos p.2 hp),
    rieszExtension_deriv_height ha haN hrho p.1 (hTpos p.2 hp)]

theorem ground_weightedGradientEnergyDensity_aestronglyMeasurable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (mu : Measure (Space params.N)) {T : Set ℝ} (hT : MeasurableSet T)
    (hTpos : ∀ y ∈ T, 0 < y) :
    AEStronglyMeasurable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (mu.prod (volume.restrict T)) :=
  weightedGradientEnergyDensity_aestronglyMeasurable
    hp.isAdmissible.alpha_pos hp.isAdmissible.alpha_lt_N
    (plasmaDensity_integrable w hu hp.p_eq_two)
    (plasmaDensity_continuous w hu hp.p_eq_two) mu hT hTpos

/-- Every original ground has finite joint near-boundary gradient energy on each spatial ball. -/
theorem ground_weightedGradientEnergy_near_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (R : ℝ) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)).prod
        (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : IsFiniteMeasureOnCompacts (lebesgue params.N) := by
    unfold lebesgue
    infer_instance
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) R)
  letI : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  obtain ⟨b, hbI, hb0, hb⟩ := ground_weighted_gradient_near_majorant hp w hu
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu (T := Ioc (0 : ℝ) 1)
    measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  apply (hbI.comp_snd mu).mono' hM
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha
      (plasmaDensity (params := params) w) p.1 (mem_Ioc.mp hp).1)]
  exact hb p.1 p.2 hp

end TfcTf000.P2Fractional
end
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual spatial far tail of the original weighted extension energy

F044 / TF006. A compact source gives an actual uniform positive-height
gradient tail. The exact norm-power tail is integrable by the proved Haar
polar formula, including N=1. The original hypotheses imply
2*alpha < N+2; hence the squared tail integrates in space and its boundary
weight integrates over (0,1]. This completes only the near-height part.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def energySpatialTailCoefficient (N : ℕ) (alpha : ℝ) : ℝ :=
  rieszConstant N alpha * ((N : ℝ) - alpha) *
    (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1)

/-- Genuine spatial tail integrability for the exact arbitrary real power. -/
theorem norm_rpow_spatial_tail_integrable {N : ℕ} (hN : 1 ≤ N) {e R : ℝ}
    (hR : 0 < R) (he : (N : ℝ) + e < 0) :
    IntegrableOn (fun x : Space N => ‖x‖ ^ e)
      (Metric.closedBall (0 : Space N) R)ᶜ (lebesgue N) := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let f : ℝ → ℝ := (Ioi R).indicator (fun r : ℝ => r ^ e)
  have hexp : (N : ℝ) - 1 + e < -1 := by linarith
  have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 + e)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt hexp hR
  have hscalar : Integrable ((Ioi R).indicator
      (fun r : ℝ => r ^ ((N : ℝ) - 1 + e))) volume :=
    htail.integrable_indicator measurableSet_Ioi
  have hweighted : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Ioi 0) volume := by
    apply hscalar.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    by_cases hrR : r ∈ Ioi R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one,
        ← Real.rpow_add (mem_Ioi.mp hr)]
    · simp only [f, indicator_of_notMem hrR, mul_zero]
  have hradial : Integrable (fun x : Space N => f ‖x‖) (lebesgue N) :=
    (integrable_fun_norm_addHaar (lebesgue N)).2
      (by simpa [Space, smul_eq_mul] using hweighted)
  apply (integrable_indicator_iff measurableSet_closedBall.compl).1
  apply hradial.congr
  filter_upwards [] with x
  by_cases hx : x ∈ (Metric.closedBall (0 : Space N) R)ᶜ
  · have hxR : ‖x‖ ∈ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_mem hxR, indicator_of_mem hx]
  · have hxR : ‖x‖ ∉ Ioi R := by
      simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_Ioi] using hx
    simp only [f, indicator_of_notMem hxR, indicator_of_notMem hx]

private theorem rieszGradientEnvelope_source_tail {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hR : 0 < R)
    (x z : Space N) (hx : 2 * R ≤ ‖x‖) (hz : ‖z‖ < R) {y : ℝ} (hy : 0 < y) :
    rieszGradientEnvelope N alpha (x - z) y ≤
      energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hhpos : 0 < ‖x‖ / 2 := half_pos hxpos
  have hdist : ‖x‖ / 2 ≤ ‖x - z‖ := by
    have h := norm_sub_norm_le x z
    linarith
  have hbase : (‖x‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 :=
    (pow_le_pow_left₀ hhpos.le hdist 2).trans (le_add_of_nonneg_right (sq_nonneg y))
  have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hhpos) hbase
    (by linarith : (alpha - (N : ℝ) - 1) / 2 ≤ 0)
  have heq : ((‖x‖ / 2) ^ 2) ^ ((alpha - (N : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) ^ (alpha - (N : ℝ) - 1) * ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
    rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul hhpos.le]
    have he : (2 : ℝ) * ((alpha - (N : ℝ) - 1) / 2) = alpha - (N : ℝ) - 1 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he]
    have hh : ‖x‖ / 2 = (1 / 2 : ℝ) * ‖x‖ := by ring
    rw [hh, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg x)]
  have hc : 0 ≤ rieszConstant N alpha * ((N : ℝ) - alpha) :=
    mul_nonneg (rieszConstant_pos ha haN).le (sub_pos.mpr haN).le
  unfold rieszGradientEnvelope energySpatialTailCoefficient
  exact (mul_le_mul_of_nonneg_left (hpow.trans_eq heq) hc).trans_eq (by ring)

/-- Both literal derivatives have the same compact-source spatial decay for every y>0. -/
theorem rieszExtension_gradient_spatial_tail_bound {N : ℕ} {alpha R : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (hR : 0 < R)
    (hsupp : ∀ z : Space N, R ≤ ‖z‖ → rho z = 0)
    (x : Space N) (hx : 2 * R ≤ ‖x‖) {y : ℝ} (hy : 0 < y) :
    ‖fderiv ℝ (fun z : Space N => rieszExtension alpha rho z y) x‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) ∧
    ‖deriv (fun t : ℝ => rieszExtension alpha rho x t) y‖ ≤
        energySpatialTailCoefficient N alpha * (∫ z, ‖rho z‖ ∂lebesgue N) *
          ‖x‖ ^ (alpha - (N : ℝ) - 1) := by
  let C : ℝ := energySpatialTailCoefficient N alpha * ‖x‖ ^ (alpha - (N : ℝ) - 1)
  have hmajor : Integrable (fun z : Space N => C * ‖rho z‖) (lebesgue N) :=
    hrho.norm.const_mul C
  have hG := extendedRieszSpatialGradient_row_integrable ha haN hrho x hy
  have hD := (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have henv (z : Space N) (hz : rho z ≠ 0) :
      rieszGradientEnvelope N alpha (x - z) y ≤ C := by
    have hzR : ‖z‖ < R := lt_of_not_ge fun hzR => hz (hsupp z hzR)
    exact rieszGradientEnvelope_source_tail ha haN hR x z hx hzR hy
  constructor
  · rw [rieszExtension_fderiv_spatial ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hG.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖rho z • extendedRieszSpatialGradient N alpha (x - z) y‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, zero_smul, norm_zero, mul_zero, le_refl]
        · rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszSpatialGradient_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring
  · rw [rieszExtension_deriv_height ha haN hrho x hy]
    calc
      _ ≤ ∫ z, ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ∂lebesgue N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * ‖rho z‖ ∂lebesgue N := by
        apply integral_mono_ae hD.norm hmajor
        apply Eventually.of_forall
        intro z
        change ‖extendedRieszHeightDerivative N alpha (x - z) y * rho z‖ ≤ C * ‖rho z‖
        by_cases hz : rho z = 0
        · simp only [hz, mul_zero, norm_zero, le_refl]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            ((extendedRieszHeightDerivative_energy_bound ha haN (x - z) hy).trans (henv z hz))
            (norm_nonneg _)
      _ = _ := by rw [integral_const_mul]; dsimp only [C]; ring

/-- The true original compact source discharges the far-space assumptions. -/
theorem ground_weightedGradientEnergy_near_compl_closedBall_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧
      Integrable
        (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
        (((lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ).prod
          (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let R : ℝ := |w.supportRadius| + 1
  let L : ℝ := 2 * R
  let e : ℝ := params.alpha - (params.N : ℝ) - 1
  let C : ℝ := energySpatialTailCoefficient params.N params.alpha *
    (∫ z, ‖plasmaDensity (params := params) w z‖ ∂lebesgue params.N)
  let mu : Measure (Space params.N) :=
    (lebesgue params.N).restrict (Metric.closedBall (0 : Space params.N) L)ᶜ
  have hR : 0 < R := by dsimp only [R]; linarith [abs_nonneg w.supportRadius]
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha := hp.isAdmissible.alpha_pos
  have haN := hp.isAdmissible.alpha_lt_N
  have ha2 : params.alpha < 2 := hp.2.2.1
  have he : (params.N : ℝ) + 2 * e < 0 := by dsimp only [e]; linarith
  have hX := (norm_rpow_spatial_tail_integrable hp.1 hL he).const_mul (2 * C ^ 2)
  have hY : IntegrableOn (fun y : ℝ => y ^ (1 - params.alpha)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith : -1 < 1 - params.alpha)).1
  have hM := ground_weightedGradientEnergyDensity_aestronglyMeasurable hp w hu mu
    (T := Ioc (0 : ℝ) 1) measurableSet_Ioc (fun y hy => (mem_Ioc.mp hy).1)
  have hAE_X : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.1 ∈ (Metric.closedBall (0 : Space params.N) L)ᶜ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.compl.preimage measurable_fst)).2 (by
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
      exact Eventually.of_forall fun _ => hx)
  have hAE_Y : ∀ᵐ p : Space params.N × ℝ ∂mu.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      p.2 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).2
      (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioc)
  refine ⟨L, hL, ?_⟩
  apply (hX.mul_prod hY).mono' hM
  filter_upwards [hAE_X, hAE_Y] with p hx hy
  have hypos : 0 < p.2 := (mem_Ioc.mp hy).1
  have hxnorm : L < ‖p.1‖ := by
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hsupp : ∀ z : Space params.N, R ≤ ‖z‖ → plasmaDensity (params := params) w z = 0 := by
    intro z hz
    apply plasmaDensity_zero_exterior w
    have hw := le_abs_self w.supportRadius
    dsimp only [R] at hz
    linarith
  have h := rieszExtension_gradient_spatial_tail_bound ha haN
    (plasmaDensity_integrable w hu hp.p_eq_two) hR hsupp p.1 hxnorm.le hypos
  have hG := pow_le_pow_left₀ (norm_nonneg _) h.1 2
  have hD := pow_le_pow_left₀ (norm_nonneg _) h.2 2
  have hpow : (C * ‖p.1‖ ^ e) ^ 2 = C ^ 2 * ‖p.1‖ ^ (2 * e) := by
    rw [mul_pow, ← Real.rpow_natCast (‖p.1‖ ^ e) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg
    (weightedGradientEnergyDensity_nonneg params.alpha (plasmaDensity (params := params) w) p.1 hypos)]
  change p.2 ^ (1 - params.alpha) *
    (‖fderiv ℝ (fun z : Space params.N =>
        rieszExtension params.alpha (plasmaDensity (params := params) w) z p.2) p.1‖ ^ 2 +
      ‖deriv (fun t : ℝ => rieszExtension params.alpha (plasmaDensity (params := params) w) p.1 t) p.2‖ ^ 2) ≤
    (2 * C ^ 2 * ‖p.1‖ ^ (2 * e)) * p.2 ^ (1 - params.alpha)
  have hs := mul_le_mul_of_nonneg_left (add_le_add hG hD)
    (Real.rpow_nonneg hypos.le (1 - params.alpha))
  change _ ≤ p.2 ^ (1 - params.alpha) * ((C * ‖p.1‖ ^ e) ^ 2 + (C * ‖p.1‖ ^ e) ^ 2) at hs
  rw [hpow] at hs
  exact hs.trans_eq (by ring)

/-- Full space, but still only 0<y<=1: no large-height energy is inferred. -/
theorem ground_weightedGradientEnergy_near_integrable {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) :
    Integrable
      (weightedGradientEnergyDensity params.alpha (plasmaDensity (params := params) w))
      ((lebesgue params.N).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  obtain ⟨L, hL, hfar⟩ := ground_weightedGradientEnergy_near_compl_closedBall_integrable hp w hu
  have hnear := ground_weightedGradientEnergy_near_closedBall_integrable hp w hu L
  have hsum := hnear.add_measure hfar
  rw [← Measure.add_prod, Measure.restrict_add_restrict_compl measurableSet_closedBall] at hsum
  exact hsum

end TfcTf000.P2Fractional
end
end
