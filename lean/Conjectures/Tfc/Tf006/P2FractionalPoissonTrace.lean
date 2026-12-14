import Conjectures.Tfc.Tf006.P2FractionalPoissonMass
import Conjectures.Tfc.Tf006.P2FractionalDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
