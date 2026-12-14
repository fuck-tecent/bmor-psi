import Conjectures.Tfc.Tf006.P2FractionalKernelBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Genuine second height derivative of the fundamental convolution

F044 / TF006. The actual first-derivative row is differentiated on an
actual positive-height interval. The second-kernel bound supplies every
domination premise for signed L1 density. Identification with the literal
first derivative of U then gives its literal second derivative.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

theorem rieszExtension_deriv_hasDerivAt_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z)
      (lebesgue N) ∧
    HasDerivAt (deriv (fun t : ℝ => rieszExtension alpha rho x t))
      (∫ z, extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z ∂lebesgue N) y := by
  let a : ℝ := y / 2
  let b : ℝ := y + 1
  let B : ℝ := extendedRieszSecondBound N alpha a
  let F : ℝ → Space N → ℝ := fun t z => extendedRieszHeightDerivative N alpha (x - z) t * rho z
  let F' : ℝ → Space N → ℝ := fun t z =>
    extendedRieszHeightSecondDerivative N alpha (x - z) t * rho z
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hya : a < y := by dsimp [a]; linarith
  have hyb : y < b := by dsimp [b]; linarith
  have hs : Ioo a b ∈ 𝓝 y := Ioo_mem_nhds hya hyb
  have hFmeas : ∀ᶠ t : ℝ in 𝓝 y, AEStronglyMeasurable (F t) (lebesgue N) := by
    filter_upwards [hs] with t ht
    exact (rieszExtension_hasDerivAt_height ha haN hrho x (ha0.trans ht.1)).1.aestronglyMeasurable
  have hFI : Integrable (F y) (lebesgue N) :=
    (rieszExtension_hasDerivAt_height ha haN hrho x hy).1
  have hF'meas : AEStronglyMeasurable (F' y) (lebesgue N) :=
    (extendedRieszHeightSecondDerivative_continuous_row N alpha x hy).aestronglyMeasurable.mul
      hrho.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂lebesgue N, ∀ t ∈ Ioo a b, ‖F' t z‖ ≤ B * ‖rho z‖ := by
    apply Eventually.of_forall
    intro z t ht
    change ‖extendedRieszHeightSecondDerivative N alpha (x - z) t * rho z‖ ≤ B * ‖rho z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (extendedRieszHeightSecondDerivative_uniform_norm_bound ha haN ha0 ht.1.le (x - z))
      (norm_nonneg _)
  have hBI : Integrable (fun z => B * ‖rho z‖) (lebesgue N) := hrho.norm.const_mul B
  have hdiff : ∀ᵐ z ∂lebesgue N, ∀ t ∈ Ioo a b,
      HasDerivAt (fun r : ℝ => F r z) (F' t z) t := by
    apply Eventually.of_forall
    intro z t ht
    have h := (extendedRieszHeightDerivative_hasDerivAt N alpha (x - z) (ha0.trans ht.1)).mul_const
      (rho z)
    change HasDerivAt (fun r : ℝ => extendedRieszHeightDerivative N alpha (x - z) r * rho z)
      (extendedRieszHeightSecondDerivative N alpha (x - z) t * rho z) t at h
    exact h
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hFmeas hFI hF'meas hbound hBI hdiff
  refine ⟨h.1, ?_⟩
  apply h.2.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact rieszExtension_deriv_height ha haN hrho x (mem_Ioi.mp ht)

theorem extendedRieszHeightSecondDerivative_row_integrable {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z)
      (lebesgue N) :=
  (rieszExtension_deriv_hasDerivAt_height ha haN hrho x hy).1

theorem rieszExtension_second_deriv_height {N : ℕ} {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : Integrable rho (lebesgue N)) (x : Space N) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun t : ℝ => rieszExtension alpha rho x t)) y =
      ∫ z, extendedRieszHeightSecondDerivative N alpha (x - z) y * rho z ∂lebesgue N :=
  (rieszExtension_deriv_hasDerivAt_height ha haN hrho x hy).2.deriv

end TfcTf000.P2Fractional
