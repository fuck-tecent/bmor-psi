import Conjectures.Tfc.Tf028.AlphaZeroCriticalCorrelation
import Conjectures.Tfc.Tf028.AlphaZeroCriticalIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual nonnegative near Fatou bound without logarithmic regularity

F040, original shape-proof (5.2). The near energy at alpha=0 is first
treated as its genuine extended nonnegative integral, possibly infinite.
Actual L2 distance, translation isometry and the paid correlation estimate
give pointwise convergence. Fatou supplies the lower bound without a rate
or uniform near seminorm. The original-state consumer pays all positive
alpha integrability and unit moments; it does not assume a liminf bound.
Finiteness of the ball's zero-alpha near integral and the NEGATIVE-coefficient
energy consequence remain separate consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

def extendedNearTranslationIntegral {N : ℕ} (alpha : ℝ) (rho : Profile N) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (criticalNearKernel N alpha z * translationError rho z) ∂lebesgue N

theorem criticalNearIntegrand_nonneg {N : ℕ} (alpha : ℝ) (rho : Profile N) (z : Space N) :
    0 ≤ criticalNearKernel N alpha z * translationError rho z := by
  have hK : 0 ≤ criticalNearKernel N alpha z := by
    by_cases hz : z ∈ Metric.ball (0 : Space N) 1
    · simpa only [criticalNearKernel, indicator_of_mem hz] using Real.rpow_nonneg (norm_nonneg z) _
    · simp only [criticalNearKernel, indicator_of_notMem hz, le_refl]
  exact mul_nonneg hK (massL2_nonneg _)

theorem nearTranslationIntegral_ofReal_eq {N : ℕ} (hN : 1 ≤ N) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    ENNReal.ofReal (nearTranslationIntegral alpha rho) = extendedNearTranslationIntegral alpha rho :=
  ofReal_integral_eq_lintegral_ofReal (nearTranslation_integrable hN ha haN hrho)
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg alpha rho z)

theorem criticalNearKernel_tendsto {alpha : ℕ → ℝ}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) {N : ℕ} {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => criticalNearKernel N (alpha n) z) atTop (𝓝 (criticalNearKernel N 0 z)) := by
  by_cases hzin : z ∈ Metric.ball (0 : Space N) 1
  · have hn : ‖z‖ ≠ 0 := (norm_pos_iff.mpr hz).ne'
    have hpow := (Real.continuousAt_const_rpow hn).tendsto.comp (ha.sub_const (N : ℝ))
    simpa only [criticalNearKernel, indicator_of_mem hzin, Function.comp_def] using hpow
  · simp only [criticalNearKernel, indicator_of_notMem hzin]
    exact tendsto_const_nhds

/-- This is extended-valued Fatou: even an infinite near liminf is allowed.
Only the alleged actual unit-density L2 limit is a conditional antecedent. -/
theorem critical_near_fatou_of_unit_density_limit {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {rho : ℕ → Profile N} {g : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hapos : ∀ n, 0 < alpha n) (haN : ∀ n, alpha n < (N : ℝ))
    (hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1)
    (hg : MemLp g 2 (lebesgue N)) (hMg : massL2 g = 1)
    (hlimit : Tendsto (fun n => massL2 (rho n - g)) atTop (𝓝 (0 : ℝ))) :
    extendedNearTranslationIntegral 0 g ≤
      liminf (fun n => extendedNearTranslationIntegral (alpha n) (rho n)) atTop := by
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℕ → Space N → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (criticalNearKernel N (alpha n) z * translationError (rho n) z)
  have hF : ∀ n, AEMeasurable (F n) (lebesgue N) := fun n =>
    (nearTranslation_integrable hN (hapos n) (haN n) (hrho n).1).aemeasurable.ennreal_ofReal
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ 0 := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto (fun n => F n z) atTop
      (𝓝 (ENNReal.ofReal (criticalNearKernel N 0 z * translationError g z))) := by
    filter_upwards [hne] with z hz
    have hK := criticalNearKernel_tendsto ha hz
    have hE := translationError_tendsto_of_unit_density_limit (Eventually.of_forall hrho) hg hMg hlimit z
    exact ENNReal.tendsto_ofReal (hK.mul hE)
  have heq : (∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N) =
      extendedNearTranslationIntegral 0 g := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with z hz
    exact hz.liminf_eq
  calc
    _ = ∫⁻ z, liminf (fun n => F n z) atTop ∂lebesgue N := heq.symm
    _ ≤ _ := lintegral_liminf_le' hF

/-- Every original critical sequence supplies all finite-integral/unit-mass
inputs. No logarithmic regularity or desired near liminf is assumed. -/
theorem original_ground_critical_near_fatou_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    extendedNearTranslationIntegral 0 (ballTrial N) ≤
      liminf (fun n => ENNReal.ofReal (nearTranslationIntegral (alpha n)
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))))) atTop := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  have hrho : ∀ n, MemLp (rho n) 2 (lebesgue N) ∧ massL2 (rho n) = 1 := by
    intro n
    exact ⟨(ground_normalized_density_data (hu n) (by rfl)).1,
      (ground_critical_density_moments (hu n) rfl).2⟩
  have hpos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have haN : ∀ n, alpha n < (N : ℝ) := fun n => (hu n).isAdmissible.alpha_lt_N
  have hfatou := critical_near_fatou_of_unit_density_limit hN ha hpos haN hrho
    (ballTrial_memLp N 2) (ballTrial_massL2 hN) hlimit
  have heq : (fun n => extendedNearTranslationIntegral (alpha n) (rho n)) =
      (fun n => ENNReal.ofReal (nearTranslationIntegral (alpha n) (rho n))) := by
    funext n
    exact (nearTranslationIntegral_ofReal_eq hN (hpos n) (haN n) (hrho n).1).symm
  rw [heq] at hfatou
  exact hfatou

end TfcTf000.AlphaZero
