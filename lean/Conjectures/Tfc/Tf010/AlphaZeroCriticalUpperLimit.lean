import Conjectures.Tfc.Tf010.AlphaZeroCriticalFarConvergence
import Conjectures.Tfc.Tf010.AlphaZeroCriticalFatou
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual critical first-order upper limit, with the negative near sign

F040, original shape-proof (5.2)-(5.3). Nonnegative extended near Fatou and
the genuine Gamma coefficient limit imply an eventual upper bound for the
NEGATIVE near contribution, even when the positive near integrals diverge.
The actual original first-order identity and the paid whole far convergence
then give the original energy quotient upper limit. It is stated as the
exact eventual upper-bound property, valid also for a minus-infinite upper
limit; no unjustified finite-real limsup convention or bounded near energy
is introduced. Only the alleged density-ball L2 limit is conditional, as
in the source contradiction. The improving fixed trial remains separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

/-- Extended lower limits retain a possibly infinite positive near term.
Transport through a nonnegative convergent coefficient preserves exactly
the eventual upper bound after negation; no upper bound on v is required. -/
theorem negative_near_eventual_upper {c v : ℕ → ℝ} {c0 A : ℝ}
    (hc : ∀ n, 0 ≤ c n) (hv : ∀ n, 0 ≤ v n) (hc0 : 0 ≤ c0) (hA : 0 ≤ A)
    (hclim : Tendsto c atTop (𝓝 c0))
    (hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop) :
    ∀ epsilon > 0, ∀ᶠ n in atTop, -(c n * v n) < -(c0 * A) + epsilon := by
  have hce := ENNReal.tendsto_ofReal hclim
  have hprod : ENNReal.ofReal (c0 * A) ≤
      liminf (fun n => ENNReal.ofReal (c n * v n)) atTop := by
    calc
      _ = ENNReal.ofReal c0 * ENNReal.ofReal A := ENNReal.ofReal_mul hc0
      _ ≤ ENNReal.ofReal c0 * liminf (fun n => ENNReal.ofReal (v n)) atTop :=
        mul_le_mul_right hfatou _
      _ = liminf (fun n => ENNReal.ofReal (c n)) atTop *
          liminf (fun n => ENNReal.ofReal (v n)) atTop := by rw [hce.liminf_eq]
      _ ≤ liminf (fun n => ENNReal.ofReal (c n) * ENNReal.ofReal (v n)) atTop := by
        have hmul := ENNReal.le_liminf_mul (u := fun n => ENNReal.ofReal (c n))
          (v := fun n => ENNReal.ofReal (v n)) (f := atTop)
        have hfun : ((fun n : ℕ => ENNReal.ofReal (c n)) *
            (fun n : ℕ => ENNReal.ofReal (v n))) =
            (fun n : ℕ => ENNReal.ofReal (c n) * ENNReal.ofReal (v n)) := by
          funext n
          rfl
        rw [hfun] at hmul
        exact hmul
      _ = _ := by
        apply liminf_congr
        exact Eventually.of_forall fun n => (ENNReal.ofReal_mul (hc n)).symm
  intro epsilon hepsilon
  by_cases hpositive : 0 < c0 * A
  · have hlt : ENNReal.ofReal (c0 * A - epsilon) <
        liminf (fun n => ENNReal.ofReal (c n * v n)) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hpositive).mpr (sub_lt_self _ hepsilon)).trans_le hprod
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    have hreal : c0 * A - epsilon < c n * v n :=
      (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
    linarith
  · have hzero : c0 * A = 0 := le_antisymm (le_of_not_gt hpositive) (mul_nonneg hc0 hA)
    exact Eventually.of_forall fun n => by
      have hnonneg : 0 ≤ c n * v n := mul_nonneg (hc n) (hv n)
      rw [hzero]
      linarith

/-- The finite actual zero-alpha ball near integral identifies the extended
Fatou target; its finiteness was paid by the ball boundary-layer proof. -/
theorem ballTrial_zero_near_ofReal_eq {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (nearTranslationIntegral 0 (ballTrial N)) =
      extendedNearTranslationIntegral 0 (ballTrial N) :=
  ofReal_integral_eq_lintegral_ofReal (ballTrial_zero_near_integrable hN)
    (Eventually.of_forall fun z => criticalNearIntegrand_nonneg 0 (ballTrial N) z)

/-- The actual original energy quotient satisfies the source upper-limit
property for EVERY critical sequence under its alleged density-ball limit.
Near divergence is allowed and strengthens the negative contribution. -/
theorem original_ground_critical_first_order_upper_of_ball_limit {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hu : ∀ n, IsGroundState (zeroParameters N p (2 * p) (alpha n)) (u n))
    (hlimit : Tendsto (fun n => massL2
      (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - ballTrial N))
      atTop (𝓝 (0 : ℝ))) :
    ∀ epsilon > 0, ∀ᶠ n in atTop,
      (interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n <
          criticalForm (ballTrial N) + epsilon := by
  let rho : ℕ → Profile N := fun n =>
    absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n))
  let v : ℕ → ℝ := fun n => nearTranslationIntegral (alpha n) (rho n)
  let c : ℕ → ℝ := fun n => rieszConstant N (alpha n) / (2 * alpha n)
  let c0 : ℝ := 1 / (2 * sphereCoefficient N)
  let A : ℝ := nearTranslationIntegral 0 (ballTrial N)
  let H : ℕ → ℝ := fun n => (kernelMassFactor N (alpha n) - 1) / alpha n +
    (rieszConstant N (alpha n) / alpha n) * farCorrelationIntegral (alpha n) (rho n)
  let H0 : ℝ := firstCoefficient N + (1 / sphereCoefficient N) * farCorrelationIntegral 0 (ballTrial N)
  have hapos : ∀ n, 0 < alpha n := fun n => (hu n).isAdmissible.alpha_pos
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hapos⟩
  have hmass := (kernelMassFactor_first_order hN).comp hright
  have hratio := (rieszConstant_div_alpha_tendsto hN).comp hright
  have hfar := original_ground_critical_far_tendsto_of_ball_limit hN hp ha hu hlimit
  have hH : Tendsto H atTop (𝓝 H0) := by
    simpa only [H, H0, Function.comp_def] using hmass.add (hratio.mul hfar)
  have hc : ∀ n, 0 ≤ c n := by
    intro n
    exact (div_pos (rieszConstant_pos (hapos n) (hu n).isAdmissible.alpha_lt_N)
      (mul_pos two_pos (hapos n))).le
  have hc0 : 0 ≤ c0 := (div_pos zero_lt_one (mul_pos two_pos (sphereCoefficient_pos hN))).le
  have hclim : Tendsto c atTop (𝓝 c0) := by
    have hhalf := hratio.div_const 2
    simpa only [c, c0, Function.comp_def, div_div, mul_comm] using hhalf
  have hv : ∀ n, 0 ≤ v n := fun n => nearTranslationIntegral_nonneg (alpha n) (rho n)
  have hA : 0 ≤ A := nearTranslationIntegral_nonneg 0 (ballTrial N)
  have hfatou : ENNReal.ofReal A ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop := by
    change ENNReal.ofReal (nearTranslationIntegral 0 (ballTrial N)) ≤ _
    rw [ballTrial_zero_near_ofReal_eq hN]
    exact original_ground_critical_near_fatou_of_ball_limit hN ha hu hlimit
  have hnegative := negative_near_eventual_upper hc hv hc0 hA hclim hfatou
  have hidentity (n : ℕ) :
      (interaction (zeroParameters N p (2 * p) (alpha n))
        (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n =
          H n - c n * v n := by
    have hraw := (ground_critical_first_order_identity (hu n) rfl).2.2
    have hscalar :
        (interaction (zeroParameters N p (2 * p) (alpha n))
          (normalizedProfile (zeroParameters N p (2 * p) (alpha n)) (u n)) - 1) / alpha n =
        (kernelMassFactor N (alpha n) - 1) / alpha n -
          c n * v n + (rieszConstant N (alpha n) / alpha n) * farCorrelationIntegral (alpha n) (rho n) := by
      exact Eq.mp (by rfl) hraw
    rw [hscalar]
    dsimp only [H]
    ring
  have hJ : criticalForm (ballTrial N) = H0 - c0 * A := by
    dsimp only [criticalForm, H0, c0, A]
    rw [ballTrial_massL2 hN]
    ring
  intro epsilon hepsilon
  have heps2 : 0 < epsilon / 2 := half_pos hepsilon
  have hHupper : ∀ᶠ n in atTop, H n < H0 + epsilon / 2 :=
    hH.eventually (gt_mem_nhds (lt_add_of_pos_right H0 heps2))
  filter_upwards [hHupper, hnegative (epsilon / 2) heps2] with n hHn hneg
  rw [hidentity n, hJ]
  linarith

end TfcTf000.AlphaZero
