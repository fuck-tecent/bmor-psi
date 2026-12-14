import Conjectures.Tfc.Tf039.AlphaZeroFixedTrialFirstOrder
import Conjectures.Tfc.Tf039.CriticalProfileFar
import Conjectures.Tfc.Tf039.CriticalProfileGroundNormalization
import Mathlib.Topology.Order.LeftRightNhds

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual moving-order near bound for every original ground

F042 / TF029, original Section 3 (3.1)-(3.2). A fixed legal ball trial and
the original full-real own-P comparison give the lower first-order value.
The exact original Gamma identity, scalar coefficient limits and the full
nonradial two-moment far bound then give a single near bound BEFORE choosing
any original ground. This concerns the ACTUAL positive-alpha near integral;
no uniform alpha=0 near-form bound, branch, existence or compactness premise.
The sequence corollary covers every alpha sequence, whether monotone or not.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

theorem ball_density_class {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    DensityClass N m (AlphaZero.ballTrial N) :=
  ⟨AlphaZero.ballTrial_nonnegativeAE N, AlphaZero.ballTrial_memLp N (ENNReal.ofReal m),
    AlphaZero.ballTrial_memLp N 2, AlphaZero.ballTrial_localLq hN hm, AlphaZero.ballTrial_massL2 hN⟩

/-- Uniform in ALL actual original grounds, not a selected family. -/
theorem every_original_ground_near_eventual_bound {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), ∀ u : Profile N,
      IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u →
        AlphaZero.nearTranslationIntegral alpha (centeredNormalizedDensity N p alpha u) ≤ C := by
  let S := AlphaZero.sphereCoefficient N
  let a := AlphaZero.alphaZeroWindow N p
  let c0 := 1 / (2 * S)
  let lower := c0 / 2
  let upper := 1 / S + 1
  let B := |AlphaZero.criticalTailCost N p a 1| + 1
  let L := AlphaZero.criticalForm (AlphaZero.ballTrial N) - 1
  let A := AlphaZero.firstCoefficient N + 1
  have hS : 0 < S := AlphaZero.sphereCoefficient_pos hN
  have ha : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have hc0 : 0 < c0 := one_div_pos.mpr (mul_pos two_pos hS)
  have hlower : 0 < lower := half_pos hc0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcoef := AlphaZero.rieszConstant_div_alpha_tendsto hN
  have hnearcoef : Tendsto (fun alpha : ℝ => rieszConstant N alpha / (2 * alpha))
      (𝓝[>] (0 : ℝ)) (𝓝 c0) := by
    convert hcoef.div_const 2 using 1
    · funext alpha
      ring
    · dsimp only [c0, S]
      ring
  have hnearSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      lower < rieszConstant N alpha / (2 * alpha) :=
    hnearcoef.eventually (lt_mem_nhds (half_lt_self hc0))
  have hfarSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), rieszConstant N alpha / alpha < upper :=
    hcoef.eventually (gt_mem_nhds (lt_add_one (1 / S)))
  have hmassSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha < A :=
    (AlphaZero.kernelMassFactor_first_order hN).eventually
      (gt_mem_nhds (lt_add_one (AlphaZero.firstCoefficient N)))
  have hballSmall : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      L < (AlphaZero.pairEnergy (rieszKernel N alpha) (AlphaZero.ballTrial N)
        (AlphaZero.ballTrial N) - 1) / alpha :=
    (AlphaZero.ballTrial_pairEnergy_first_order_tendsto hN).eventually
      (lt_mem_nhds (sub_lt_self (AlphaZero.criticalForm (AlphaZero.ballTrial N)) zero_lt_one))
  have hwindow : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), alpha < a :=
    (gt_mem_nhds ha).filter_mono nhdsWithin_le_nhds
  refine ⟨(A + upper * B - L) / lower, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hwindow, hnearSmall, hfarSmall,
    hmassSmall, hballSmall] with alpha halpha hwindow hnearSmall hfarSmall hmassSmall hballSmall
  intro u hu
  let params := AlphaZero.zeroParameters N p (2 * p) alpha
  let rho : Profile N := centeredNormalizedDensity N p alpha u
  have hclass : DensityClass N (2 / p) rho := every_original_centered_density_class hu
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hcompare := ground_pairEnergy_ge_every_density hv
    (ball_density_class hN (div_pos two_pos (zero_lt_one.trans hp)))
  have hcompareTyped : AlphaZero.pairEnergy (rieszKernel N alpha) (AlphaZero.ballTrial N)
      (AlphaZero.ballTrial N) ≤ interaction params
        (AlphaZero.normalizedProfile params (OriginalRearrangement.schwarzRearrangement (N := N) u)) :=
    Eq.mp (by rfl) hcompare
  have hDlower : L < (interaction params
      (AlphaZero.normalizedProfile params (OriginalRearrangement.schwarzRearrangement (N := N) u)) - 1) / alpha :=
    hballSmall.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hcompareTyped 1) halpha.le)
  have hidentityRaw := (AlphaZero.ground_critical_first_order_identity hv rfl).2.2
  have hidentity : (interaction params
      (AlphaZero.normalizedProfile params (OriginalRearrangement.schwarzRearrangement (N := N) u)) - 1) / alpha =
      (AlphaZero.kernelMassFactor N alpha - 1) / alpha -
        (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho +
        (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho :=
    Eq.mp (by rfl) hidentityRaw
  have hfarAbs := (full_class_far_tail_bound hN hp hclass ha
    (AlphaZero.alphaZeroWindow_lt_N hN hp) (AlphaZero.alphaZeroWindow_lt_critical hN hp)
    hwindow.le (le_rfl : (1 : ℝ) ≤ 1)).2
  rw [criticalTailKernel_one] at hfarAbs
  have hfar : AlphaZero.farCorrelationIntegral alpha rho ≤ B :=
    (le_abs_self _).trans (hfarAbs.trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  have hcoefPos : 0 < rieszConstant N alpha / alpha :=
    div_pos (rieszConstant_pos halpha hu.isAdmissible.alpha_lt_N) halpha
  have hfarProduct : (rieszConstant N alpha / alpha) * AlphaZero.farCorrelationIntegral alpha rho ≤
      upper * B :=
    (mul_le_mul_of_nonneg_left hfar hcoefPos.le).trans
      (mul_le_mul_of_nonneg_right hfarSmall.le hB)
  have hnear0 := AlphaZero.nearTranslationIntegral_nonneg alpha rho
  have hnearProduct : lower * AlphaZero.nearTranslationIntegral alpha rho ≤
      (rieszConstant N alpha / (2 * alpha)) * AlphaZero.nearTranslationIntegral alpha rho :=
    mul_le_mul_of_nonneg_right hnearSmall.le hnear0
  apply (le_div_iff₀ hlower).2
  linarith

/-- This sequence bound is derived for arbitrary state choices and alpha
sequences, without inserting the target near bound among the hypotheses. -/
theorem every_original_ground_sequence_near_bound {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 < p) {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ))) (hpos : ∀ n, 0 < alpha n)
    (hu : ∀ n, IsGroundState (AlphaZero.zeroParameters N p (2 * p) (alpha n)) (u n)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      AlphaZero.nearTranslationIntegral (alpha n)
        (centeredNormalizedDensity N p (alpha n) (u n)) ≤ C := by
  obtain ⟨C, hC⟩ := every_original_ground_near_eventual_bound hN hp
  have hright : Tendsto alpha atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hpos⟩
  refine ⟨C, ?_⟩
  filter_upwards [hright.eventually hC] with n hn
  exact hn (u n) (hu n)

end TfcTf000.CriticalProfile
