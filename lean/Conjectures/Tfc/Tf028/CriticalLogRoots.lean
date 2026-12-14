import Conjectures.Tfc.Tf028.AlphaZeroCorrelationIntegral
import Conjectures.Tfc.Tf028.CriticalLogDefinitions
import Conjectures.Tfc.Tf028.CriticalProfilePowerConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual L1/Lbeta roots and the original p=2 quotient input

F045 / TF028, original Section 1. Every full-class density with beta=q/2
produces a genuine nonnegative original L2/Lq root with both unit moments.
The generic paid real-power membership and AE density reconstruction are
reused; TF029's Lm/L2 class, compactness and existence are not substituted.

The actual finite-alpha Riesz integral and every supplied original-ground
comparison follow from the unchanged full-real original-domain theorems.
A supplied-ground supporting lemma is not the final existence consumer.
The eventual admissible interval and the original two quotient exponents
are paid here; a density optimizer, Euler equation, full own-P minimum and
unconditional original existence remain distinct obligations.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- This is the literal source A exponent after cancelling the positive Gamma factor. -/
def densityMassExponent (N : ℕ) (beta epsilon : ℝ) : ℝ :=
  2 - (beta / (beta - 1)) * epsilon / (N : ℝ)

def densityLocalExponent (N : ℕ) (beta epsilon : ℝ) : ℝ :=
  epsilon / ((N : ℝ) * (beta - 1))

theorem densityRoot_nonnegative {N : ℕ} (rho : Profile N) (x : Space N) :
    0 ≤ densityRoot rho x := Real.rpow_nonneg (abs_nonneg _) _

/-- Paid generic reconstruction is reused at physical p=2. -/
theorem densityRoot_density_ae {N : ℕ} {rho : Profile N} (hrho : NonnegativeAE rho) :
    absPow (N := N) 2 (densityRoot rho) =ᵐ[lebesgue N] rho := by
  change absPow (N := N) 2 (CriticalProfile.densityRoot 2 rho) =ᵐ[lebesgue N] rho
  exact CriticalProfile.densityRoot_density_ae (by norm_num : (0 : ℝ) < 2) hrho

theorem DensityClass.root_memLp_two {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : MemLp (densityRoot rho) 2 (lebesgue N) := by
  have h1 : MemLp rho (ENNReal.ofReal (1 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_one] using hrho.memLp_one
  have h := CriticalProfile.memLp_absPow (by norm_num : (0 : ℝ) < 1 / 2) h1
  have he : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  simpa only [he, ENNReal.ofReal_ofNat, densityRoot] using h

theorem DensityClass.root_memLp_q {N : ℕ} {q : ℝ} {rho : Profile N}
    (hrho : DensityClass N (q / 2) rho) :
    MemLp (densityRoot rho) (ENNReal.ofReal q) (lebesgue N) := by
  have h := CriticalProfile.memLp_absPow (by norm_num : (0 : ℝ) < 1 / 2) hrho.memLp_beta
  have he : (q / 2) / (1 / 2) = q := by ring
  simpa only [he, densityRoot] using h

/-- The true source mass is one, including every beta below two. -/
theorem DensityClass.root_massL2 {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : massL2 (densityRoot rho) = 1 := by
  calc
    _ = ∫ x, rho x ∂lebesgue N := by
      apply integral_congr_ae
      filter_upwards [densityRoot_density_ae hrho.nonnegative] with x hx
      simpa only [absPow, Real.rpow_two] using hx
    _ = 1 := hrho.mass

/-- The true q moment is the original beta=q/2 density moment. -/
theorem DensityClass.root_localLq {N : ℕ} {q : ℝ} {rho : Profile N}
    (hrho : DensityClass N (q / 2) rho) : localLq q (densityRoot rho) = 1 := by
  calc
    _ = localLq (q / 2) rho := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [densityRoot, absPow,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (rho x)) (1 / 2)),
        ← Real.rpow_mul (abs_nonneg (rho x))]
      congr 1
      ring
    _ = 1 := hrho.beta_moment

theorem DensityClass.root_nonzero {N : ℕ} {beta : ℝ} {rho : Profile N}
    (hrho : DensityClass N beta rho) : NonzeroAE (densityRoot rho) := by
  intro hz
  have hA := massL2_congr_ae hz
  rw [hrho.root_massL2] at hA
  simp only [massL2, Pi.zero_apply, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    integral_zero] at hA
  norm_num at hA

/-- Actual root legality for the full original domain, without prescribing alpha. -/
theorem DensityClass.root_admissible {N : ℕ} {q : ℝ} {rho : Profile N}
    (hrho : DensityClass N (q / 2) rho) (alpha : ℝ) :
    AdmissibleFunction (AlphaZero.zeroParameters N 2 q alpha) (densityRoot rho) := by
  change MemLp (densityRoot rho) 2 (lebesgue N) ∧
    MemLp (densityRoot rho) (ENNReal.ofReal q) (lebesgue N)
  exact ⟨hrho.root_memLp_two, hrho.root_memLp_q⟩

/-- Genuine finite-alpha interaction, from the actual original-domain bridge. -/
theorem DensityClass.riesz_pair_integrable {N : ℕ} {q alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N 2 q alpha).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (q / 2) rho) :
    Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha) rho rho)
      ((lebesgue N).prod (lebesgue N)) := by
  have hroot := hrho.root_admissible alpha
  have hraw : Integrable (AlphaZero.pairIntegrand (rieszKernel N alpha)
      (absPow (N := N) 2 (densityRoot rho)) (absPow (N := N) 2 (densityRoot rho)))
      ((lebesgue N).prod (lebesgue N)) := by
    exact (hroot.coulomb_integrable hparams).congr (Eventually.of_forall fun z => by
      change absPow (N := N) 2 (densityRoot rho) z.1 *
        (rieszKernel N alpha (z.1 - z.2) * absPow (N := N) 2 (densityRoot rho) z.2) =
        absPow (N := N) 2 (densityRoot rho) z.1 * rieszKernel N alpha (z.1 - z.2) *
          absPow (N := N) 2 (densityRoot rho) z.2
      ring)
  exact hraw.congr (CriticalProfile.pairIntegrand_congr_ae
    (densityRoot_density_ae hrho.nonnegative) (rieszKernel N alpha))

theorem DensityClass.root_interaction_eq_pair {N : ℕ} {q alpha : ℝ}
    (hparams : (AlphaZero.zeroParameters N 2 q alpha).IsAdmissible)
    {rho : Profile N} (hrho : DensityClass N (q / 2) rho) :
    interaction (AlphaZero.zeroParameters N 2 q alpha) (densityRoot rho) =
      AlphaZero.pairEnergy (rieszKernel N alpha) rho rho := by
  calc
    _ = AlphaZero.pairEnergy (rieszKernel N alpha)
        (absPow (N := N) 2 (densityRoot rho)) (absPow (N := N) 2 (densityRoot rho)) :=
      AlphaZero.interaction_eq_pairEnergy hparams (hrho.root_admissible alpha)
    _ = _ := integral_congr_ae (CriticalProfile.pairIntegrand_congr_ae
      (densityRoot_density_ae hrho.nonnegative) (rieszKernel N alpha))

/-- Every existing original ground compares to EVERY full nonradial limiting density.
This supporting theorem supplies no original ground-existence premise to final targets. -/
theorem ground_pairEnergy_ge_every_density {N : ℕ} {q alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 q alpha) u)
    {rho : Profile N} (hrho : DensityClass N (q / 2) rho) :
    AlphaZero.pairEnergy (rieszKernel N alpha) rho rho ≤
      interaction (AlphaZero.zeroParameters N 2 q alpha)
        (AlphaZero.normalizedProfile (AlphaZero.zeroParameters N 2 q alpha) u) := by
  rw [← hrho.root_interaction_eq_pair hu.isAdmissible]
  exact AlphaZero.ground_normalized_interaction_ge hu (hrho.root_admissible alpha)
    hrho.root_massL2 hrho.root_localLq

/-- The exact eventual p=2 parameter domain is paid, not assumed as a hidden endpoint restriction. -/
theorem p2_parameters_admissible {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) (he : 0 < epsilon) (heN : epsilon < (N : ℝ))
    (hedual : epsilon * (beta / (beta - 1)) < (N : ℝ)) :
    (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hbm : 0 < beta - 1 := sub_pos.mpr hb
  have heprod : epsilon * beta < (N : ℝ) * (beta - 1) := by
    apply (div_lt_iff₀ hbm).1
    simpa only [mul_div_assoc] using hedual
  change 1 ≤ N ∧ 0 < (N : ℝ) - epsilon ∧ (N : ℝ) - epsilon < (N : ℝ) ∧
    ((N : ℝ) + ((N : ℝ) - epsilon)) / (N : ℝ) < 2 ∧
    2 * (N : ℝ) * 2 / ((N : ℝ) + ((N : ℝ) - epsilon)) < 2 * beta
  refine ⟨hN, by linarith, by linarith, ?_, ?_⟩
  · apply (div_lt_iff₀ hn).2
    linarith
  · apply (div_lt_iff₀ (show 0 < (N : ℝ) + ((N : ℝ) - epsilon) by linarith)).2
    nlinarith [mul_pos hn hbm]

/-- For every fixed finite q>2 there is a genuine admissible interval below N. -/
theorem eventual_p2_parameters_admissible {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq : 2 < q) :
    ∃ delta : ℝ, 0 < delta ∧ delta < (N : ℝ) ∧
      ∀ alpha : ℝ, (N : ℝ) - delta < alpha → alpha < (N : ℝ) →
        (AlphaZero.zeroParameters N 2 q alpha).IsAdmissible := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  let beta : ℝ := q / 2
  have hb : 1 < beta := by dsimp only [beta]; linarith
  have ht : 0 < beta / (beta - 1) := div_pos (zero_lt_one.trans hb) (sub_pos.mpr hb)
  let delta : ℝ := min ((N : ℝ) / 2) ((N : ℝ) / (beta / (beta - 1)))
  have hd : 0 < delta := lt_min (div_pos hn (by norm_num)) (div_pos hn ht)
  have hdN : delta < (N : ℝ) :=
    (min_le_left _ _).trans_lt (by linarith : (N : ℝ) / 2 < (N : ℝ))
  refine ⟨delta, hd, hdN, ?_⟩
  intro alpha ha haN
  let epsilon : ℝ := (N : ℝ) - alpha
  have he : 0 < epsilon := sub_pos.mpr haN
  have hed : epsilon < delta := by dsimp only [epsilon]; linarith
  have heN : epsilon < (N : ℝ) := hed.trans hdN
  have hedual : epsilon * (beta / (beta - 1)) < (N : ℝ) := by
    apply (lt_div_iff₀ ht).1
    exact hed.trans_le (min_le_right _ _)
  have h := p2_parameters_admissible hN hb he heN hedual
  have hq2 : 2 * beta = q := by dsimp only [beta]; ring
  have halpha : (N : ℝ) - epsilon = alpha := by dsimp only [epsilon]; ring
  simpa only [hq2, halpha] using h

/-- Literal original exponent identity, retaining N, alpha=N-epsilon, p=2 and q=2beta. -/
theorem original_massExponent_eq {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) :
    AlphaZero.massExponent (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) =
      densityMassExponent N beta epsilon := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hden : 2 * beta - 2 ≠ 0 := by linarith
  unfold AlphaZero.massExponent AlphaZero.zeroParameters densityMassExponent
  field_simp [hn.ne', (sub_pos.mpr hb).ne', hden] <;> ring

theorem original_localExponent_eq {N : ℕ} (hN : 1 ≤ N) {beta epsilon : ℝ}
    (hb : 1 < beta) :
    AlphaZero.localExponent (AlphaZero.zeroParameters N 2 (2 * beta) ((N : ℝ) - epsilon)) =
      densityLocalExponent N beta epsilon := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hden : 2 * beta - 2 ≠ 0 := by linarith
  unfold AlphaZero.localExponent AlphaZero.zeroParameters densityLocalExponent
  field_simp [hn.ne', (sub_pos.mpr hb).ne', hden] <;> ring

end TfcTf000.CriticalLog
