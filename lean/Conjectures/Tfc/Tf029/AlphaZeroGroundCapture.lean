import Conjectures.Tfc.Tf029.AlphaZeroBallLimit
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every-original-ground interaction and interior-moment capture

F040, shape-proof Section 2 with the admitted direct near/far adaptation.
An arbitrary filter and an arbitrary original-ground family are used; no
subsequence, branch selection, compactness or supplied interaction limit
is a premise. The legal ball comparison and actual uniform envelope force
the normalized interaction to one. The same inequality, with its positive
actual Gamma mass factor, forces the 2p moment to one. The literal source
scalar-deficit integral consequently tends to zero.

This is still a moment/deficit milestone. Strict ball-shape convergence
and critical uniform separation remain separate source consumers.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero

theorem ground_normalized_interaction_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => interaction (zeroParameters N p q (alpha i))
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hball : Tendsto (fun i => interaction (zeroParameters N p q (alpha i)) (ballTrial N))
      l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (ballTrial_interaction_tendsto hN hp hq).comp hright
  have hupper : Tendsto (fun i => kernelMassFactor N (alpha i) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (alphaZero_upperEnvelope_tendsto hN p).comp hright
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hball hupper ?_ ?_
  · filter_upwards [hu] with i hui
    exact ground_normalized_ball_comparison hui
  · filter_upwards [hu, hsmall] with i hui hs
    have hD := ground_normalized_interaction_upper hui hq hs
    have hM := (ground_normalized_density_data hui hq).2.2
    have hai : 0 < alpha i := hui.isAdmissible.alpha_pos
    have haNi : alpha i < (N : ℝ) := hui.isAdmissible.alpha_lt_N
    have hcoeff : 0 ≤ kernelMassFactor N (alpha i) := by
      rw [kernelMassFactor_eq_rieszConstant hN hai]
      exact (div_pos (mul_pos (rieszConstant_pos hai haNi) (sphereCoefficient_pos hN)) hai).le
    change massL2 (absPow p (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ≤ 1 at hM
    change interaction (zeroParameters N p q (alpha i))
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hD
    have hproduct := mul_le_mul_of_nonneg_left hM hcoeff
    rw [mul_one] at hproduct
    exact hD.trans (add_le_add hproduct (le_refl _))

/-- The actual density L2 moment is captured for every original family,
including the critical parameter value, without a profile-limit premise. -/
theorem ground_normalized_density_mass_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (absPow p
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hD := ground_normalized_interaction_tendsto hN hp hq ha hpos hu
  have hF : Tendsto (fun i => kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    exact (kernelMassFactor_tendsto_zero hN).comp ha
  have hE : Tendsto (fun i => rieszConstant N (alpha i) *
      farCost N p (alphaZeroWindow N p)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul, Function.comp_def] using
      ((rieszConstant_tendsto_zero hN).mul_const (farCost N p (alphaZeroWindow N p))).comp hright
  have hlower : Tendsto (fun i => (interaction (zeroParameters N p q (alpha i))
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) -
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) /
        kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    simpa only [Pi.div_def, Pi.sub_apply, sub_zero, div_one] using (hD.sub hE).div hF one_ne_zero
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hFpos : ∀ᶠ i in l, 0 < kernelMassFactor N (alpha i) :=
    hF.eventually (eventually_gt_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hu, hsmall, hFpos] with i hui hs hFi
    rw [div_le_iff₀ hFi]
    have hbound := ground_normalized_interaction_upper hui hq hs
    change interaction (zeroParameters N p q (alpha i))
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
        rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hbound
    nlinarith
  · filter_upwards [hu] with i hui
    exact (ground_normalized_density_data hui hq).2.2

theorem ground_normalized_two_p_moment_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => localLq (2 * p)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  simpa only [density_massL2] using ground_normalized_density_mass_tendsto hN hp hq ha hpos hu

/-- The actual infinite-space source deficit tends to zero; integrability
and both unit moments are derived from the original ground family. -/
theorem ground_normalized_scalarDeficit_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p ≤ q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => ∫ x, scalarDeficit q (2 * p)
      |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N)
      l (𝓝 (0 : ℝ)) := by
  have hM := ground_normalized_two_p_moment_tendsto hN hp hq ha hpos hu
  have hdiff : Tendsto (fun i => 1 - localLq (2 * p)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hM
  apply hdiff.congr'
  filter_upwards [hu] with i hui
  have hparams := hui.isAdmissible
  have had := hui.isPohozaevCompetitor.1
  have hnz := hui.isPohozaevCompetitor.2.1
  exact (scalarDeficit_integral hparams (normalizedProfile_admissible hparams had hnz)
    (by linarith : (2 : ℝ) ≤ 2 * p) hq
    (normalizedProfile_massL2 hparams had hnz) (normalizedProfile_localLq hparams had hnz)).symm

end TfcTf000.AlphaZero
