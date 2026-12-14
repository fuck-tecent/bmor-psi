import Conjectures.Tfc.Tf027.AlphaZeroStrictShape
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Literal L2 and Lq seminorm convergence for the original strict endpoint

F040, strict shape-proof Section 2. This is only the exact library transport
from the already-derived actual integral errors to eLpNorm. Eventual
membership is paid by the original normalized domain and the literal ball
trial. The final original-family theorem derives radial centering from
original symmetry and supplies both seminorm limits. It adds no convergence
premise to the original consumer and asserts nothing on q=2p.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero
open RadialBoundary

private theorem eLpNorm_tendsto_zero_of_localLq {ι : Type*} {l : Filter ι}
    {N : ℕ} {r : ℝ} (hr : 0 < r) {w : ι → Profile N}
    (hw : ∀ᶠ i in l, MemLp (w i) (ENNReal.ofReal r) (lebesgue N))
    (hI : Tendsto (fun i => localLq r (w i)) l (𝓝 (0 : ℝ))) :
    Tendsto (fun i => eLpNorm (w i) (ENNReal.ofReal r) (lebesgue N)) l (𝓝 (0 : ℝ≥0∞)) := by
  have hroot := hI.rpow_const_nhds_zero (inv_pos.mpr hr)
  have hnorm : Tendsto (fun i => ENNReal.ofReal ((localLq r (w i)) ^ r⁻¹))
      l (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hroot
  apply hnorm.congr'
  filter_upwards [hw] with i hi
  have hidentity := MemLp.eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top hi
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs, localLq, absPow] using hidentity.symm

/-- Literal strong L2/Lq convergence for any centered original family. -/
theorem ground_normalized_ball_eLpNorm_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) :
    Tendsto (fun i => eLpNorm
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N) 2 (lebesgue N))
      l (𝓝 (0 : ℝ≥0∞)) ∧
    Tendsto (fun i => eLpNorm
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)
      (ENNReal.ofReal q) (lebesgue N)) l (𝓝 (0 : ℝ≥0∞)) := by
  have hW2 : ∀ᶠ i in l, MemLp
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)
      (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    filter_upwards [hu] with i hui
    have hraw := (normalizedProfile_admissible hui.isAdmissible
      hui.isPohozaevCompetitor.1 hui.isPohozaevCompetitor.2.1).1.sub (ballTrial_memLp N 2)
    have hrawN : MemLp
        ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)
        2 (lebesgue N) := by
      exact Eq.mp (by rfl) hraw
    simpa only [ENNReal.ofReal_ofNat] using hrawN
  have hWq : ∀ᶠ i in l, MemLp
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)
      (ENNReal.ofReal q) (lebesgue N) := by
    filter_upwards [hu] with i hui
    exact (normalizedProfile_admissible hui.isAdmissible
      hui.isPohozaevCompetitor.1 hui.isPohozaevCompetitor.2.1).2.sub (ballTrial_memLp N (ENNReal.ofReal q))
  have hE2 : Tendsto (fun i => localLq (2 : ℝ)
      ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (u i) x) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using
      ground_normalized_ball_massL2_tendsto hN hp hq ha hpos hu hw
  have hEq := ground_normalized_ball_localLq_tendsto hN hp hq ha hpos hu hw
  constructor
  · simpa only [ENNReal.ofReal_ofNat] using
      eLpNorm_tendsto_zero_of_localLq (by norm_num : (0 : ℝ) < 2) hW2 hE2
  · exact eLpNorm_tendsto_zero_of_localLq (by linarith : 0 < q) hWq hEq

/-- The final source norm consumer accepts only an arbitrary original
ground family and alpha->0. Its centered original representatives and both
strong limits are conclusions, never additional state/limit assumptions. -/
theorem every_original_ground_family_strict_strong_limit {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ)))
    (hu : ∀ i, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    ∃ v : ι → Profile N,
      (∀ i, IsGroundState (zeroParameters N p q (alpha i)) (v i) ∧
        TranslationEquivalent (u i) (v i) ∧ Nonempty (WeakRadialWitness (v i))) ∧
      Tendsto (fun i => eLpNorm
        ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (v i) x) - ballTrial N) 2 (lebesgue N))
        l (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun i => eLpNorm
        ((fun x : Space N => normalizedProfile (zeroParameters N p q (alpha i)) (v i) x) - ballTrial N)
        (ENNReal.ofReal q) (lebesgue N)) l (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨v, hv, hE2, hEq⟩ := every_original_ground_family_strict_ball_limit hN hp hq ha hu
  have hpos : ∀ᶠ i in l, 0 < alpha i := Eventually.of_forall fun i => (hu i).isAdmissible.alpha_pos
  have hnorm := ground_normalized_ball_eLpNorm_tendsto hN hp hq ha hpos
    (Eventually.of_forall fun i => (hv i).1) (Eventually.of_forall fun i => (hv i).2.2)
  exact ⟨v, hv, hnorm⟩

end TfcTf000.AlphaZero
