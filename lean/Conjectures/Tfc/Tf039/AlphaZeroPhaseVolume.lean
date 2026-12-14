import Conjectures.Tfc.Tf039.AlphaZeroPhaseCapture
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine L2 control of the threshold volume

F040, strict shape-proof Section 2. The literal threshold is bounded by
twice the profile, so its L2 membership and finite squared mass are proved
without a support/volume premise. Cauchy--Schwarz applied to the difference
of squares gives an actual modulus for its mass difference from one. The
original every-ground L2 error then forces that mass to one. Radial ball
identification is handled separately and can consume this result.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.AlphaZero

theorem phaseStep_norm_le_twice (v : ℝ) : ‖phaseStep v‖ ≤ 2 * ‖v‖ := by
  by_cases hv : (1 / 2 : ℝ) < v
  · have hv0 : 0 < v := by linarith
    simp only [phaseStep, if_pos hv, norm_one, Real.norm_eq_abs, abs_of_pos hv0]
    linarith
  · simp only [phaseStep, if_neg hv, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg v)

theorem phaseProfile_memLp {N : ℕ} {w : Profile N} {r : ℝ≥0∞}
    (hw : MemLp w r (lebesgue N)) : MemLp (phaseProfile w) r (lebesgue N) := by
  apply (hw.norm.const_mul (2 : ℝ)).mono'
    (phaseProfile_aestronglyMeasurable hw.aestronglyMeasurable)
  exact Eventually.of_forall fun x => phaseStep_norm_le_twice (w x)

private theorem mass_integrable_of_memLp_two {N : ℕ} {w : Profile N}
    (hw : MemLp w 2 (lebesgue N)) : Integrable (fun x => |w x| ^ 2) (lebesgue N) := by
  simpa only [Real.norm_eq_abs] using hw.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)

theorem massL2_phase_le_four {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N)) :
    massL2 (phaseProfile w) ≤ 4 * massL2 w := by
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two (phaseProfile_memLp hw)
  have hle := integral_mono_ae hIp (hIw.const_mul 4) (Eventually.of_forall fun x => by
    have hbound := phaseStep_norm_le_twice (w x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
    change |phaseStep (w x)| ^ 2 ≤ 4 * |w x| ^ 2
    nlinarith [mul_self_le_mul_self (abs_nonneg (phaseStep (w x))) hbound])
  rw [integral_const_mul] at hle
  exact hle

theorem massL2_add_phase_le {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N)) :
    massL2 (w + phaseProfile w) ≤ 2 * massL2 w + 2 * massL2 (phaseProfile w) := by
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two (phaseProfile_memLp hw)
  have hIsum := mass_integrable_of_memLp_two (hw.add (phaseProfile_memLp hw))
  have hmajor : Integrable (fun x => 2 * |w x| ^ 2 + 2 * |phaseProfile w x| ^ 2) (lebesgue N) :=
    ((hIw.const_mul 2).add (hIp.const_mul 2)).congr (Eventually.of_forall fun x => rfl)
  have hle := integral_mono_ae hIsum hmajor (Eventually.of_forall fun x => by
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (w x - phaseProfile w x)])
  rw [integral_add (hIw.const_mul 2) (hIp.const_mul 2), integral_const_mul, integral_const_mul] at hle
  exact hle

/-- The modulus is paid from actual L2 quantities. Its universal constant
uses the derived phase bound, never a supplied finite-volume estimate. -/
theorem phase_mass_difference_bound {N : ℕ} {w : Profile N}
    (hw : MemLp w 2 (lebesgue N)) (hA : massL2 w = 1) :
    |massL2 (phaseProfile w) - 1| ≤
      massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) * (10 : ℝ) ^ ((1 : ℝ) / 2) := by
  have hP := phaseProfile_memLp hw
  have hIw := mass_integrable_of_memLp_two hw
  have hIp := mass_integrable_of_memLp_two hP
  have hMs := massL2_add_phase_le hw
  have hMp := massL2_phase_le_four hw
  have hM10 : massL2 (w + phaseProfile w) ≤ 10 := by rw [hA] at hMs hMp; linarith
  have hdifference : massL2 w - massL2 (phaseProfile w) =
      ∫ x, (w - phaseProfile w) x * (w + phaseProfile w) x ∂lebesgue N := by
    unfold massL2
    rw [← integral_sub hIw hIp]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change |w x| ^ 2 - |phaseProfile w x| ^ 2 =
        (w x - phaseProfile w x) * (w x + phaseProfile w x)
      rw [sq_abs, sq_abs]
      ring
  have hholder : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hH : (∫ x, |(w - phaseProfile w) x| * |(w + phaseProfile w) x| ∂lebesgue N) ≤
      massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) *
        massL2 (w + phaseProfile w) ^ ((1 : ℝ) / 2) := by
    have hHraw := integral_mul_norm_le_Lp_mul_Lq (E := ℝ)
      (f := w - phaseProfile w) (g := w + phaseProfile w) hholder
      (by simpa using hw.sub hP) (by simpa using hw.add hP)
    simpa only [Real.norm_eq_abs, Real.rpow_two, massL2] using hHraw
  calc
    |massL2 (phaseProfile w) - 1| = |massL2 w - massL2 (phaseProfile w)| := by
      rw [hA]
      exact abs_sub_comm _ _
    _ = |∫ x, (w - phaseProfile w) x * (w + phaseProfile w) x ∂lebesgue N| := by rw [hdifference]
    _ ≤ ∫ x, |(w - phaseProfile w) x| * |(w + phaseProfile w) x| ∂lebesgue N := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => (w - phaseProfile w) x * (w + phaseProfile w) x)
    _ ≤ massL2 (w - phaseProfile w) ^ ((1 : ℝ) / 2) *
        massL2 (w + phaseProfile w) ^ ((1 : ℝ) / 2) := hH
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (massL2_nonneg _) hM10 (by norm_num))
      (Real.rpow_nonneg (massL2_nonneg _) _)

/-- Every original family has threshold squared mass tending to one.
With the separately derived radial ball this is its actual volume limit. -/
theorem ground_normalized_phase_mass_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hE := ground_normalized_phase_massL2_tendsto hN hp hq ha hpos hu
  have hroot : Tendsto (fun i => massL2
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ^ ((1 : ℝ) / 2) *
        (10 : ℝ) ^ ((1 : ℝ) / 2)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (hE.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).mul_const ((10 : ℝ) ^ ((1 : ℝ) / 2))
  have hbound : ∀ᶠ i in l, |massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) - 1| ≤
      massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) ^ ((1 : ℝ) / 2) *
        (10 : ℝ) ^ ((1 : ℝ) / 2) := by
    filter_upwards [hu] with i hui
    have hparams := hui.isAdmissible
    have had := hui.isPohozaevCompetitor.1
    have hnz := hui.isPohozaevCompetitor.2.1
    exact phase_mass_difference_bound (normalizedProfile_admissible hparams had hnz).1
      (normalizedProfile_massL2 hparams had hnz)
  have habs : Tendsto (fun i => |massL2 (phaseProfile
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) - 1|) l (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hroot
      (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using habs

end TfcTf000.AlphaZero
