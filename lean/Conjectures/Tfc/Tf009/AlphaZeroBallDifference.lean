import Conjectures.Tfc.Tf009.AlphaZeroPhaseCapture
import Conjectures.Tfc.Tf009.AlphaZeroRadialPhase
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual concentric-ball errors and radial phase convergence

F040, strict shape-proof Section 2. For any positive real exponent the
literal Lq integral error of two concentric ball indicators equals their
absolute volume difference. This is proved from their nested indicators
and genuine finite-volume integrals, without a supplied symmetric-
difference formula. The normalized ground's derived radial threshold ball
therefore has actual L2 and Lq error from the volume-one ball tending to
zero. Plateaus, empty thresholds and N=1 remain included.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero
open RadialBoundary

private theorem ballIndicator_integral (N : ℕ) (R : ℝ) :
    (∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N) =
      (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  unfold TfcTf000.ballIndicator
  rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one]

theorem ballIndicator_localLq {N : ℕ} {q R : ℝ} (hq : 0 < q) :
    localLq q (TfcTf000.ballIndicator N R) = (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  calc
    _ = ∫ x, TfcTf000.ballIndicator N R x ∂lebesgue N := by
      unfold localLq
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ Metric.ball (0 : Space N) R
        · simp only [absPow, TfcTf000.ballIndicator, indicator_of_mem hx, abs_one, Real.one_rpow]
        · simp only [absPow, TfcTf000.ballIndicator, indicator_of_notMem hx, abs_zero, Real.zero_rpow hq.ne']
    _ = _ := ballIndicator_integral N R

theorem ballIndicator_massL2 (N : ℕ) (R : ℝ) :
    massL2 (TfcTf000.ballIndicator N R) = (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    (ballIndicator_localLq (N := N) (R := R) (by norm_num : (0 : ℝ) < 2))

private theorem nested_ball_error {N : ℕ} {q R r : ℝ} (hq : 0 < q) (hRr : R ≤ r) :
    localLq q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
      (lebesgue N).real (Metric.ball (0 : Space N) r) -
        (lebesgue N).real (Metric.ball (0 : Space N) R) := by
  have hIR : Integrable (TfcTf000.ballIndicator N R) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R)
  have hIr : Integrable (TfcTf000.ballIndicator N r) (lebesgue N) :=
    memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 r)
  have hpoint : absPow q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
      TfcTf000.ballIndicator N r - TfcTf000.ballIndicator N R := by
    funext x
    by_cases hxR : x ∈ Metric.ball (0 : Space N) R
    · have hxr := Metric.ball_subset_ball hRr hxR
      simp only [absPow, Pi.sub_apply, TfcTf000.ballIndicator, indicator_of_mem hxR,
        indicator_of_mem hxr, sub_self, abs_zero, Real.zero_rpow hq.ne']
    · by_cases hxr : x ∈ Metric.ball (0 : Space N) r
      · simp only [absPow, Pi.sub_apply, TfcTf000.ballIndicator, indicator_of_notMem hxR,
          indicator_of_mem hxr, zero_sub, abs_neg, abs_one, Real.one_rpow, sub_zero]
      · simp only [absPow, Pi.sub_apply, TfcTf000.ballIndicator, indicator_of_notMem hxR,
          indicator_of_notMem hxr, sub_self, abs_zero, Real.zero_rpow hq.ne']
  unfold localLq
  rw [hpoint]
  change (∫ x, TfcTf000.ballIndicator N r x - TfcTf000.ballIndicator N R x ∂lebesgue N) = _
  rw [integral_sub hIr hIR, ballIndicator_integral, ballIndicator_integral]

theorem ballIndicator_difference_localLq {N : ℕ} {q R r : ℝ} (hq : 0 < q) :
    localLq q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
      |(lebesgue N).real (Metric.ball (0 : Space N) R) -
        (lebesgue N).real (Metric.ball (0 : Space N) r)| := by
  by_cases hRr : R ≤ r
  · have hE := nested_ball_error (N := N) hq hRr
    have hV : (lebesgue N).real (Metric.ball (0 : Space N) R) ≤
        (lebesgue N).real (Metric.ball (0 : Space N) r) := by
      have hnonneg := localLq_nonneg q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r)
      rw [hE] at hnonneg
      linarith
    rw [hE, abs_of_nonpos (sub_nonpos.mpr hV)]
    ring
  · have hrR : r ≤ R := (lt_of_not_ge hRr).le
    have hreverse : localLq q (TfcTf000.ballIndicator N R - TfcTf000.ballIndicator N r) =
        localLq q (TfcTf000.ballIndicator N r - TfcTf000.ballIndicator N R) := by
      unfold localLq absPow
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, abs_sub_comm]
    have hE := nested_ball_error (N := N) hq hrR
    have hV : (lebesgue N).real (Metric.ball (0 : Space N) r) ≤
        (lebesgue N).real (Metric.ball (0 : Space N) R) := by
      have hnonneg := localLq_nonneg q (TfcTf000.ballIndicator N r - TfcTf000.ballIndicator N R)
      rw [hE] at hnonneg
      linarith
    rw [hreverse, hE, abs_of_nonneg (sub_nonneg.mpr hV)]

/-- Actual normalized original radial grounds supply the phase ball. -/
theorem ground_phase_ball_error_identity {params : Parameters} {u : Profile params.N}
    (wu : WeakRadialWitness u) (hu : IsGroundState params u) {r : ℝ} (hr : 0 < r) :
    localLq r (phaseProfile (normalizedProfile params u) - ballTrial params.N) =
      |massL2 (phaseProfile (normalizedProfile params u)) - 1| := by
  obtain ⟨R, hR, hphase⟩ := ground_normalized_phase_exists_ball wu hu
  have hdiff : phaseProfile (normalizedProfile params u) - ballTrial params.N =ᵐ[lebesgue params.N]
      TfcTf000.ballIndicator params.N R - TfcTf000.ballIndicator params.N (unitRadius params.N) := by
    filter_upwards [hphase] with x hx
    change phaseProfile (normalizedProfile params u) x - ballTrial params.N x =
      TfcTf000.ballIndicator params.N R x - TfcTf000.ballIndicator params.N (unitRadius params.N) x
    rw [hx]
    rfl
  have hmass := massL2_congr_ae hphase
  rw [ballIndicator_massL2] at hmass
  rw [localLq_congr_ae hdiff r, ballIndicator_difference_localLq hr]
  change |(lebesgue params.N).real (Metric.ball (0 : Space params.N) R) -
    (lebesgue params.N).real (volumeOneBall params.N)| = _
  rw [volumeOneBall_real hu.isAdmissible.1, ← hmass]

/-- Both L2 and Lq phase-to-ball errors follow from the actual volume limit.
Only the genuine centered weak witness is added to the original family. -/
theorem ground_phase_ball_localLq_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => localLq r (phaseProfile (N := N)
      ((normalizedProfile (zeroParameters N p q (alpha i)) (u i) : Profile N)) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  have hmass := ground_normalized_phase_mass_tendsto hN hp hq ha hpos hu
  have hmassN : Tendsto (fun i => massL2 (N := N) (phaseProfile (N := N)
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
    apply hmass.congr'
    exact Eventually.of_forall fun i => by rfl
  have habs : Tendsto (fun i => |massL2 (phaseProfile (N := N)
      ((normalizedProfile (zeroParameters N p q (alpha i)) (u i) : Profile N))) - 1|) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero] using (hmassN.sub_const 1).abs
  apply habs.congr'
  filter_upwards [hu, hw] with i hui hwi
  obtain ⟨wui⟩ := hwi
  exact (ground_phase_ball_error_identity wui hui hr).symm

theorem ground_phase_ball_massL2_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i))
    (hw : ∀ᶠ i in l, Nonempty (WeakRadialWitness (u i))) :
    Tendsto (fun i => massL2 (phaseProfile (N := N)
      ((normalizedProfile (zeroParameters N p q (alpha i)) (u i) : Profile N)) - ballTrial N)) l (𝓝 (0 : ℝ)) := by
  simpa only [localLq, absPow, Real.rpow_two, massL2] using
    ground_phase_ball_localLq_tendsto hN hp hq ha hpos hu hw (by norm_num : (0 : ℝ) < 2)

end TfcTf000.AlphaZero
end
end
