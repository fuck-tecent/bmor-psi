import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.SolutionRegularity
import Conjectures.Tfc.Tf028.AlphaZeroPhaseCapture
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The literal all-radii original-ground symmetry interface

Claim TfcTf000-F029, additive completion of the frozen weak positive-radius
symmetry chain. The existing original solution theorem supplies L-infinity
membership. A positive-volume inner strip transfers its finite essential
cap to every positive radius of the actual antitone weak representative.
Assigning that derived cap at radius zero yields the literal NNReal
antitone representative without changing the original profile off a null
set. No origin bound, radiality or extra regularity is an input to the
final original-ground consumer.

All preceding passed source files remain unchanged. Root owns promotion
and actual trust-zero checks; independent proof/fidelity acceptance is
separate from this author candidate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open ShellAverages

theorem WeakRadialWitness.radial_le_of_ae_bound {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) {r : ℝ} (hr : 0 < r) :
    w.radial r ≤ M := by
  have hP : ∀ᵐ x ∂lebesgue N, u x = w.radial ‖x‖ ∧ u x ≤ M :=
    w.ae_eq.and hbound
  obtain ⟨x, hxstrip, hxeq, hxbound⟩ := exists_mem_innerStrip_of_ae hN hr
    (half_pos hr) (half_lt_self hr) hP
  have hx0 : 0 < ‖x‖ := by
    have hxlo : r - r / 2 < ‖x‖ := hxstrip.1
    linarith
  have hxr : ‖x‖ < r := hxstrip.2
  have hle : w.radial r ≤ w.radial ‖x‖ := w.antitone hx0 hr hxr.le
  rw [← hxeq] at hle
  exact hle.trans hxbound

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_ae_bound
    {N : ℕ} {u : Profile N} (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) :
    RadialNonincreasingAtOrigin u := by
  classical
  let f : NNReal → ℝ := fun r => if r = 0 then M else w.radial (r : ℝ)
  have hf : Antitone f := by
    intro r s hrs
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · simp only [f, hr, hs, if_pos rfl, le_refl]
      · have hs0 : (0 : ℝ) < (s : ℝ) := by
          exact_mod_cast (pos_iff_ne_zero.mpr hs : 0 < s)
        simpa only [f, hr, if_pos rfl, if_neg hs] using
          w.radial_le_of_ae_bound hN hbound hs0
    · have hr0 : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hr : 0 < r)
      have hspos : (0 : NNReal) < s := (pos_iff_ne_zero.mpr hr).trans_le hrs
      have hs : s ≠ 0 := hspos.ne'
      have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
      simp only [f, if_neg hr, if_neg hs]
      exact w.antitone hr0 hs0 (by exact_mod_cast hrs)
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨f, hf, ?_⟩
  filter_upwards [w.ae_eq, hne] with x hx hxne
  have hxnorm : ‖x‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hxne
  change u x = if ‖x‖₊ = 0 then M else w.radial (‖x‖₊ : ℝ)
  simpa only [if_neg hxnorm, coe_nnnorm] using hx

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_original_ground
    {params : Parameters} {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : RadialNonincreasingAtOrigin u := by
  have hess : eLpNormEssSup u (lebesgue params.N) < ⊤ := by
    exact eLpNormEssSup_le_eLpNorm_top.trans_lt (hu.isSolution.memLp_top hu.isAdmissible).eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  have hbound : ∀ᵐ x ∂lebesgue params.N, u x ≤ (C : ℝ) := by
    filter_upwards [hC] with x hx
    have hxnorm : ‖u x‖ ≤ (C : ℝ) := by
      simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hx)
    exact (le_abs_self (u x)).trans (by simpa only [Real.norm_eq_abs] using hxnorm)
  exact w.radialNonincreasingAtOrigin_of_ae_bound hu.isAdmissible.1 hbound

end TfcTf000.RadialBoundary

namespace TfcTf000.OriginalSymmetry

open RadialBoundary

/-- The exact frozen U-SYMMETRY predicate, with the original ground input and
all real own-P competitors retained. The radius-zero cap is proved above. -/
theorem everyGroundStateHasRadialTranslation (params : Parameters) :
    EveryGroundStateHasRadialTranslation params := by
  intro u hu
  obtain ⟨v, hv, htrans, hw⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨f, hf, hfae⟩ := w.radialNonincreasingAtOrigin_of_original_ground hv
  obtain ⟨a, ha⟩ := htrans
  have hshift : translate (-a) u =ᵐ[lebesgue params.N] v := by
    simpa only [translate_neg_translate] using translate_ae_eq (-a) ha
  exact ⟨-a, f, hf, hshift.trans hfae⟩

end TfcTf000.OriginalSymmetry
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The actual radial threshold is a centered finite-radius ball

F040, strict shape-proof Section 2. The original weak radial witness is
transported through the literal positive normalization. Its actual L2
moment pays a finite outer radius through the already-proved radial tail
lemma. The supremum of the genuine threshold radii then identifies the
threshold profile away from its null sphere and the origin. Empty sets,
plateaus at the threshold, and dimension N=1 are included. Neither compact
support nor a desired threshold-ball identification is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace TfcTf000.AlphaZero
open RadialBoundary

/-- The source gauge transports the original weak witness without adding
an origin bound or any radial regularity. -/
def normalizedWeakRadialWitness {params : Parameters} {u : Profile params.N}
    (wu : WeakRadialWitness u) (hu : IsGroundState params u) :
    WeakRadialWitness (normalizedProfile params u) where
  radial := fun r => normalizingAmplitude params u * wu.radial (normalizingRadius params u * r)
  antitone := by
    have hp := hu.isAdmissible
    have had := hu.isPohozaevCompetitor.1
    have hnz := hu.isPohozaevCompetitor.2.1
    have hc := normalizingAmplitude_pos hp had hnz
    have hell := normalizingRadius_pos hp had hnz
    intro r hr s hs hrs
    exact mul_le_mul_of_nonneg_left
      (wu.antitone (mul_pos hell hr) (mul_pos hell hs)
        (mul_le_mul_of_nonneg_left hrs hell.le)) hc.le
  nonnegative := by
    have hp := hu.isAdmissible
    have had := hu.isPohozaevCompetitor.1
    have hnz := hu.isPohozaevCompetitor.2.1
    have hc := normalizingAmplitude_pos hp had hnz
    have hell := normalizingRadius_pos hp had hnz
    intro r hr
    exact mul_nonneg hc.le (wu.nonnegative _ (mul_pos hell hr))
  ae_eq := by
    have hp := hu.isAdmissible
    have had := hu.isPohozaevCompetitor.1
    have hnz := hu.isPohozaevCompetitor.2.1
    have hell := normalizingRadius_pos hp had hnz
    have hscaled := (Measure.quasiMeasurePreserving_smul
      (volume : Measure (Space params.N)) hell.ne').ae wu.ae_eq
    filter_upwards [hscaled] with x hx
    rw [normalizedProfile_apply, hx, norm_smul, Real.norm_eq_abs, abs_of_pos hell]

/-- Every genuine finite-L2 weak radial profile has a threshold ball, up to
its null sphere. The radius may be zero, which covers the empty threshold. -/
theorem weakRadial_phase_exists_ball {N : ℕ} (hN : 1 ≤ N)
    {w : Profile N} (ww : WeakRadialWitness w)
    (hw : MemLp w 2 (lebesgue N)) :
    ∃ R ≥ 0, phaseProfile w =ᵐ[lebesgue N] TfcTf000.ballIndicator N R := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hrho : Integrable (absPow (2 : ℝ) w) (lebesgue N) := by
    change Integrable (fun x => |w x| ^ (2 : ℝ)) (lebesgue N)
    simpa only [Real.norm_eq_abs, Real.rpow_two] using
      hw.integrable_norm_pow (p := 2) (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨R, hR, hRsmall⟩ := ww.exists_radius_density_lt hN hrho
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hRfloor : ww.radial R < (1 / 2 : ℝ) := by
    rw [Real.rpow_two] at hRsmall
    nlinarith [ww.nonnegative R hR]
  let S : Set ℝ := {r | 0 < r ∧ (1 / 2 : ℝ) < ww.radial r}
  have hB : BddAbove S := by
    refine ⟨R, ?_⟩
    intro r hr
    by_contra hrR
    have hle := ww.antitone hR hr.1 (lt_of_not_ge hrR).le
    linarith [hr.2]
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  by_cases hS : S.Nonempty
  · let rho : ℝ := sSup S
    obtain ⟨r, hr⟩ := hS
    have hrho : 0 < rho := hr.1.trans_le (le_csSup hB hr)
    have hnull : lebesgue N (Metric.sphere (0 : Space N) rho) = 0 :=
      Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hrho.ne'
    have hsphere : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) rho :=
      measure_eq_zero_iff_ae_notMem.mp hnull
    refine ⟨rho, hrho.le, ?_⟩
    filter_upwards [ww.ae_eq, hne, hsphere] with x hx hxne hxsphere
    have hx0 := norm_pos_iff.mpr hxne
    have hxneq : ‖x‖ ≠ rho := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hxsphere
    by_cases hxin : x ∈ Metric.ball (0 : Space N) rho
    · have hxlt : ‖x‖ < rho := by
        simpa only [Metric.mem_ball, dist_zero_right] using hxin
      obtain ⟨t, ht, hxt⟩ := (lt_csSup_iff hB ⟨r, hr⟩).mp hxlt
      have hfloor : (1 / 2 : ℝ) < ww.radial ‖x‖ :=
        ht.2.trans_le (ww.antitone hx0 ht.1 hxt.le)
      simp only [phaseProfile, hx, phaseStep, if_pos hfloor,
        TfcTf000.ballIndicator, indicator_of_mem hxin]
    · have hxle : rho ≤ ‖x‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxin
      have hxgt : rho < ‖x‖ := lt_of_le_of_ne hxle hxneq.symm
      have hnot : ¬ (1 / 2 : ℝ) < ww.radial ‖x‖ := by
        intro hf
        have hsup := le_csSup hB (show ‖x‖ ∈ S from ⟨hx0, hf⟩)
        exact (not_le_of_gt hxgt) hsup
      simp only [phaseProfile, hx, phaseStep, if_neg hnot,
        TfcTf000.ballIndicator, indicator_of_notMem hxin]
  · refine ⟨0, le_refl 0, ?_⟩
    filter_upwards [ww.ae_eq, hne] with x hx hxne
    have hx0 := norm_pos_iff.mpr hxne
    have hnot : ¬ (1 / 2 : ℝ) < ww.radial ‖x‖ := by
      intro hf
      exact hS ⟨‖x‖, hx0, hf⟩
    have hxball : x ∉ Metric.ball (0 : Space N) 0 := by simp
    simp only [phaseProfile, hx, phaseStep, if_neg hnot,
      TfcTf000.ballIndicator, indicator_of_notMem hxball]

/-- Original centered states supply the radial input through their actual
weak witness. No support or phase-ball hypothesis is added to this consumer. -/
theorem ground_normalized_phase_exists_ball {params : Parameters}
    {u : Profile params.N} (wu : WeakRadialWitness u) (hu : IsGroundState params u) :
    ∃ R ≥ 0, phaseProfile (normalizedProfile params u) =ᵐ[lebesgue params.N]
      TfcTf000.ballIndicator params.N R := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  exact weakRadial_phase_exists_ball hp.1 (normalizedWeakRadialWitness wu hu)
    (normalizedProfile_admissible hp had hnz).1

end TfcTf000.AlphaZero
end
end
end


section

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
end
