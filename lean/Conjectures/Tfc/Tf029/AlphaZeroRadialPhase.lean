import Conjectures.Tfc.Tf029.AlphaZeroPhaseCapture
import Conjectures.Tfc.Tf029.OriginalRadial
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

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
