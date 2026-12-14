import Conjectures.Tfc.Tf028.CriticalProfilePolarizationRadial
import Mathlib.MeasureTheory.Integral.Bochner.Set

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual superlevel preservation and identification of the constructed limit

The classical rearrangement dependency of TF029 Section 1, the remaining
equimeasurability step of Burchard Proposition 2.13. Frozen polarization's
actual integral preservation pays every finite word's positive-superlevel
volume. Genuine uniform convergence and the already-proved continuity from
below of strict superlevels pay every threshold of the actual limit,
including thresholds with level-set atoms. The standard Schwarz criterion
and its proved AE uniqueness identify the limit. No rearrangement limit or
equimeasurability is assumed by the final compact-test consumer.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalProfile
open HalfspacePolarization OriginalRearrangement

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

theorem compact_test_superlevel_lt_top {N : ℕ} {f : Profile N} {R t : ℝ}
    (hR : ∀ x, R < ‖x‖ → f x = 0) (ht : 0 < t) :
    superlevelDistribution f t < ∞ := by
  have hsub : {x : Space N | t < f x} ⊆ Metric.closedBall 0 R := by
    intro x hx
    by_contra hnot
    have hnorm : R < ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    change t < f x at hx
    rw [hR x hnorm] at hx
    exact (not_lt_of_ge ht.le) hx
  exact (measure_mono hsub).trans_lt (isCompact_closedBall (0 : Space N) R).measure_lt_top

/-- The actual scalar indicator transform is integrable from its genuine
finite positive superlevel. The pointwise threshold can have an atom. -/
theorem compact_test_level_indicator_integrable {N : ℕ} {f : Profile N} {R t : ℝ}
    (hc : Continuous f) (hR : ∀ x, R < ‖x‖ → f x = 0) (ht : 0 < t) :
    Integrable (fun x => if t < f x then (1 : ℝ) else 0) (lebesgue N) := by
  classical
  have hm : MeasurableSet {x : Space N | t < f x} :=
    (isOpen_lt continuous_const hc).measurableSet
  have hi : Integrable ({x : Space N | t < f x}.indicator (fun _ => (1 : ℝ))) (lebesgue N) :=
    (integrableOn_const (compact_test_superlevel_lt_top hR ht).ne).integrable_indicator hm
  exact hi

theorem compact_test_level_indicator_integral {N : ℕ} {f : Profile N} {t : ℝ}
    (hc : Continuous f) :
    (∫ x, if t < f x then (1 : ℝ) else 0 ∂lebesgue N) =
      (superlevelDistribution f t).toReal := by
  classical
  have hm : MeasurableSet {x : Space N | t < f x} :=
    (isOpen_lt continuous_const hc).measurableSet
  change (∫ x, {x : Space N | t < f x}.indicator (fun _ => (1 : ℝ)) x ∂lebesgue N) = _
  simpa only [superlevelDistribution, measureReal_def, smul_eq_mul, mul_one] using
    (integral_indicator_const (μ := lebesgue N) (1 : ℝ) hm)

/-- One genuine inward polarization preserves each positive-superlevel
volume; finiteness and both actual indicator integrals are paid. -/
theorem compact_test_polarize_superlevel_eq {N : ℕ} {f : Profile N} {K : NNReal}
    {R : ℝ} (hf : LipschitzWith K f) (hnn : ∀ x, 0 ≤ f x)
    (hR : ∀ x, R < ‖x‖ → f x = 0) {n : Space N} (hn : ‖n‖ = 1)
    {t : ℝ} (ht : t ≤ 0) {s : ℝ} (hs : 0 < s) :
    superlevelDistribution (polarize n t f) s = superlevelDistribution f s := by
  classical
  have hpCont := (polarize_lipschitz hf hn t).continuous
  have hpSupport := polarize_zero_exterior hnn hR hn ht
  have hSource := compact_test_level_indicator_integrable hf.continuous hR hs
  have hTarget := compact_test_level_indicator_integrable hpCont hpSupport hs
  have hI := integral_polarize_eq hn t f (fun a => if s < a then (1 : ℝ) else 0)
    hSource hTarget
  rw [compact_test_level_indicator_integral hpCont,
    compact_test_level_indicator_integral hf.continuous] at hI
  exact (ENNReal.toReal_eq_toReal_iff' (compact_test_superlevel_lt_top hpSupport hs).ne
    (compact_test_superlevel_lt_top hR hs).ne).mp hI

theorem FiniteInwardPolarization.superlevel_eq {N : ℕ} {f g : Profile N}
    (h : FiniteInwardPolarization f g) {K : NNReal} {B R : ℝ}
    (hf : LipschitzWith K f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hR : ∀ x, R < ‖x‖ → f x = 0) {t : ℝ} (ht : 0 < t) :
    superlevelDistribution g t = superlevelDistribution f t := by
  induction h with
  | refl => rfl
  | @step g hg n s hn hs ih =>
    have hd := hg.test_class hf hB hR
    exact (compact_test_polarize_superlevel_eq hd.1 (fun x => (hd.2.1 x).1)
      hd.2.2 hn hs ht).trans ih

/-- True uniform convergence transports EVERY strict positive threshold
of an equimeasurable sequence. Continuity from below uses a strictly
larger threshold, so no false continuity across a level-set atom is used. -/
theorem superlevel_eq_of_uniformly {N : ℕ} {f : ℕ → Profile N} {u v : Profile N}
    (hlevels : ∀ j t, 0 < t → superlevelDistribution (f j) t = superlevelDistribution u t)
    (hlim : TendstoUniformly f v atTop) {t : ℝ} (ht : 0 < t) :
    superlevelDistribution v t = superlevelDistribution u t := by
  apply le_antisymm
  · by_contra hnot
    have hgt : superlevelDistribution u t < superlevelDistribution v t := lt_of_not_ge hnot
    obtain ⟨s, hts, hs⟩ := superlevelDistribution_right_strict v hgt
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.mp hlim ((s - t) / 2)
      (half_pos (sub_pos.mpr hts))).exists
    have hsub : {x : Space N | s < v x} ⊆ {x | t < f j x} := by
      intro x hx
      have hd : |v x - f j x| < (s - t) / 2 := by
        simpa only [Real.dist_eq] using hj x
      have hb := (abs_lt.mp hd).2
      change s < v x at hx
      change t < f j x
      linarith
    have hle : superlevelDistribution v s ≤ superlevelDistribution u t :=
      (measure_mono hsub).trans_eq (hlevels j t ht)
    exact (not_lt_of_ge hle) hs
  · by_contra hnot
    have hgt : superlevelDistribution v t < superlevelDistribution u t := lt_of_not_ge hnot
    obtain ⟨s, hts, hs⟩ := superlevelDistribution_right_strict u hgt
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.mp hlim ((s - t) / 2)
      (half_pos (sub_pos.mpr hts))).exists
    have hsub : {x : Space N | s < f j x} ⊆ {x | t < v x} := by
      intro x hx
      have hd : |v x - f j x| < (s - t) / 2 := by
        simpa only [Real.dist_eq] using hj x
      have hb := (abs_lt.mp hd).1
      change s < f j x at hx
      change t < v x
      linarith
    have hle : superlevelDistribution u s ≤ superlevelDistribution v t := by
      rw [← hlevels j s (ht.trans hts)]
      exact measure_mono hsub
    exact (not_lt_of_ge hle) hs

/-- The ACTUAL constructed uniform limit satisfies the full standard
Schwarz criterion and is its unique AE representative. The original
compact test profile supplies only its ordinary test-class data. -/
theorem exists_schwarz_finite_inward_uniform_limit {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧ IsSymmetricDecreasingRearrangement f v ∧
      v =ᵐ[lebesgue N] schwarzRearrangement f ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  obtain ⟨v, hvLip, hvB, hvSupport, hvRadial, g, hg, hUniform⟩ :=
    exists_radial_finite_inward_uniform_limit hN hR hf hB hsupport
  have hcriterion : IsSymmetricDecreasingRearrangement f v := by
    refine ⟨hf.continuous.measurable.aemeasurable,
      Eventually.of_forall (fun x => (hB x).1),
      (fun t ht => compact_test_superlevel_lt_top hsupport ht),
      hvLip.continuous.measurable.aemeasurable, (fun x => (hvB x).1), hvRadial, ?_⟩
    intro t ht
    exact superlevel_eq_of_uniformly (fun j s hs => (hg j).superlevel_eq hf hB hsupport hs)
      hUniform ht
  have hcanonical := schwarzRearrangement_spec ⟨v, hcriterion⟩
  exact ⟨v, hvLip, hvB, hvSupport, hcriterion, hcriterion.unique_ae hN hcanonical,
    g, hg, hUniform⟩

end TfcTf000.CriticalProfile
