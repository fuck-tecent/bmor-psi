import Conjectures.Tfc.Tf039.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual positive-superlevel distribution and the standard inverse levels

F042 / TF029, the classical Schwarz habitation dependency in original
Section 1. Every needed original density has finite L2 moment. Its actual
positive superlevels are finite; integer tails vanish and continuity of
measure gives the strict inverse relation for EVERY nonnegative threshold.
No original ground, target rearrangement or equimeasurability is assumed.
Non-strict Riesz comparison remains a distinct analytic obligation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

/-- The literal positive-superlevel distribution, including infinite values
at nonpositive thresholds when the original whole space has infinite mass. -/
def superlevelDistribution {N : ℕ} (rho : Profile N) (t : ℝ) : ℝ≥0∞ :=
  lebesgue N {x | t < rho x}

theorem superlevelDistribution_antitone {N : ℕ} (rho : Profile N) :
    Antitone (superlevelDistribution rho) := by
  intro s t hst
  exact measure_mono (fun x hx => hst.trans_lt hx)

/-- Finite L2 moment gives actual finite positive-superlevel measure. -/
theorem superlevelDistribution_lt_top {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    superlevelDistribution rho t < ∞ := by
  have htwo : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho
  have hi : Integrable (fun x : Space N => |rho x| ^ (2 : ℕ)) (lebesgue N) := by
    have hpI := finite_power_integrable (by norm_num : (0 : ℝ) < 2) htwo
    change Integrable (fun x : Space N => |rho x| ^ (2 : ℝ)) (lebesgue N) at hpI
    simpa only [Real.rpow_two] using hpI
  have hs : {x : Space N | t < rho x} ⊆ {x | t ^ (2 : ℕ) < |rho x| ^ (2 : ℕ)} := by
    intro x hx
    have hxpos : 0 < rho x := ht.trans hx
    change t ^ (2 : ℕ) < |rho x| ^ (2 : ℕ)
    rw [abs_of_pos hxpos]
    exact pow_lt_pow_left₀ hx ht.le (by decide : (2 : ℕ) ≠ 0)
  exact (measure_mono hs).trans_lt (hi.measure_gt_lt_top (sq_pos_of_pos ht))

/-- Actual integer superlevel measures tend to zero; no vanishing-at-infinity
or level-set hypothesis is supplied. -/
theorem superlevelDistribution_integer_tendsto_zero {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    Tendsto (fun n : ℕ => superlevelDistribution rho ((n : ℝ) + 1))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  let s : ℕ → Set (Space N) := fun n => {x | (n : ℝ) + 1 < rho x}
  have hs (n : ℕ) : NullMeasurableSet (s n) (lebesgue N) :=
    hrho.aemeasurable.nullMeasurableSet_preimage (s := Ioi ((n : ℝ) + 1)) measurableSet_Ioi
  have hanti : Antitone s := by
    intro i j hij x hx
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    change (i : ℝ) + 1 < rho x
    change (j : ℝ) + 1 < rho x at hx
    linarith
  have hfinite : ∃ n, lebesgue N (s n) ≠ ∞ := by
    refine ⟨0, ?_⟩
    simpa only [s, superlevelDistribution, Nat.cast_zero, zero_add] using
      (superlevelDistribution_lt_top hrho (by norm_num : (0 : ℝ) < 1)).ne
  have hempty : (⋂ n, s n) = ∅ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (rho x)
      have hxn : (n : ℝ) + 1 < rho x := mem_iInter.mp hx n
      exfalso
      linarith
    · intro hx
      exact False.elim hx
  have h := tendsto_measure_iInter_atTop (μ := lebesgue N) hs hanti hfinite
  rw [hempty, measure_empty] at h
  simpa only [s, superlevelDistribution, Function.comp_def] using h

/-- Continuity from below gives a STRICT upper threshold whenever an actual
superlevel volume strictly exceeds v. Infinite zero-level volume is allowed. -/
theorem superlevelDistribution_right_strict {N : ℕ} (rho : Profile N)
    {t : ℝ} {v : ℝ≥0∞} (hv : v < superlevelDistribution rho t) :
    ∃ s : ℝ, t < s ∧ v < superlevelDistribution rho s := by
  let s : ℕ → Set (Space N) := fun n => {x | t + 1 / ((n : ℝ) + 1) < rho x}
  have hmono : Monotone s := by
    intro i j hij x hx
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    have hfrac := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1) hcast
    change t + 1 / ((j : ℝ) + 1) < rho x
    change t + 1 / ((i : ℝ) + 1) < rho x at hx
    linarith
  have hunion : (⋃ n, s n) = {x | t < rho x} := by
    ext x
    simp only [mem_iUnion, mem_setOf_eq]
    constructor
    · rintro ⟨n, hn⟩
      change t + 1 / ((n : ℝ) + 1) < rho x at hn
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < rho x - t :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (sub_pos.mpr hx))
      obtain ⟨n, hn⟩ := hsmall.exists
      refine ⟨n, ?_⟩
      change t + 1 / ((n : ℝ) + 1) < rho x
      linarith
  have hdist : superlevelDistribution rho t =
      ⨆ n : ℕ, superlevelDistribution rho (t + 1 / ((n : ℝ) + 1)) := by
    change lebesgue N {x | t < rho x} = ⨆ n : ℕ, lebesgue N (s n)
    rw [← hunion]
    exact hmono.measure_iUnion
  rw [hdist] at hv
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hv
  refine ⟨t + 1 / ((n : ℝ) + 1), ?_, hn⟩
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The standard nonnegative inverse-level set, with zero inserted so its
real supremum has a nonempty defining set at EVERY positive volume. -/
def quantileLevels {N : ℕ} (rho : Profile N) (v : ℝ≥0∞) : Set ℝ :=
  insert 0 {t | 0 < t ∧ v < superlevelDistribution rho t}

def distributionQuantile {N : ℕ} (rho : Profile N) (v : ℝ≥0∞) : ℝ :=
  sSup (quantileLevels rho v)

theorem quantileLevels_bddAbove {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {v : ℝ≥0∞} (hv : 0 < v) :
    BddAbove (quantileLevels rho v) := by
  obtain ⟨n, hn⟩ := ((superlevelDistribution_integer_tendsto_zero hrho).eventually
    (gt_mem_nhds hv)).exists
  refine ⟨(n : ℝ) + 1, ?_⟩
  intro t ht
  rcases mem_insert_iff.mp ht with ht | ht
  · rw [ht]
    positivity
  · by_contra hle
    have hnt : (n : ℝ) + 1 < t := lt_of_not_ge hle
    have hdist := superlevelDistribution_antitone rho hnt.le
    exact lt_asymm (ht.2.trans_le hdist) hn

theorem distributionQuantile_nonnegative {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {v : ℝ≥0∞} (hv : 0 < v) :
    0 ≤ distributionQuantile rho v :=
  le_csSup (quantileLevels_bddAbove hrho hv) (mem_insert 0 _)

/-- Actual inverse distribution is decreasing on all positive volumes. -/
theorem distributionQuantile_antitoneOn {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    AntitoneOn (distributionQuantile rho) (Ioi 0) := by
  intro v hv w hw hvw
  apply csSup_le_csSup (quantileLevels_bddAbove hrho hv) (insert_nonempty 0 _)
  intro t ht
  rcases mem_insert_iff.mp ht with ht | ht
  · exact mem_insert_iff.mpr (Or.inl ht)
  · exact mem_insert_iff.mpr (Or.inr ⟨ht.1, hvw.trans_lt ht.2⟩)

/-- The EXACT strict inverse relation at every nonnegative threshold.
No continuity or rearrangement relation is assumed as an input. -/
theorem lt_distributionQuantile_iff {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {v : ℝ≥0∞} (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    t < distributionQuantile rho v ↔ v < superlevelDistribution rho t := by
  have hbd := quantileLevels_bddAbove hrho hv
  constructor
  · intro h
    obtain ⟨s, hs, hts⟩ := (lt_csSup_iff hbd (insert_nonempty 0 _)).mp h
    rcases mem_insert_iff.mp hs with hs | hs
    · subst s
      exact False.elim ((not_lt_of_ge ht) hts)
    · exact hs.2.trans_le (superlevelDistribution_antitone rho hts.le)
  · intro h
    obtain ⟨s, hts, hvs⟩ := superlevelDistribution_right_strict rho h
    exact hts.trans_le (le_csSup hbd (mem_insert_iff.mpr
      (Or.inr ⟨ht.trans_lt hts, hvs⟩)))

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual generic Schwarz habitation and all positive-power moment preservation

F042 / TF029, the classical rearrangement dependency of original Section 1.
Actual inverse superlevels are represented by balls of the SAME finite
Lebesgue volume, with a harmless zero-origin value. This pays the existing
F029 criterion for EVERY nonnegative AE L2 density, before any ground exists.
The canonical frozen schwarzRearrangement is reused. Layer cake preserves
EVERY positive power and the whole original DensityClass, including m<1.
Non-strict Riesz interaction comparison is NOT inferred from habitation.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasureOnCompacts (lebesgue N) := by
  unfold lebesgue
  infer_instance

/-- Radius of the genuine Euclidean ball of a finite prescribed volume. -/
def volumeRadius (N : ℕ) (v : ℝ≥0∞) : ℝ :=
  (v.toReal / AlphaZero.unitVolume N) ^ ((N : ℝ)⁻¹)

theorem volumeRadius_zero {N : ℕ} (hN : 1 ≤ N) : volumeRadius N 0 = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  simp only [volumeRadius, ENNReal.toReal_zero, zero_div,
    Real.zero_rpow (inv_pos.mpr hNr).ne']

theorem volumeRadius_pos {N : ℕ} {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ∞) :
    0 < volumeRadius N v :=
  Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos hv hvt) (AlphaZero.unitVolume_pos N)) _

theorem volumeRadius_pow {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0∞}
    (hv : v ≠ 0) (hvt : v ≠ ∞) :
    volumeRadius N v ^ N = v.toReal / AlphaZero.unitVolume N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  rw [volumeRadius, ← Real.rpow_natCast]
  exact Real.rpow_inv_rpow (div_pos (ENNReal.toReal_pos hv hvt)
    (AlphaZero.unitVolume_pos N)).le hNr.ne'

/-- Every finite volume, INCLUDING ZERO, has its actual ball representative. -/
theorem volumeRadius_ball_measure {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    lebesgue N (Metric.ball (0 : Space N) (volumeRadius N v)) = v := by
  by_cases hv : v = 0
  · rw [hv, volumeRadius_zero hN, Metric.ball_zero, measure_empty]
  · have hR := volumeRadius_pos (N := N) hv hvt
    have hreal : (lebesgue N).real (Metric.ball (0 : Space N) (volumeRadius N v)) = v.toReal := by
      rw [ball_real_eq hR, volumeRadius_pow hN hv hvt]
      field_simp [(AlphaZero.unitVolume_pos N).ne']
    apply (ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne hvt).mp
    exact hreal

/-- Actual volume coordinate inverts to the literal radius comparison. -/
theorem ball_volume_lt_iff_radius_lt {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    (hR : 0 < R) {v : ℝ≥0∞} (hvt : v ≠ ∞) :
    lebesgue N (Metric.ball (0 : Space N) R) < v ↔ R < volumeRadius N v := by
  by_cases hv : v = 0
  · rw [hv, volumeRadius_zero hN]
    simp only [not_lt_zero, not_lt_of_ge hR.le]
  · have hRvol := volumeRadius_pos (N := N) hv hvt
    have hvreal : v.toReal = volumeRadius N v ^ N * AlphaZero.unitVolume N := by
      rw [volumeRadius_pow hN hv hvt]
      field_simp [(AlphaZero.unitVolume_pos N).ne']
    rw [← ENNReal.toReal_lt_toReal measure_ball_lt_top.ne hvt]
    change (lebesgue N).real (Metric.ball (0 : Space N) R) < v.toReal ↔ _
    rw [ball_real_eq hR, hvreal, mul_lt_mul_iff_left₀ (AlphaZero.unitVolume_pos N)]
    exact pow_lt_pow_iff_left₀ hR.le hRvol.le (by omega : N ≠ 0)

/-- A CONSTRUCTION witnessing the existing criterion; the canonical operator
continues to be frozen OriginalRearrangement.schwarzRearrangement. -/
def quantileRadialProfile {N : ℕ} (rho : Profile N) (R : ℝ) : ℝ :=
  distributionQuantile rho (lebesgue N (Metric.ball (0 : Space N) R))

def quantileRadialRepresentative {N : ℕ} (rho : Profile N) : Profile N :=
  OriginalRearrangement.radialRepresentative (quantileRadialProfile rho)

theorem quantileRadialProfile_nonnegative {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) {R : ℝ} (hR : 0 < R) :
    0 ≤ quantileRadialProfile rho R :=
  distributionQuantile_nonnegative hrho (Metric.measure_ball_pos (lebesgue N) 0 hR)

theorem quantileRadialProfile_antitoneOn {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) :
    AntitoneOn (quantileRadialProfile rho) (Ioi 0) := by
  intro R hR S hS hRS
  exact distributionQuantile_antitoneOn hrho
    (Metric.measure_ball_pos (lebesgue N) 0 hR)
    (Metric.measure_ball_pos (lebesgue N) 0 hS)
    (measure_mono (Metric.ball_subset_ball hRS))

theorem quantileRadialRepresentative_nonnegative {N : ℕ} {rho : Profile N}
    (hrho : MemLp rho 2 (lebesgue N)) (x : Space N) :
    0 ≤ quantileRadialRepresentative rho x :=
  OriginalRearrangement.radialRepresentative_nonnegative
    (fun _ hR => quantileRadialProfile_nonnegative hrho hR) x

/-- Exact positive superlevels are centered balls minus the harmless origin. -/
theorem quantileRadialRepresentative_superlevel_eq {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    {x | t < quantileRadialRepresentative rho x} =
      Metric.ball (0 : Space N) (volumeRadius N (superlevelDistribution rho t)) \ {0} := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [quantileRadialRepresentative, OriginalRearrangement.radialRepresentative,
      not_lt_of_ge ht.le]
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hvol : 0 < lebesgue N (Metric.ball (0 : Space N) ‖x‖) :=
      Metric.measure_ball_pos (lebesgue N) 0 hnorm
    simp only [mem_setOf_eq, quantileRadialRepresentative,
      OriginalRearrangement.radialRepresentative, hx, if_false, quantileRadialProfile,
      Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff,
      hx, not_false_eq_true, and_true]
    rw [lt_distributionQuantile_iff hrho hvol ht.le,
      ball_volume_lt_iff_radius_lt hN hnorm (superlevelDistribution_lt_top hrho ht).ne]

/-- Genuine measurability follows from the actual level-set construction;
zero thresholds use a COUNTABLE positive-level union. -/
theorem quantileRadialRepresentative_measurable {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) :
    Measurable (quantileRadialRepresentative rho) := by
  apply measurable_of_Ioi
  intro t
  change MeasurableSet {x | t < quantileRadialRepresentative rho x}
  by_cases ht : 0 < t
  · rw [quantileRadialRepresentative_superlevel_eq hN hrho ht]
    exact measurableSet_ball.diff (measurableSet_singleton (0 : Space N))
  · by_cases htneg : t < 0
    · have huniv : {x : Space N | t < quantileRadialRepresentative rho x} = univ := by
        ext x
        simp only [mem_setOf_eq, mem_univ, iff_true]
        exact htneg.trans_le (quantileRadialRepresentative_nonnegative hrho x)
      rw [huniv]
      exact MeasurableSet.univ
    · have htzero : t = 0 := le_antisymm (le_of_not_gt ht) (le_of_not_gt htneg)
      subst t
      have hunion : {x : Space N | 0 < quantileRadialRepresentative rho x} =
          ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) < quantileRadialRepresentative rho x} := by
        ext x
        simp only [mem_setOf_eq, mem_iUnion]
        constructor
        · intro hx
          have hsmall : ∀ᶠ n : ℕ in atTop,
              1 / ((n : ℝ) + 1) < quantileRadialRepresentative rho x :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hx)
          exact hsmall.exists
        · rintro ⟨n, hn⟩
          exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans hn
      rw [hunion]
      apply MeasurableSet.iUnion
      intro n
      rw [quantileRadialRepresentative_superlevel_eq hN hrho
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      exact measurableSet_ball.diff (measurableSet_singleton (0 : Space N))

/-- Actual equimeasurability at EVERY positive real threshold. -/
theorem quantileRadialRepresentative_superlevel_measure {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    lebesgue N {x | t < quantileRadialRepresentative rho x} =
      lebesgue N {x | t < rho x} := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [quantileRadialRepresentative_superlevel_eq hN hrho ht,
    measure_sdiff_null (by simpa only [lebesgue] using
      (measure_singleton (0 : Space N) : volume {(0 : Space N)} = 0))]
  exact volumeRadius_ball_measure hN (superlevelDistribution_lt_top hrho ht).ne

/-- Generic classical Schwarz habitation BEFORE any ground or maximizer is
known. This pays the existing frozen criterion, not a weakened replacement. -/
theorem generic_schwarz_habitation {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) (hnn : NonnegativeAE rho) :
    ∃ v : Profile N, OriginalRearrangement.IsSymmetricDecreasingRearrangement rho v := by
  refine ⟨quantileRadialRepresentative rho, hrho.aemeasurable, hnn,
    fun _ ht => superlevelDistribution_lt_top hrho ht,
    (quantileRadialRepresentative_measurable hN hrho).aemeasurable,
    quantileRadialRepresentative_nonnegative hrho, ?_, ?_⟩
  · refine ⟨quantileRadialProfile rho, quantileRadialProfile_antitoneOn hrho,
      fun _ hR => quantileRadialProfile_nonnegative hrho hR, ?_⟩
    intro x hx
    simp only [quantileRadialRepresentative, OriginalRearrangement.radialRepresentative, if_neg hx]
  · intro t ht
    exact quantileRadialRepresentative_superlevel_measure hN hrho ht

/-- The EXISTING canonical choice now has its exact criterion for every
nonnegative AE L2 density, without a supplied-minimizer premise. -/
theorem schwarzRearrangement_spec_of_nonnegative_memLp_two {N : ℕ} (hN : 1 ≤ N)
    {rho : Profile N} (hrho : MemLp rho 2 (lebesgue N)) (hnn : NonnegativeAE rho) :
    OriginalRearrangement.IsSymmetricDecreasingRearrangement rho
      (OriginalRearrangement.schwarzRearrangement rho) :=
  OriginalRearrangement.schwarzRearrangement_spec (generic_schwarz_habitation hN hrho hnn)

end TfcTf000.CriticalProfile

namespace TfcTf000.OriginalRearrangement

open CriticalProfile

/-- Layer cake turns the exact standard criterion into preservation of
EVERY positive power, including r<1 and infinite source integrals. -/
theorem IsSymmetricDecreasingRearrangement.lintegral_absPow_eq {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ENNReal.ofReal (absPow r g x) ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r f x) ∂lebesgue N := by
  have hsrc : (∫⁻ x, ENNReal.ofReal (absPow r f x) ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (f x ^ r) ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [h.source_nonnegative] with x hx
    simp only [absPow, abs_of_nonneg hx]
  have htgt : (∫⁻ x, ENNReal.ofReal (absPow r g x) ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (g x ^ r) ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [absPow, abs_of_nonneg (h.target_nonnegative x)]
  rw [htgt, hsrc,
    lintegral_rpow_eq_lintegral_meas_lt_mul (lebesgue N)
      (Eventually.of_forall h.target_nonnegative) h.target_measurable hr,
    lintegral_rpow_eq_lintegral_meas_lt_mul (lebesgue N)
      h.source_nonnegative h.source_measurable hr]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht
  rw [h.superlevel_measure t ht]

/-- Finite positive powers are ACTUALLY integrable after rearrangement. -/
theorem IsSymmetricDecreasingRearrangement.integrable_absPow {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    Integrable (absPow r g) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow r g) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |g x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (h.target_measurable.norm.pow_const r).aestronglyMeasurable
  have hn : ∀ᵐ x ∂lebesgue N, 0 ≤ absPow r g x :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖absPow r g x‖ ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r g x) ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
  refine ⟨hmeas, (hasFiniteIntegral_iff_norm _).2 ?_⟩
  rw [hnorm, h.lintegral_absPow_eq hr,
    ← ofReal_integral_eq_lintegral_ofReal (finite_power_integrable hr hf)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_lt_top

/-- Actual finite-power domain preservation at EVERY r>0. -/
theorem IsSymmetricDecreasingRearrangement.memLp {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    MemLp g (ENNReal.ofReal r) (lebesgue N) := by
  have hi := h.integrable_absPow hr hf
  apply (integrable_norm_rpow_iff h.target_measurable.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).mp
  change Integrable (fun x : Space N => |g x| ^ r) (lebesgue N) at hi
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using hi

/-- The exact original real moment, not merely its formal totalized expression. -/
theorem IsSymmetricDecreasingRearrangement.localLq_eq {N : ℕ}
    {f g : Profile N} (h : IsSymmetricDecreasingRearrangement f g)
    {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    localLq r g = localLq r f := by
  have hi := h.integrable_absPow hr hf
  have hfI := finite_power_integrable hr hf
  have hn (u : Profile N) : ∀ᵐ x ∂lebesgue N, 0 ≤ absPow r u x :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [localLq, localLq,
    integral_eq_lintegral_of_nonneg_ae (hn g) hi.1,
    integral_eq_lintegral_of_nonneg_ae (hn f) hfI.1,
    h.lintegral_absPow_eq hr]

end TfcTf000.OriginalRearrangement

namespace TfcTf000.CriticalProfile

/-- The SAME original full density class is preserved by the actual canonical
Schwarz choice, including ALL positive m<1 powers. No ground premise. -/
theorem DensityClass.schwarzRearrangement {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) {rho : Profile N} (hrho : DensityClass N m rho) :
    DensityClass N m (OriginalRearrangement.schwarzRearrangement rho) := by
  have h := schwarzRearrangement_spec_of_nonnegative_memLp_two hN hrho.memLp_two hrho.nonnegative
  have hf2 : MemLp rho (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hrho.memLp_two
  refine ⟨Eventually.of_forall h.target_nonnegative, h.memLp hm hrho.memLp_m,
    ?_, (h.localLq_eq hm hrho.memLp_m).trans hrho.moment_m, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using h.memLp (by norm_num : (0 : ℝ) < 2) hf2
  · have he := h.localLq_eq (by norm_num : (0 : ℝ) < 2) hf2
    simpa only [localLq, absPow, Real.rpow_two, massL2] using he.trans
      (show localLq 2 rho = 1 from by
        simpa only [localLq, absPow, Real.rpow_two, massL2] using hrho.moment_two)

/-- Actual centered radial AE content of the canonical generic rearrangement. -/
theorem DensityClass.schwarzRearrangement_centered {N : ℕ} {m : ℝ}
    (hN : 1 ≤ N) {rho : Profile N} (hrho : DensityClass N m rho) :
    CenteredRadial (OriginalRearrangement.schwarzRearrangement rho) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have h := schwarzRearrangement_spec_of_nonnegative_memLp_two hN hrho.memLp_two hrho.nonnegative
  obtain ⟨U, hanti, hnn, hrepr⟩ := h.target_radial
  refine ⟨U, hanti, hnn, ?_⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  filter_upwards [hne] with x hx
  simpa only [OriginalRearrangement.radialRepresentative, if_neg hx] using hrepr x hx

end TfcTf000.CriticalProfile
end
end
