import Conjectures.Tfc.Tf029.CriticalProfilePowerConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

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
