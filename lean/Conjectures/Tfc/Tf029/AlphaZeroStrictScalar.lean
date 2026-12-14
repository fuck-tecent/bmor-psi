import Conjectures.Tfc.Tf029.AlphaZeroMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual strict scalar deficit coercivity

F040, shape-proof Section 2, with the fixed interior exponent s=2p in the
admitted near/far adaptation. All 2<s<q are treated. The quotient after
factoring v^2 is continuous even at v=0, strictly positive away from v=1
by the proved strict weighted AM-GM theorem, and has a positive actual
large-v limit. Compactness here is only the elementary compact real
interval in this scalar lemma; no ground-family compactness is assumed.
The resulting uniform coercivity is a theorem, not a supplied error input.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace TfcTf000.AlphaZero

def reducedDeficit (q s v : ℝ) : ℝ :=
  interpolationWeight q s + (1 - interpolationWeight q s) * v ^ (q - 2) - v ^ (s - 2)

def reducedRatio (q s v : ℝ) : ℝ := reducedDeficit q s v / (1 + v ^ (q - 2))

theorem interpolationWeight_pos {q s : ℝ} (hq : 2 < q) (hsq : s < q) :
    0 < interpolationWeight q s := div_pos (sub_pos.mpr hsq) (sub_pos.mpr hq)

theorem interpolationWeight_lt_one {q s : ℝ} (hq : 2 < q) (hs : 2 < s) :
    interpolationWeight q s < 1 := by
  unfold interpolationWeight
  rw [div_lt_one (sub_pos.mpr hq)]
  linarith

theorem reduced_exponent_balance {q s : ℝ} (hq : 2 < q) :
    (q - 2) * (1 - interpolationWeight q s) = s - 2 := by
  unfold interpolationWeight
  field_simp [(sub_pos.mpr hq).ne'] <;> ring

/-- Includes v=0, which becomes strictly positive after factoring v^2. -/
theorem reducedDeficit_pos {q s v : ℝ} (hs : 2 < s) (hsq : s < q)
    (hv : 0 ≤ v) (hv1 : v ≠ 1) : 0 < reducedDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have ht := interpolationWeight_pos hq hsq
  have htc : 0 < 1 - interpolationWeight q s := sub_pos.mpr (interpolationWeight_lt_one hq hs)
  have hne : (1 : ℝ) ≠ v ^ (q - 2) := by
    intro heq
    have hbase : (1 : ℝ) ^ (q - 2) = v ^ (q - 2) := by simpa only [Real.one_rpow] using heq
    exact hv1 ((Real.rpow_left_inj zero_le_one hv (sub_pos.mpr hq).ne').mp hbase).symm
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos ht htc zero_le_one
    (Real.rpow_nonneg hv (q - 2)) (by ring : interpolationWeight q s +
      (1 - interpolationWeight q s) = 1)).2 hne
  rw [Real.one_rpow, one_mul, mul_one, ← Real.rpow_mul hv, reduced_exponent_balance hq] at hgm
  exact sub_pos.mpr hgm

theorem reducedRatio_pos {q s v : ℝ} (hs : 2 < s) (hsq : s < q)
    (hv : 0 ≤ v) (hv1 : v ≠ 1) : 0 < reducedRatio q s v :=
  div_pos (reducedDeficit_pos hs hsq hv hv1)
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2)))

theorem scalarDeficit_eq_reduced {q s v : ℝ} (hs : 2 < s) (hsq : s < q) (hv : 0 ≤ v) :
    scalarDeficit q s v = v ^ 2 * reducedDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have hqpow : v ^ 2 * v ^ (q - 2) = v ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hq).le]
    congr 1
    ring
  have hspow : v ^ 2 * v ^ (s - 2) = v ^ s := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hs).le]
    congr 1
    ring
  unfold scalarDeficit reducedDeficit
  calc
    _ = interpolationWeight q s * v ^ 2 +
        (1 - interpolationWeight q s) * (v ^ 2 * v ^ (q - 2)) - v ^ 2 * v ^ (s - 2) := by
      rw [hqpow, hspow]
    _ = _ := by ring

theorem reducedRatio_continuousOn {q s : ℝ} (hs : 2 < s) (hsq : s < q) :
    ContinuousOn (reducedRatio q s) (Ici (0 : ℝ)) := by
  have hqpow : Continuous (fun v : ℝ => v ^ (q - 2)) :=
    Real.continuous_rpow_const (sub_pos.mpr (hs.trans hsq)).le
  have hspow : Continuous (fun v : ℝ => v ^ (s - 2)) :=
    Real.continuous_rpow_const (sub_pos.mpr hs).le
  have hnum : Continuous (reducedDeficit q s) :=
    (continuous_const.add (continuous_const.mul hqpow)).sub hspow
  have hden : Continuous (fun v : ℝ => 1 + v ^ (q - 2)) := continuous_const.add hqpow
  exact hnum.continuousOn.div hden.continuousOn (fun v hv =>
    (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2))).ne')

/-- The positive large-amplitude limit is actually proved. -/
theorem reducedRatio_tendsto_atTop {q s : ℝ} (hs : 2 < s) (hsq : s < q) :
    Tendsto (reducedRatio q s) atTop (𝓝 (1 - interpolationWeight q s)) := by
  have hq : 2 < q := hs.trans hsq
  have hqneg : Tendsto (fun v : ℝ => v ^ (2 - q)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have hsneg : Tendsto (fun v : ℝ => v ^ (s - q)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hsq)
  have hnum := ((hqneg.const_mul (interpolationWeight q s)).add_const
    (1 - interpolationWeight q s)).sub hsneg
  have hden := hqneg.add_const 1
  have hlim : Tendsto (fun v : ℝ =>
      (interpolationWeight q s * v ^ (2 - q) + (1 - interpolationWeight q s) - v ^ (s - q)) /
        (v ^ (2 - q) + 1)) atTop (𝓝 (1 - interpolationWeight q s)) := by
    simpa only [Pi.div_def, mul_zero, zero_add, sub_zero, div_one] using hnum.div hden (by norm_num : (0 : ℝ) + 1 ≠ 0)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  have hinv : v ^ (2 - q) = (v ^ (q - 2))⁻¹ := by
    rw [← Real.rpow_neg hv.le]
    congr 1
    ring
  have hdiv : v ^ (s - q) = v ^ (s - 2) / v ^ (q - 2) := by
    rw [← Real.rpow_sub hv]
    congr 1
    ring
  unfold reducedRatio reducedDeficit
  rw [hinv, hdiv]
  have hpownz := (Real.rpow_pos_of_pos hv (q - 2)).ne'
  have hsum := (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv.le (q - 2))).ne'
  field_simp [hpownz, hsum]

/-- Uniform original scalar coercivity away from amplitude one. The zero
amplitude is included because both original weights vanish there. -/
theorem scalarDeficit_coercive_away_one {q s delta : ℝ} (hs : 2 < s) (hsq : s < q)
    (hdelta : 0 < delta) :
    ∃ c > 0, ∀ v : ℝ, 0 ≤ v → delta ≤ |v - 1| →
      c * (v ^ 2 + v ^ q) ≤ scalarDeficit q s v := by
  have hq : 2 < q := hs.trans hsq
  have htc : 0 < 1 - interpolationWeight q s := sub_pos.mpr (interpolationWeight_lt_one hq hs)
  have htail : ∀ᶠ v : ℝ in atTop, (1 - interpolationWeight q s) / 2 < reducedRatio q s v :=
    (reducedRatio_tendsto_atTop hs hsq).eventually (eventually_gt_nhds (half_lt_self htc))
  obtain ⟨M, hM⟩ := eventually_atTop.mp htail
  let S : Set ℝ := Icc 0 M ∩ {v | delta ≤ |v - 1|}
  have hclosed : IsClosed {v : ℝ | delta ≤ |v - 1|} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hcompact : IsCompact S := isCompact_Icc.inter_right hclosed
  have hcontinuous : ContinuousOn (reducedRatio q s) S :=
    (reducedRatio_continuousOn hs hsq).mono (fun v hv => hv.1.1)
  have hpositive : ∀ v ∈ S, 0 < reducedRatio q s v := by
    intro v hv
    apply reducedRatio_pos hs hsq hv.1.1
    intro hv1
    have hbad : delta ≤ |v - 1| := hv.2
    rw [hv1, sub_self, abs_zero] at hbad
    exact (not_le_of_gt hdelta) hbad
  obtain ⟨c0, hc0, hc0bound⟩ := hcompact.exists_forall_le' hcontinuous hpositive
  refine ⟨min c0 ((1 - interpolationWeight q s) / 2), lt_min hc0 (half_pos htc), ?_⟩
  intro v hv hvdelta
  have hratio : min c0 ((1 - interpolationWeight q s) / 2) ≤ reducedRatio q s v := by
    by_cases hvM : v ≤ M
    · exact (min_le_left _ _).trans (hc0bound v ⟨⟨hv, hvM⟩, hvdelta⟩)
    · exact (min_le_right _ _).trans (hM v (le_of_not_ge hvM)).le
  have hden : 0 < 1 + v ^ (q - 2) := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hv (q - 2))
  have hred := (le_div_iff₀ hden).mp hratio
  have hmul := mul_le_mul_of_nonneg_left hred (sq_nonneg v)
  have hqpow : v ^ 2 * v ^ (q - 2) = v ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg hv (by norm_num : (0 : ℝ) ≤ 2) (sub_pos.mpr hq).le]
    congr 1
    ring
  rw [scalarDeficit_eq_reduced hs hsq hv]
  calc
    _ = v ^ 2 * (min c0 ((1 - interpolationWeight q s) / 2) * (1 + v ^ (q - 2))) := by
      rw [← hqpow]
      ring
    _ ≤ _ := hmul

end TfcTf000.AlphaZero
