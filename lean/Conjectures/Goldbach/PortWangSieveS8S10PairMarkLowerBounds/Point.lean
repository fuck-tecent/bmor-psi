import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.PointSieve
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CountTarget

/-!
Adapted from PortWangSieveSbbSameBandPairLowerPremise.Point (our #3110
source). Each strictly increasing pair in the rectangle contributes once.
The final prime count comparison adapts WeakChenLi2026S2SieveLower/CountTarget,
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0.
-/

open Finset Filter WangSieve Dyadic2k.RI WangS4
open scoped Classical
open Wang2.Pack (Weight)
noncomputable section
namespace PM.Count
open BB.Count (pool mem_pool pool_lt pool_subset revenue)

private theorem pair_card (c : Cell) (N m : ℕ) :
    (∑ p ∈ c.left N, ∑ q ∈ c.right N with p < q,
        if p ∣ m ∧ q ∣ m ∧ hasSurvived N m then (1:ℝ) else 0) =
      if hasSurvived N m then ((pairs c N m).card:ℝ) else 0 := by
  by_cases hs : hasSurvived N m
  case neg => simp [hs]
  rw [ite_eq_left hs, pairs, ← sum_boole, sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hpq : p < q <;> simp [hs,hpq]

private theorem sum_divisor {ι : Type*} (s : Finset ι) (f : ι → Weight) (m : ℕ) :
    divisorSum (∑ i ∈ s, f i : Weight) m = ∑ i ∈ s, divisorSum (f i) m := by
  simp only [divisorSum,arith_sum_apply]
  exact sum_comm

theorem full_point {c : Cell} (hc : c.Valid) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
      ∀ m ≠ 0, divisorSum (full c η k N b) m -
        (divisorSum (fixFull c η N b) m - divisorSum (fixFull c η N a) m) ≤
        if hasSurvived N m then ((pairs c N m).card:ℝ)
        else 0 := by
  filter_upwards [paired_point hc] with k hk N hN hl hu η e a b hη hs m hm
  rw [← pair_card c N m]
  simp only [full,fixFull,sum_divisor,← sum_sub_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  obtain ⟨hq,hlt⟩ := mem_filter.mp hq
  exact hk N hN hl hu hη hs p hp q hq hlt m hm


private lemma tally_nonneg (c : Cell) (N p : ℕ) : 0 ≤ tally c N p := by
  unfold tally
  split <;> positivity

theorem revenue_le {c : Cell} (hc : c.Valid) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
        revenue N (full c η k N b) -
          (revenue N (fixFull c η N b) - revenue N (fixFull c η N a)) ≤
          Real.log N * ∑ p ∈ range N, tally c N p := by
  filter_upwards [full_point hc] with k hk N hN hl hu η e a b hη hs
  have hsub : pool N ⊆ range N := (pool_subset N).trans (filter_subset _ _)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg N) (tally_nonneg c N p)))
  simp only [revenue, ← sum_sub_distrib, ← mul_sub]
  refine sum_le_sum fun p hp => ?_
  have hlt := pool_lt hp
  have hpoint : divisorSum (full c η k N b) (N-p) -
      (divisorSum (fixFull c η N b) (N-p) - divisorSum (fixFull c η N a) (N-p)) ≤ tally c N p := by
    simpa only [tally, pool_subset N hp, true_and] using
      hk N hN hl hu hη hs (N-p) (Nat.sub_pos_of_lt hlt).ne'
  refine (mul_le_mul_of_nonneg_left hpoint (Real.log_natCast_nonneg p)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (mem_pool.mp hp).2.1.pos) (Nat.cast_le.mpr hlt.le))
    (tally_nonneg c N p)

theorem normalized_lower {c : Cell} (hc : c.Valid) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η e : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
        ∀ r : ℝ, r * base N ≤ revenue N (full c η k N b) -
          (revenue N (fixFull c η N b) - revenue N (fixFull c η N a)) →
            r ≤ normal c N := by
  filter_upwards [revenue_le hc] with k hk N hN hl hu η e a b hη hs r hr
  refine (le_div_iff₀ (Wang2.Count.H_pos hN)).mpr ?_
  apply le_of_mul_le_mul_left _ (Real.log_pos (show 1 < (N:ℝ) by exact_mod_cast hN))
  rw [mul_left_comm, ← base_eq hN]
  exact hr.trans (hk N hN hl hu hη hs)

end PM.Count
end
