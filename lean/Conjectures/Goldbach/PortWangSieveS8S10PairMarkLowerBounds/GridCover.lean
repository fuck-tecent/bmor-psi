import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridTarget

/-! Half-open cells contribute disjoint subsets of the target pairs.
No test on the score of a cell is needed, and zero widths are allowed. -/

open Finset WangSieve WangS4
open scoped Classical
noncomputable section
namespace PM.Grid

private theorem xm (r : Mesh) : Monotone r.x :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right r.dx h) r.a

private theorem ym (r : Mesh) : Monotone r.y :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right r.dy h) r.b

private theorem axis_unique {N : ℕ} (hN : 2 ≤ N) {x : ℕ → ℕ} (hx : Monotone x)
    {i j p : ℕ}
    (hi : p ∈ marks N ((x i:ℝ)/M) ((x (i+1):ℝ)/M))
    (hj : p ∈ marks N ((x j:ℝ)/M) ((x (j+1):ℝ)/M)) : i = j := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : Monotone (fun u => (N:ℝ)^((x u:ℝ)/M)) := fun _ _ h =>
    Real.rpow_le_rpow_of_exponent_le h1
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hx h)) (Nat.cast_nonneg _))
  obtain ⟨hli,hui⟩ := (mem_marks.mp hi).2.2.2.2
  obtain ⟨hlj,huj⟩ := (mem_marks.mp hj).2.2.2.2
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hui.not_ge ((hs h).trans hlj))
  · exact h
  · exact False.elim (huj.not_ge ((hs h).trans hli))

private theorem axis_member {N m : ℕ} (hN : 2 ≤ N) (hm : m ≠ 0)
    {x : ℕ → ℕ} (hx : Monotone x) {a A : ℝ} {n i p : ℕ}
    (ha : a ≤ (x 0:ℝ)/M) (hA : (x n:ℝ)/M ≤ A) (hi : i < n)
    (hp : p ∈ marks N ((x i:ℝ)/M) ((x (i+1):ℝ)/M)) (hd : p ∣ m) :
    p ∈ interval N m a A := by
  obtain ⟨_,hpr,_,_,hl,hu⟩ := mem_marks.mp hp
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : Monotone (fun u => (x u:ℝ)/M) := fun _ _ h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hx h)) (Nat.cast_nonneg _)
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hm⟩,
    (Real.rpow_le_rpow_of_exponent_le h1 (ha.trans (hs (Nat.zero_le i)))).trans hl,
    hu.trans_le (Real.rpow_le_rpow_of_exponent_le h1 ((hs hi).trans hA))⟩

private theorem pairs_le {r : Mesh} {a A b B : ℝ} (hr : r.Inside a A b B)
    {N m : ℕ} (hN : 2 ≤ N) (hm : m ≠ 0) :
    (∑ z ∈ range r.n ×ˢ range r.n, (Count.pairs (r.box z.1 z.2).cell N m).card)
      ≤ (ordered N m a A b B).card := by
  let S := range r.n ×ˢ range r.n
  let U := fun z : ℕ × ℕ => Count.pairs (r.box z.1 z.2).cell N m
  have hdis : (S : Set (ℕ × ℕ)).PairwiseDisjoint U := by
    intro z _ w _ hn
    refine disjoint_left.mpr fun p hp hp' => hn ?_
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hx',hy'⟩ := mem_product.mp (mem_filter.mp hp').1
    exact Prod.ext (axis_unique hN (xm r) hx hx') (axis_unique hN (ym r) hy hy')
  have hsub : S.biUnion U ⊆ ordered N m a A b B := by
    refine biUnion_subset.mpr fun z hz p hp => ?_
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨hx,hlt,hd,hd'⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      axis_member hN hm (xm r) hr.left hr.right (mem_range.mp hi) hx hd,
      axis_member hN hm (ym r) hr.bottom hr.top (mem_range.mp hj) hy hd'⟩, hlt⟩
  exact (card_biUnion hdis).symm.trans_le (card_le_card hsub)

theorem cover {r : Mesh} {a A b B : ℝ} (hr : r.Inside a A b B) {N : ℕ} (hN : 2 ≤ N) :
    (∑ i ∈ range r.n, ∑ j ∈ range r.n, Count.normal (r.box i j).cell N) ≤
      whole a A b B N := by
  rw [← sum_product _ _ (fun z : ℕ × ℕ => Count.normal (r.box z.1 z.2).cell N)]
  simp only [Count.normal, whole, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Wang2.Count.H_pos hN).le
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  by_cases hs : p ∈ primeInputs N ∧ hasSurvived N (N-p)
  · simp only [Count.tally, ite_eq_left hs, ← Nat.cast_sum, Nat.cast_le]
    exact pairs_le hr hN (Nat.sub_pos_of_lt (mem_range.mp hp)).ne'
  simp [Count.tally, hs]

end PM.Grid
end
