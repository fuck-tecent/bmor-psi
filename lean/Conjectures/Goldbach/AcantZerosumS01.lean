import Mathlib

theorem Conjectures.Goldbach.AcantZerosumS01 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n), ∃ i j : ℕ, i ≤ j ∧ j < n ∧ (∑ k ∈ Finset.Icc i j, if h : k < n then a ⟨k,h⟩ else 0) = 0) := by
  classical
  intro n hn a
  let f : ℕ → ZMod n := fun k => if h : k < n then a ⟨k, h⟩ else 0
  let g : Fin (n + 1) → ZMod n := fun m => ∑ k ∈ Finset.range m.val, f k
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
    rw [ZMod.card n, Fintype.card_fin]
    omega
  obtain ⟨x, y, hxy, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hval_ne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have huv_exists : ∃ u v : ℕ, u < v ∧ v ≤ n ∧
      (∑ k ∈ Finset.range u, f k) = (∑ k ∈ Finset.range v, f k) := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨x.val, y.val, hlt, by have := y.isLt; omega, hEq⟩
    · exact ⟨y.val, x.val, hgt, by have := x.isLt; omega, hEq.symm⟩
  obtain ⟨u, v, huv, hv, hsum⟩ := huv_exists
  have hdisj : Disjoint (Finset.range u) (Finset.Icc u (v - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  have hunion : Finset.range u ∪ Finset.Icc u (v - 1) = Finset.range v := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hsplit : (∑ k ∈ Finset.range v, f k) =
      (∑ k ∈ Finset.range u, f k) + (∑ k ∈ Finset.Icc u (v - 1), f k) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hzero : (∑ k ∈ Finset.Icc u (v - 1), f k) = 0 := by
    have h1 : (∑ k ∈ Finset.range u, f k) + (∑ k ∈ Finset.Icc u (v - 1), f k) =
        (∑ k ∈ Finset.range u, f k) + 0 := by
      rw [add_zero, ← hsplit, hsum]
    exact add_left_cancel h1
  refine ⟨u, v - 1, ?_, ?_, hzero⟩
  · omega
  · omega
