import Mathlib

theorem Conjectures.Goldbach.Gs06UniqueSupport : (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ S T : Finset ℕ, 0∉S → 0∉T → V S=V T → S=T) := by
  classical
  intro A V
  have recA (n : ℕ) : A (n+2) = 2*A (n+1) + A n := rfl
  have bound (n : ℕ) : ∑ i ∈ Finset.range (n+1), A i ≤ A (n+1) := by
    induction n with
    | zero => simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; exact le_rfl
    | succ n =>
      rw [Finset.sum_range_succ, recA n]
      omega
  intro S T hS hT he
  change ∑ i ∈ S, A i = ∑ i ∈ T, A i at he
  have eq : ∑ i ∈ S \ T, A i = ∑ i ∈ T \ S, A i := by
    exact Finset.sum_sdiff_eq_sum_sdiff_iff.mpr he
  have cmp (X Y : Finset ℕ) (m : ℕ) (hm : m ∈ X) (hz : 0 ∉ X)
      (hy : 0 ∉ Y) (lt : ∀ i ∈ Y, i < m) :
      ∑ i ∈ Y, A i < ∑ i ∈ X, A i := by
    cases m with
    | zero => exact (hz hm).elim
    | succ n =>
      have sub : insert 0 Y ⊆ Finset.range (n+1) := by
        intro i hi
        rw [Finset.mem_range]
        rcases Finset.mem_insert.mp hi with rfl | h
        · omega
        exact lt i h
      have u := (Finset.sum_le_sum_of_subset sub (f := A)).trans (bound n)
      rw [Finset.sum_insert hy, show A 0 = 1 from rfl] at u
      have v := Finset.single_le_sum (f := A) (fun i _ => Nat.zero_le (A i)) hm
      omega
  by_contra h
  let D := (S \ T) ∪ (T \ S)
  have ne : D.Nonempty := by
    by_contra hn
    apply h
    ext i
    simp only [D, Finset.Nonempty, Finset.mem_union, Finset.mem_sdiff] at hn
    grind
  let m := D.max' ne
  have top (i : ℕ) (hi : i ∈ D) : i ≤ m := Finset.le_max' D i hi
  have zs : 0 ∉ S \ T := fun h => hS (Finset.mem_sdiff.mp h).1
  have zt : 0 ∉ T \ S := fun h => hT (Finset.mem_sdiff.mp h).1
  rcases Finset.mem_union.mp (D.max'_mem ne) with hs | ht
  · apply (cmp _ _ m hs zs zt _).ne eq.symm
    intro i hi
    exact lt_of_le_of_ne (top i (Finset.mem_union_right _ hi)) (by
      rintro rfl
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp hi).1)
  · apply (cmp _ _ m ht zt zs _).ne eq
    intro i hi
    exact lt_of_le_of_ne (top i (Finset.mem_union_left _ hi)) (by
      rintro rfl
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_sdiff.mp hi).1)
