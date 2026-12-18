import Mathlib

theorem Conjectures.Goldbach.Gs09CapacityBridge : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    let S := fun r k : ℕ => (Finset.Ico 2 k).filter (fun a => W r k a)
    ∀ k n : ℕ, 2≤k →
      let P := (Finset.Ico 1 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p) ∧ p<n-p)
      ∀ t : ℕ, t*(k-1)<2*∑ p∈P, ((S p k) ∩ (S (n-p) k)).card →
      t < (P.filter (fun p => ((S p k) ∩ (S (n-p) k)).Nonempty)).card) := by
  classical
  intro Q W S k n hk P t ht
  let A := fun p => S p k ∩ S (n-p) k
  have cap (p : ℕ) : 2 * (A p).card ≤ k - 1 := by
    have mem {a : ℕ} (h : a ∈ A p) : (2 ≤ a ∧ a < k) ∧ W p k a := by
      have m := Finset.mem_filter.mp (Finset.mem_inter.mp h).1
      exact ⟨Finset.mem_Ico.mp m.1, m.2⟩
    have hd : Disjoint (A p) ((A p).image Nat.succ) := by
      refine Finset.disjoint_left.mpr ?_
      intro b hb hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      have h₁ : 4 * (p - Q p (a+1)) < p := (mem ha).2.2.2
      have h₂ : 2 * Q p (a+1) < p :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (mem hb).2.2.1
      omega
    have sub : A p ∪ (A p).image Nat.succ ⊆ Finset.Icc 2 k := by
      intro b hb
      apply Finset.mem_Icc.mpr
      rcases Finset.mem_union.mp hb with h | h
      · exact ⟨(mem h).1.1, (mem h).1.2.le⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        have := (mem ha).1
        omega
    have h := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Nat.succ_injective,
      Nat.card_Icc] at h
    omega
  let B := P.filter (fun p => (A p).Nonempty)
  have he : ∑ p ∈ B, (A p).card = ∑ p ∈ P, (A p).card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
      (fun h => hn (Finset.mem_filter.mpr ⟨hp, h⟩)))
  change t * (k-1) < 2 * ∑ p ∈ P, (A p).card at ht
  rw [← he, Finset.mul_sum] at ht
  change t < B.card
  apply Nat.lt_of_mul_lt_mul_right (a := k-1)
  calc
    _ < _ := ht
    _ ≤ ∑ _p ∈ B, (k-1) := Finset.sum_le_sum fun p _ => cap p
    _ = B.card * (k-1) := by simp
