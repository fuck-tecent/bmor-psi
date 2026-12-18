import Mathlib

theorem Conjectures.Goldbach.Gs04LargestLoss : (by
  classical
  exact
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let W := fun m r : ℕ => ((T m r).filter (fun s => 5 ≤ s)).sup (fun s => s)
    let G := fun m r : ℕ => ∀ u : ℕ, (u = 1 ∨ (u ∈ T m r ∧ 5 ≤ u)) →
      r ≤ 1 + ∏ s ∈ (T m r).erase u, (s+1)
    let L := fun m r : ℕ => r ≤ 1+∏ s ∈ (T m r).erase (W m r),(s+1)
    ∀ m r : ℕ, (G m r ↔ L m r)) := by
  classical
  intro P T W G L m r
  let t := T m r
  let a := t.filter (fun s => 5 ≤ s)
  let w := a.sup (fun s => s)
  let f := fun s : ℕ => s + 1
  change (∀ u : ℕ, (u = 1 ∨ (u ∈ t ∧ 5 ≤ u)) →
    r ≤ 1 + ∏ s ∈ t.erase u, f s) ↔ r ≤ 1 + ∏ s ∈ t.erase w, f s
  have hp (s : ℕ) (hs : s ∈ t) : Nat.Prime s :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
  have h1 : 1 ∉ t := fun h => Nat.not_prime_one (hp 1 h)
  by_cases ha : a.Nonempty
  · obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup a ha (fun s => s)
    have hw : w ∈ a := (show w = v from he).symm ▸ hv
    obtain ⟨ht, _⟩ := Finset.mem_filter.mp hw
    constructor
    · exact fun h => h w (Or.inr (Finset.mem_filter.mp hw))
    intro h u hu
    refine h.trans (Nat.add_le_add_left ?_ 1)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos w)
    change f w * _ ≤ f w * _
    rw [Finset.mul_prod_erase t f ht]
    rcases hu with rfl | ⟨hut, hu5⟩
    · rw [Finset.erase_eq_of_notMem h1]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos w)
    · have huw : u ≤ w := Finset.le_sup (f := fun s => s)
        (show u ∈ a from Finset.mem_filter.mpr ⟨hut, hu5⟩)
      exact (Finset.mul_prod_erase t f hut).symm.le.trans
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ huw))
  · have hw : w = 0 := by simp [w, Finset.not_nonempty_iff_eq_empty.mp ha]
    have h0 : 0 ∉ t := fun h => Nat.not_prime_zero (hp 0 h)
    rw [hw, Finset.erase_eq_of_notMem h0]
    constructor
    · intro h
      simpa only [Finset.erase_eq_of_notMem h1] using h 1 (Or.inl rfl)
    · intro h u hu
      rcases hu with rfl | hu
      · rwa [Finset.erase_eq_of_notMem h1]
      · exact (ha ⟨u, Finset.mem_filter.mpr hu⟩).elim
