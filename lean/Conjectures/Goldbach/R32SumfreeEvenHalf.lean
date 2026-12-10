import Mathlib

theorem Conjectures.Goldbach.R32SumfreeEvenHalf : (by
    classical
    exact ∀ (n : ℕ) [NeZero n], 2 ≤ n → Even n →
      ((Finset.univ : Finset (ZMod n)).filter (fun x : ZMod n => Odd x.val)).card = n / 2 ∧
      ∀ x y : ZMod n, Odd x.val → Odd y.val → ¬ Odd (x + y).val) := by
  intro n _ _ hn
  obtain ⟨k, hk⟩ := hn
  constructor
  · rw [← Finset.card_range (n / 2)]
    apply Finset.card_bij (fun (x : ZMod n) _ => x.val / 2)
    · intro x _
      apply Finset.mem_range.mpr
      have hx := x.val_lt
      omega
    · intro x hx y hy h
      have hxodd : Odd x.val := (Finset.mem_filter.mp hx).2
      have hyodd : Odd y.val := (Finset.mem_filter.mp hy).2
      rw [Nat.odd_iff] at hxodd hyodd
      have hval : x.val = y.val := by omega
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod n)) hval
    · intro j hj
      have hjlt := Finset.mem_range.mp hj
      let x : ZMod n := ((2 * j + 1 : ℕ) : ZMod n)
      have hx : x.val = 2 * j + 1 := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Nat.odd_iff, hx]
        omega
      · rw [hx]
        omega
  · intro x y hx hy
    rw [Nat.odd_iff] at hx hy ⊢
    by_cases h : x.val + y.val < n
    · rw [ZMod.val_add_of_lt h]
      omega
    · rw [ZMod.val_add_of_le (Nat.le_of_not_gt h)]
      omega
