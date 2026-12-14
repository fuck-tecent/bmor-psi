import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Order.Interval.Finset.Basic

theorem Conjectures.Goldbach.AcantSumfreeS06 : (by
  classical
  exact ∀ n : ℕ, ((Finset.Icc 1 n).filter Odd).card = (n+1)/2) := by
  classical
  intro n
  induction n with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx' := Finset.mem_Icc.mp hx
      omega
    rw [h0]
    rfl
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by omega, by omega⟩
        · exact ⟨h1, by omega⟩
    have hnotmem : n + 1 ∉ (Finset.Icc 1 n).filter Odd := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hIcc, Finset.filter_insert]
    by_cases hodd : Odd (n + 1)
    · rw [if_pos hodd, Finset.card_insert_of_notMem hnotmem, ih]
      obtain ⟨k, hk⟩ := hodd
      omega
    · rw [if_neg hodd, ih]
      have heven : Even (n + 1) := (Nat.even_or_odd (n + 1)).resolve_right hodd
      obtain ⟨k, hk⟩ := heven
      omega
