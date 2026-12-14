import Mathlib

theorem Conjectures.Goldbach.AgfGringSexyPrimeLocalAdmissibility : (
by
  classical
  exact (∀ n : ℕ, Even n → n % 3 = 1 →
      ∀ p q : ℕ, p.Prime → q.Prime → 3 < p → 3 < q → p + q = n → 3 ∣ (q - p : ℤ)) ∧
    (∀ l : ℕ, l.Prime →
      (l = 2 → ∀ a : ZMod 2, a = 0 → ∃ x y : ZMod 2, x ≠ 0 ∧ y ≠ 0 ∧ y + 6 ≠ 0 ∧ x + y = a) ∧
      (3 ≤ l → ∀ a : ZMod l, ∃ x y : ZMod l, x ≠ 0 ∧ y ≠ 0 ∧ y + 6 ≠ 0 ∧ x + y = a))
) := by
  constructor
  · intro n _hn hn p q hp hq hpa hqa hs
    have hmod (x : ℕ) (h : x.Prime) (hx : 3 < x) : x % 3 ≠ 0 := by
      intro h3
      have := (h.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3))
      omega
    have hp3 := hmod p hp hpa
    have hq3 := hmod q hq hqa
    rw [← hs, Nat.add_mod] at hn
    have hp2 : p % 3 = 2 := by omega
    have hq2 : q % 3 = 2 := by omega
    exact ⟨((q/3 : ℕ) : ℤ) - ((p/3:ℕ):ℤ),by omega⟩
  · intro l hl
    constructor
    · rintro _ a rfl
      exact ⟨1, 1, by decide, by decide, by decide, by decide⟩
    · intro h a
      by_cases he : l = 3
      · subst l
        fin_cases a
        · exact ⟨1,2,by decide,by decide,by decide,rfl⟩
        · exact ⟨2,2,by decide,by decide,by decide,rfl⟩
        · exact ⟨1,1,by decide,by decide,by decide,rfl⟩
      have : NeZero l := ⟨hl.ne_zero⟩
      let bad : Finset (ZMod l) := {0, -(6:ZMod l), a}
      have hc : bad.card ≤ 3 := by
        unfold bad
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      have hlt : bad.card < (Finset.univ : Finset (ZMod l)).card := by
        rw [Finset.card_univ, ZMod.card]
        omega
      obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      refine ⟨a-y,y,sub_ne_zero.mpr (Ne.symm hy.2.2),hy.1,?_,sub_add_cancel _ _⟩
      exact fun hzero => hy.2.1 (eq_neg_of_add_eq_zero_left hzero)
