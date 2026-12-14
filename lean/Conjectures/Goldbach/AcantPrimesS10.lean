import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS10 : (by
  classical
  exact ∀ n : ℕ, Odd n → ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ => x.1.Prime ∧ x.2.Prime ∧ x.1+x.2=n)).card ≤ 2) := by
  classical
  intro n hn
  have hs : ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ =>
      x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 = n)) ⊆
        {(2,n-2),(n-2,2)} := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb,hsum⟩ := (Finset.mem_filter.mp hp).2
    change a.Prime at ha
    change b.Prime at hb
    change a+b=n at hsum
    rcases ha.eq_two_or_odd with h|h
    · subst a; have h' : b = n-2 := by omega
      simp [h']
    rcases hb.eq_two_or_odd with h'|h'
    · subst b; have h'' : a = n-2 := by omega
      simp [h'']
    rcases hn with ⟨k,hk⟩
    omega
  exact (Finset.card_le_card hs).trans Finset.card_le_two

