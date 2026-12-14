import Mathlib

theorem Conjectures.Goldbach.AcantPrimesS07 : (by
  classical
  exact ∀ n : ℕ, Odd n → ((Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1+x.2=n)).card ≤ 1) := by
  intro n hn
  have hmem : ∀ x ∈ (Finset.Icc 2 n ×ˢ Finset.Icc 2 n).filter (fun x : ℕ × ℕ => x.1 ≤ x.2 ∧ x.1.Prime ∧ x.2.Prime ∧ x.1+x.2=n), x = (2, n - 2) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxp, hle, hp1, hp2, hsum⟩ := hx
    have hodd : Odd (x.1 + x.2) := by rw [hsum]; exact hn
    rcases hp1.eq_two_or_odd with h12 | hodd1
    · have h1eq : x.1 = 2 := h12
      ext
      · exact h1eq
      · omega
    · have ho1 : Odd x.1 := Nat.odd_iff.mpr hodd1
      have hx2e : Even (x.1 + x.2 - x.1) := Nat.Odd.sub_odd hodd ho1
      have hx2e' : Even x.2 := by simpa [Nat.add_sub_cancel_left] using hx2e
      have h2eq : x.2 = 2 := hp2.even_iff.mp hx2e'
      have h1le : x.1 ≤ 2 := hle.trans_eq h2eq
      have h1ge : 2 ≤ x.1 := hp1.two_le
      have h1eq : x.1 = 2 := le_antisymm h1le h1ge
      rcases hn with ⟨k, hk⟩
      omega
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  rw [hmem a ha, hmem b hb]
