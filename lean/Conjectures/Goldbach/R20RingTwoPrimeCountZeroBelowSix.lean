import Mathlib

theorem Conjectures.Goldbach.R20RingTwoPrimeCountZeroBelowSix : (by
    classical
    exact ∀ (n : ℕ), n < 6 →
      (((Finset.Icc 3 n).filter (fun p => p.Prime ∧ Odd p) ×ˢ
        (Finset.Icc 3 n).filter (fun p => p.Prime ∧ Odd p)).filter
        (fun pq => pq.1 + pq.2 = n)).card = 0) := by
  classical
  intro n hn
  by_contra h
  obtain ⟨⟨p, q⟩, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hpq, hsum⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
  have hp₃ : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hq₃ : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
  change p + q = n at hsum
  omega
