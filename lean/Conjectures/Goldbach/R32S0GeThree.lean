import Mathlib

theorem Conjectures.Goldbach.R32S0GeThree : ¬ ∀ n : ℕ, 2 ≤ n →
    ∃ l : List ℕ, l.length ≤ 2 ∧ (∀ p ∈ l, p = 0 ∨ p.Prime) ∧ l.sum = n := by
  intro h
  obtain ⟨l, hlen, hmem, hsum⟩ := h 27 (by norm_num)
  cases l with
  | nil => simp at hsum
  | cons a l1 =>
    cases l1 with
    | nil =>
      simp at hsum
      rcases hmem a (by simp) with ha0 | hap
      · rw [ha0] at hsum
        omega
      · rw [hsum] at hap
        norm_num [Nat.Prime] at hap
    | cons b l2 =>
      cases l2 with
      | nil =>
        simp at hsum
        have ha : a = 0 ∨ a.Prime := hmem a (by simp)
        have hb : b = 0 ∨ b.Prime := hmem b (by simp)
        rcases ha with ha0 | hap
        · rw [ha0, Nat.zero_add] at hsum
          rcases hb with hb0 | hbp
          · omega
          · rw [hsum] at hbp
            norm_num [Nat.Prime] at hbp
        · rcases hb with hb0 | hbp
          · rw [hb0, Nat.add_zero] at hsum
            rw [hsum] at hap
            norm_num [Nat.Prime] at hap
          · rcases hap.eq_two_or_odd' with h2 | hodd
            · subst h2
              rw [show b = 25 by omega] at hbp
              norm_num [Nat.Prime] at hbp
            · rcases hbp.eq_two_or_odd' with h2 | hodd2
              · subst h2
                rw [show a = 25 by omega] at hap
                norm_num [Nat.Prime] at hap
              · have heven : Even (a + b) := hodd.add_odd hodd2
                rw [hsum] at heven
                obtain ⟨k, hk⟩ := heven
                omega
      | cons c l3 =>
        simp only [List.length_cons] at hlen
        omega
