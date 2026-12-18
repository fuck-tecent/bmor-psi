import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Gs09ProductLog : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    ∀ r a : ℕ, Nat.Prime r → ¬ r ∣ a → ∀ b : ℕ, ¬ r ∣ b → Q r (a*b)=(Q r a+Q r b) % r) := by
  intro Q r a hr ha b hb
  have expand (n : ℕ) (hn : ¬ r ∣ n) : ∃ x : ℕ, n ^ (r - 1) = r * x + 1 := by
    have h : n ^ (r - 1) % r = 1 % r :=
      Nat.ModEq.pow_card_sub_one_eq_one hr (hr.coprime_iff_not_dvd.mpr hn).symm
    refine ⟨n ^ (r - 1) / r, ?_⟩
    rw [Nat.mod_eq_of_lt hr.one_lt] at h
    exact (Nat.mod_add_div (n ^ (r - 1)) r).symm.trans (by rw [h, add_comm])
  obtain ⟨x, hx⟩ := expand a ha
  obtain ⟨y, hy⟩ := expand b hb
  have hab : (a * b) ^ (r - 1) = r * (x + y + r * (x * y)) + 1 := by
    rw [mul_pow, hx, hy]
    ring
  change (((a * b) ^ (r - 1) - 1) / r) % r =
    (((a ^ (r - 1) - 1) / r) % r + ((b ^ (r - 1) - 1) / r) % r) % r
  simp only [hab, hx, hy, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hr.pos,
    Nat.add_mul_mod_self_left]
  exact Nat.add_mod x y r
