import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Gs09BinomialLinear : (by
  classical
  exact
    ∀ r a t j : ℕ, 0<r → 0<j → (a+r*t)^j % (r^2)=(a^j+j*a^(j-1)*r*t) % (r^2)) := by
  intro r a t j _ hj
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ n =>
    have expansion (k : ℕ) : ∃ q : ℕ,
        (a+r*t)^(k+1) = a^(k+1)+(k+1)*a^k*r*t + r^2*q := by
      induction k with
      | zero => exact ⟨0, by ring⟩
      | succ k ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨q*(a+r*t) + (k+1)*a^k*t^2, ?_⟩
        rw [pow_succ (a+r*t), hq]
        simp only [Nat.succ_eq_add_one, pow_succ]
        ring
    obtain ⟨q, hq⟩ := expansion n
    rw [hq, Nat.add_mul_mod_self_left, Nat.add_sub_cancel]
