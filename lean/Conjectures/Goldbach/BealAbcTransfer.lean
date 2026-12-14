import Mathlib

theorem Conjectures.Goldbach.BealAbcTransfer : (by
  classical
  exact
    ∀ M : ℕ, (∀ A B C : ℕ, 0 < A → 0 < B → A+B=C → Nat.Coprime A B → C ≤ M ∨ C^12 ≤ (∏ p ∈ (A*B*C).primeFactors, p)^13) → ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → z^c ≤ M) := by
  intro M abc x y z a b c hx hy hz ha hb hc eq prim
  have cp : Nat.Coprime (x^a) (y^b) := by
    apply Nat.coprime_of_dvd
    intro p hp px py
    exact prim ⟨p, hp, hp.dvd_of_dvd_pow px, hp.dvd_of_dvd_pow py,
      hp.dvd_of_dvd_pow (show p ∣ z^c from eq ▸ dvd_add px py)⟩
  have X := pow_pos hx a
  have Y := pow_pos hy b
  have Z : 1 < z^c := by omega
  rcases abc _ _ _ X Y eq cp with h | h
  · exact h
  have factors : (x^a * y^b * z^c).primeFactors = (x*y*z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul X.ne' Y.ne', Nat.primeFactors_pow x (by omega),
      Nat.primeFactors_pow y (by omega), Nat.primeFactors_pow z (by omega),
      Nat.primeFactors_mul (by positivity) hz.ne', Nat.primeFactors_mul hx.ne' hy.ne']
  rw [factors] at h
  have rad := Nat.le_of_dvd (show 0 < x*y*z by positivity) (Nat.prod_primeFactors_dvd _)
  have lower := h.trans (Nat.pow_le_pow_left rad 13)
  let w (n : ℕ) := if n = 3 then 4 else 3
  have wt : w a + w b + w c ≤ 11 := by
    have ne : ¬ (a = 3 ∧ b = 3 ∧ c = 3) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact fermatLastTheoremThree x y z hx.ne' hy.ne' hz.ne' eq
    unfold w
    split_ifs <;> omega
  have scale (u n : ℕ) (hu : 0 < u) (hn : 3 ≤ n) (hpow : u^n ≤ z^c) :
      u^12 ≤ (z^c)^(w n) := by
    refine le_trans ?_ (Nat.pow_le_pow_left hpow (w n))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right hu
    unfold w
    split <;> omega
  have upper : (x*y*z)^12 ≤ (z^c)^11 := by
    rw [mul_pow, mul_pow]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (scale x a hx ha (by omega))
      (scale y b hy hb (by omega))) (scale z c hz hc le_rfl)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) wt
  have impossible : (z^c)^(12*12) ≤ (z^c)^(11*13) := by
    rw [pow_mul, pow_mul (z^c) 11]
    refine (Nat.pow_le_pow_left lower 12).trans ?_
    rw [← pow_mul, Nat.mul_comm 13 12, pow_mul]
    exact Nat.pow_le_pow_left upper 13
  exact False.elim ((Nat.pow_lt_pow_right Z (by decide : 11*13 < 12*12)).not_ge impossible)
