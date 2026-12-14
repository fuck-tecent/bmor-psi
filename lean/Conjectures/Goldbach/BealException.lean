import Mathlib

theorem Conjectures.Goldbach.BealException : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → ¬ (∃ p : ℕ, Nat.Prime p ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z) → ((∏ p ∈ (x^a*y^b*z^c).primeFactors, p) : ℝ)^(1+1/12 : ℝ) < (z^c : ℕ)) := by
  intro x y z a b c hx hy hz ha hb hc he _
  have hX := pow_pos hx a
  have hY := pow_pos hy b
  have hZ := pow_pos hz c
  have hne : ¬ (a = 3 ∧ b = 3 ∧ c = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree x y z hx.ne' hy.ne' hz.ne' he
  have hrad : (∏ p ∈ (x^a*y^b*z^c).primeFactors, p) ≤ x*y*z := by
    rw [Nat.primeFactors_mul (mul_pos hX hY).ne' hZ.ne',
        Nat.primeFactors_mul hX.ne' hY.ne',
        Nat.primeFactors_pow x (show a ≠ 0 by omega),
        Nat.primeFactors_pow y (show b ≠ 0 by omega),
        Nat.primeFactors_pow z (show c ≠ 0 by omega),
        ← Nat.primeFactors_mul hx.ne' hy.ne',
        ← Nat.primeFactors_mul (mul_pos hx hy).ne' hz.ne']
    exact Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  let k := fun n : ℕ => if n = 3 then 4 else 3
  have bound (t n : ℕ) (ht : 0 < t) (hn : 3 ≤ n) (hle : t^n ≤ z^c) :
      t^12 ≤ (z^c)^(k n) := by
    apply le_trans _ (Nat.pow_le_pow_left hle (k n))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right ht
    unfold k
    split <;> omega
  have hk : k a + k b + k c ≤ 11 := by
    unfold k
    split_ifs <;> omega
  have hpow : (∏ p ∈ (x^a*y^b*z^c).primeFactors, p)^12 ≤ (z^c)^11 := by
    apply le_trans (Nat.pow_le_pow_left hrad 12)
    rw [mul_pow, mul_pow]
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (bound x a hx ha (by omega))
      (bound y b hy hb (by omega))) (bound z c hz hc le_rfl))
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hZ hk
  let R := (∏ p ∈ (x^a*y^b*z^c).primeFactors, (p : ℝ))
  let N : ℝ := ↑(z^c : ℕ)
  have hR : 0 ≤ R := by unfold R; positivity
  have hN : 1 < N := by
    unfold N
    exact_mod_cast (show 1 < z^c by omega)
  have hcast : R^12 ≤ N^11 := by
    unfold R N
    rw [← Nat.cast_prod]
    exact_mod_cast hpow
  calc
    R ^ (1+1/12 : ℝ) = (R^12) ^ (13/144 : ℝ) := by
      rw [← Real.rpow_natCast_mul hR]
      norm_num
    _ ≤ (N^11) ^ (13/144 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
    _ < N ^ (1 : ℝ) := by
      rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ N)]
      exact Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
    _ = N := Real.rpow_one _
