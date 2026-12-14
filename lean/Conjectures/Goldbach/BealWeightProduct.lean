import Mathlib

theorem Conjectures.Goldbach.BealWeightProduct : (by
  classical
  exact
    ∀ x y z a b c : ℕ, 0 < x → 0 < y → 0 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → (4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c) → (x*y*z)^12 ≤ (z^c)^11) := by
  intro x y z a b c hx hy hz ha hb hc heq hlarge
  have hX : x^a ≤ z^c := heq ▸ Nat.le_add_right _ _
  have hY : y^b ≤ z^c := heq ▸ Nat.le_add_left _ _
  have bound (u n k : ℕ) (hu : 0 < u) (h : u^n ≤ z^c) (hk : 12 ≤ n*k) :
      u^12 ≤ (z^c)^k := by
    calc
      u^12 ≤ u^(n*k) := Nat.pow_le_pow_right hu hk
      _ = (u^n)^k := pow_mul u n k
      _ ≤ (z^c)^k := Nat.pow_le_pow_left h k
  have combine (i j k : ℕ) (hi : 12 ≤ a*i) (hj : 12 ≤ b*j) (hk : 12 ≤ c*k)
      (hs : i+j+k = 11) : (x*y*z)^12 ≤ (z^c)^11 := by
    rw [mul_pow, mul_pow, ← hs, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (bound x a i hx hX hi) (bound y b j hy hY hj))
      (bound z c k hz le_rfl hk)
  rcases hlarge with h | h | h
  · exact combine 3 4 4 (by omega) (by omega) (by omega) rfl
  · exact combine 4 3 4 (by omega) (by omega) (by omega) rfl
  · exact combine 4 4 3 (by omega) (by omega) (by omega) rfl
