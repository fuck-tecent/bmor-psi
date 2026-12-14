import Mathlib

theorem Conjectures.Goldbach.FctThreshold : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    c ≤ 7 → 137 ≤ z) := by
  intro x a y b z c hx hy hz ha hb hc hsum hcop hle heq hbig hc7
  by_contra hlt
  have hz136 : z ≤ 136 := by omega
  have h1 : z^c ≤ z^7 := Nat.pow_le_pow_right (by omega) hc7
  have h2 : z^7 ≤ 136^7 := Nat.pow_le_pow_left hz136 7
  have h3 : (136:ℕ)^7 < 902576261010649 := by norm_num
  linarith
