import Mathlib
theorem Conjectures.Goldbach.FctWindow : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    z^c ≤ 2^50 → c = 2 → 30042908 ≤ z ∧ z ≤ 33554432) := by
  intro x a y b z c hx hy hz ha hb hc habc hcop hle heq hgt hle2 hc2
  subst hc2
  have hsq : (30042907 : ℕ)^2 = 902576261010649 := by norm_num
  have hsq2 : (33554432 : ℕ)^2 = 2^50 := by norm_num
  constructor
  · have h : (30042907 : ℕ)^2 < z^2 := by rw [hsq]; exact hgt
    have h' : 30042907 < z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp h
    omega
  · have h : z^2 ≤ (33554432 : ℕ)^2 := by rw [hsq2]; exact hle2
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h
