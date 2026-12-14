import Mathlib
theorem Conjectures.Goldbach.FctExponents : (by
  classical
  exact
    ∀ x a y b z c : ℕ, 1 < x → 1 < y → 1 < z → 2 ≤ a → 2 ≤ b → 2 ≤ c →
    a*b+b*c+c*a < a*b*c → Nat.Coprime x y → x^a ≤ y^b → x^a+y^b = z^c → 902576261010649 < z^c →
    z^c ≤ 2^50 → a < 50 ∧ b < 50 ∧ c ≤ 50) := by
  intro x a y b z c hx hy hz ha hb hc habc hcop hle hsum hbig hsmall
  have hx2 : 2 ≤ x := hx
  have hy2 : 2 ≤ y := hy
  have hz2 : 2 ≤ z := hz
  have h2a : 2 ^ a ≤ x ^ a := Nat.pow_le_pow_left hx2 a
  have h2b : 2 ^ b ≤ y ^ b := Nat.pow_le_pow_left hy2 b
  have h2c : 2 ^ c ≤ z ^ c := Nat.pow_le_pow_left hz2 c
  have hsum_le : x ^ a + y ^ b ≤ 2 ^ 50 := by rw [hsum]; exact hsmall
  have h2sum : 2 ^ a + 2 ^ b ≤ 2 ^ 50 := le_trans (Nat.add_le_add h2a h2b) hsum_le
  have h2bpos : 0 < 2 ^ b := by positivity
  have h2apos : 0 < 2 ^ a := by positivity
  have ha_lt : a < 50 := by
    apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    calc 2 ^ a < 2 ^ a + 2 ^ b := Nat.lt_add_of_pos_right h2bpos
      _ ≤ 2 ^ 50 := h2sum
  have hb_lt : b < 50 := by
    apply (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
    calc 2 ^ b < 2 ^ a + 2 ^ b := Nat.lt_add_of_pos_left h2apos
      _ ≤ 2 ^ 50 := h2sum
  have hc_le : c ≤ 50 := by
    apply (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp
    exact le_trans h2c hsmall
  exact ⟨ha_lt, hb_lt, hc_le⟩
