import Mathlib.Algebra.Order.Field.Basic

/-! Mathlib port, uncompiled draft. Algebraic facts used by the ordered-field proof.
No new class, custom tactic, extension or instance declaration is introduced. -/

namespace Erdos188.OrderFacts

section Semiring
variable {α : Type} [Semiring α]

theorem rule_add_comm (a b : α) : a + b = b + a := add_comm a b
theorem rule_add_zero (a : α) : a + 0 = a := add_zero a
theorem rule_mul_assoc (a b c : α) : a * b * c = a * (b * c) := mul_assoc a b c
theorem rule_mul_one (a : α) : a * 1 = a := mul_one a
theorem rule_mul_zero (a : α) : a * 0 = 0 := mul_zero a
theorem rule_natCast_add (a b : ℕ) : ((a + b : ℕ) : α) = (a : α) + (b : α) := Nat.cast_add a b
theorem rule_natCast_mul (a b : ℕ) : ((a * b : ℕ) : α) = (a : α) * (b : α) := Nat.cast_mul a b
theorem rule_natCast_one : ((1 : ℕ) : α) = 1 := Nat.cast_one
theorem rule_natCast_succ (n : ℕ) : ((n + 1 : ℕ) : α) = (n : α) + 1 := Nat.cast_succ n
theorem rule_natCast_zero : ((0 : ℕ) : α) = 0 := Nat.cast_zero
theorem rule_one_mul (a : α) : 1 * a = a := one_mul a
theorem rule_pow_two (a : α) : a ^ 2 = a * a := pow_two a
theorem rule_right_distrib (a b c : α) : (a + b) * c = a * c + b * c := add_mul a b c
theorem rule_zero_mul (a : α) : 0 * a = 0 := zero_mul a

end Semiring

section Field
variable {α : Type} [Field α]

theorem rule_inv_mul_cancel {a : α} (h : a ≠ 0) : a⁻¹ * a = 1 := inv_mul_cancel₀ h
theorem rule_inv_zero : (0 : α)⁻¹ = 0 := inv_zero
theorem rule_mul_inv_cancel {a : α} (h : a ≠ 0) : a * a⁻¹ = 1 := mul_inv_cancel₀ h
theorem rule_of_mul_eq_zero {a b : α} (h : a * b = 0) : a = 0 ∨ b = 0 := mul_eq_zero.mp h
theorem rule_zero_ne_one : (0 : α) ≠ 1 := zero_ne_one

end Field

section Ordered
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem rule_inv_pos_iff {a : R} : 0 < a⁻¹ ↔ 0 < a := inv_pos
theorem rule_lt_mul_inv_iff_mul_lt (a b : R) {c : R} (h : 0 < c) :
    a < b * c⁻¹ ↔ a * c < b := by
  rw [← div_eq_mul_inv]
  exact lt_div_iff₀ h
theorem rule_mul_inv_lt_iff_lt_mul (a c : R) {b : R} (h : 0 < b) :
    a * b⁻¹ < c ↔ a < c * b := by
  rw [← div_eq_mul_inv]
  exact div_lt_iff₀ h
theorem rule_mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (h' : 0 ≤ c) :
    c * a ≤ c * b := mul_le_mul_of_nonneg_left h h'
theorem rule_mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (h' : 0 ≤ c) :
    a * c ≤ b * c := mul_le_mul_of_nonneg_right h h'
theorem rule_mul_le_mul_of_nonpos_left {a b c : R} (h : a ≤ b) (h' : c ≤ 0) :
    c * b ≤ c * a := mul_le_mul_of_nonpos_left h h'
theorem rule_mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (h' : 0 < c) :
    c * a < c * b := mul_lt_mul_of_pos_left h h'
theorem rule_mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (h' : 0 < c) :
    a * c < b * c := mul_lt_mul_of_pos_right h h'
theorem rule_mul_neg_of_neg_of_pos {a b : R} (h₁ : a < 0) (h₂ : 0 < b) :
    a * b < 0 := mul_neg_of_neg_of_pos h₁ h₂
theorem rule_mul_neg_of_pos_of_neg {a b : R} (h₁ : 0 < a) (h₂ : b < 0) :
    a * b < 0 := mul_neg_of_pos_of_neg h₁ h₂
theorem rule_mul_nonneg {a b : R} (h₁ : 0 ≤ a) (h₂ : 0 ≤ b) :
    0 ≤ a * b := mul_nonneg h₁ h₂
theorem rule_mul_pos {a b : R} (h₁ : 0 < a) (h₂ : 0 < b) :
    0 < a * b := mul_pos h₁ h₂
theorem rule_mul_pos_iff {a b : R} :
    0 < a * b ↔ 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 := mul_pos_iff
theorem rule_natCast_le_natCast_of_le (a b : ℕ) (h : a ≤ b) :
    (a : R) ≤ (b : R) := Nat.cast_le.mpr h
theorem rule_natCast_lt_natCast_of_lt (a b : ℕ) (h : a < b) :
    (a : R) < (b : R) := Nat.cast_lt.mpr h
theorem rule_natCast_nonneg {a : ℕ} : 0 ≤ (a : R) := Nat.cast_nonneg a
theorem rule_sq_nonneg {a : R} : 0 ≤ a ^ 2 := sq_nonneg a
theorem rule_sq_pos {a : R} (h : a ≠ 0) : 0 < a ^ 2 := by
  rw [pow_two, mul_pos_iff]
  rcases lt_or_gt_of_ne h with l | r
  · exact Or.inr ⟨l,l⟩
  · exact Or.inl ⟨r,r⟩

end Ordered
end Erdos188.OrderFacts
