import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalDefs

/-! Normalized Fourier coefficients on a cyclic interval. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators ComplexConjugate

variable {q : ℕ} [NeZero q]

def phase (ξ x : ZMod q) : ℂ := ZMod.stdAddChar (ξ*x)

def hat (f : ZMod q → ℝ) (ξ : ZMod q) : ℂ := 𝔼 x, (f x : ℂ) * phase ξ x

theorem phase_add (ξ x y : ZMod q) : phase ξ (x+y) = phase ξ x * phase ξ y := by
  rw [phase, mul_add, AddChar.map_add_eq_mul]
  rfl

theorem phase_neg (ξ x : ZMod q) : phase ξ (-x) = conj (phase ξ x) := by
  rw [phase, mul_neg, AddChar.map_neg_eq_conj]
  rfl

theorem phase_comm (ξ x : ZMod q) : phase ξ x = phase x ξ := by
  rw [phase, phase, mul_comm]

theorem phase_sub (ξ x y : ZMod q) : phase ξ (x-y) = phase ξ x * conj (phase ξ y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem norm_phase (ξ x : ZMod q) : ‖phase ξ x‖ = 1 := AddChar.norm_apply _ _

theorem phase_zero (x : ZMod q) : phase 0 x = 1 := by
  rw [phase, zero_mul, AddChar.map_zero_eq_one]

theorem phase_sum (ξ : ZMod q) : ∑ x, phase ξ x = if ξ = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, phase_zero, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

theorem hat_zero (f : ZMod q → ℝ) : hat f 0 = (density f : ℂ) := by
  simp only [hat, phase_zero, mul_one, density, Complex.ofReal_expect]

theorem hat_one (ξ : ZMod q) : hat (fun _ => 1) ξ = if ξ = 0 then 1 else 0 := by
  simp only [hat, Complex.ofReal_one, one_mul, Fintype.expect_eq_sum_div_card,
    ZMod.card, phase_sum]
  split <;> simp [NeZero.ne (q : ℂ)]

theorem hat_add (f g : ZMod q → ℝ) (ξ : ZMod q) : hat (f+g) ξ = hat f ξ + hat g ξ := by
  simp only [hat, Pi.add_apply, Complex.ofReal_add, add_mul, expect_add_distrib]

theorem hat_sub (f g : ZMod q → ℝ) (ξ : ZMod q) : hat (f-g) ξ = hat f ξ - hat g ξ := by
  simp only [hat, Pi.sub_apply, Complex.ofReal_sub, sub_mul, expect_sub_distrib]

theorem hat_neg (f : ZMod q → ℝ) (ξ : ZMod q) : hat f (-ξ) = conj (hat f ξ) := by
  simp only [hat, map_expect, map_mul, Complex.conj_ofReal, phase, neg_mul,
    AddChar.map_neg_eq_conj]

theorem hat_inv (f : ZMod q → ℝ) (x : ZMod q) :
    (f x : ℂ) = ∑ ξ, hat f ξ * conj (phase ξ x) := by
  simp only [hat, expect_mul, ← expect_sum_comm, mul_assoc, ← phase_sub, ← mul_sum]
  have hs (y : ZMod q) : ∑ ξ, phase ξ (y-x) = if y=x then (q : ℂ) else 0 := by
    simp_rw [phase_comm _ (y-x), phase_sum, sub_eq_zero]
  simp only [hs, Fintype.expect_eq_sum_div_card, ZMod.card, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  exact (mul_div_cancel_right₀ _ (NeZero.ne (q : ℂ))).symm

theorem hat_mul (f g : ZMod q → ℝ) (ξ : ZMod q) :
    hat (f*g) ξ = ∑ r, hat f (ξ-r) * hat g r := by
  unfold hat
  simp only [expect_mul, ← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  rw [Pi.mul_apply, Complex.ofReal_mul, hat_inv g x, mul_sum, sum_mul]
  apply sum_congr rfl
  intro r _
  rw [phase_comm (ξ-r), phase_sub, phase_comm x ξ, phase_comm x r]
  unfold hat
  ring

theorem expect_mul_hat (f g : ZMod q → ℝ) :
    ((𝔼 x, f x * g x : ℝ) : ℂ) = ∑ ξ, conj (hat f ξ) * hat g ξ := by
  change (density (f*g) : ℂ) = _
  rw [← hat_zero, hat_mul]
  simp only [zero_sub, hat_neg]

theorem parseval (f : ZMod q → ℝ) : ∑ ξ, ‖hat f ξ‖^2 = 𝔼 x, f x^2 := by
  apply Complex.ofReal_injective
  simp only [sq, expect_mul_hat, Complex.ofReal_sum, Complex.ofReal_mul]
  apply sum_congr rfl
  intro ξ _
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]

theorem abs_expect_mul_le (f g : ZMod q → ℝ) :
    |𝔼 x, f x * g x| ≤ ∑ ξ, ‖hat f ξ‖*‖hat g ξ‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, expect_mul_hat]
  simpa only [norm_mul, Complex.norm_conj] using norm_sum_le (univ : Finset (ZMod q))
    (fun ξ => conj (hat f ξ) * hat g ξ)

end ShortAP
