import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.PortHeathBrownOrderThreeConvolution : (by
  classical
  exact
    let mobiusCut : ℕ → ArithmeticFunction ℝ := fun Y =>
      ⟨fun n => if n ≤ Y then (ArithmeticFunction.moebius : ArithmeticFunction ℤ) n else 0,
        by simp⟩
    show Prop from
      ∀ (Y n : ℕ), n < (Y + 1) ^ 3 →
        ArithmeticFunction.vonMangoldt n =
          3 * (mobiusCut Y * ArithmeticFunction.log) n -
          3 * (mobiusCut Y ^ 2 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            ArithmeticFunction.log) n +
          (mobiusCut Y ^ 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ 2 *
            ArithmeticFunction.log) n) := by
  classical
  intro cut _ Y n hn
  let M : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  let Z : ArithmeticFunction ℝ := ArithmeticFunction.zeta
  let A := cut Y
  let L := ArithmeticFunction.log
  have hz : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have hL : M * L = ArithmeticFunction.vonMangoldt :=
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  have vanish (f g : ArithmeticFunction ℝ) (a b : ℕ)
      (hf : ∀ i < a, f i = 0) (hg : ∀ i < b, g i = 0) :
      ∀ i < a * b, (f * g) i = 0 := by
    intro i hi
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_eq_zero
    intro p hp
    have h := (Nat.mem_divisorsAntidiagonal.mp hp).1
    by_cases h₁ : p.1 < a
    · rw [hf _ h₁, zero_mul]
    have h₂ : p.2 < b := by
      by_contra! hh
      exact hi.not_ge (h ▸ Nat.mul_le_mul (le_of_not_gt h₁) hh)
    rw [hg _ h₂, mul_zero]
  have hz₁ : ∀ i < Y + 1, (M - A) i = 0 := by
    intro i hi
    change ((ArithmeticFunction.moebius i : ℤ) : ℝ) -
      (if i ≤ Y then ((ArithmeticFunction.moebius i : ℤ) : ℝ) else 0) = 0
    rw [if_pos (Nat.le_of_lt_succ hi), sub_self]
  have hz₂ := vanish _ _ _ _ hz₁ hz₁
  have hz₃ := vanish _ _ _ _ hz₂ hz₁
  have hlast : ∀ i < 1, (Z ^ 2 * L) i = 0 := by
    intro i hi
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]
    simp
  have hzero := vanish _ _ _ _ hz₃ hlast n (by simpa only [pow_succ, pow_zero, one_mul, mul_one] using hn)
  let P := A * L
  let Q := A ^ 2 * Z * L
  let S := A ^ 3 * Z ^ 2 * L
  have he :
      (M - A) * (M - A) * (M - A) * (Z ^ 2 * L) =
        M * L - (P + P + P) + (Q + Q + Q) - S := by
    calc
      _ = M * L * (M * Z) ^ 2 - (P + P + P) * (M * Z) ^ 2 +
          (Q + Q + Q) * (M * Z) - S := by unfold P Q S; ring
      _ = _ := by rw [hz]; ring
  rw [he, hL] at hzero
  change ArithmeticFunction.vonMangoldt n - (P n + P n + P n) + (Q n + Q n + Q n) - S n = 0 at hzero
  change ArithmeticFunction.vonMangoldt n = 3 * P n - 3 * Q n + S n
  linarith only [hzero]
