import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Conjectures.Goldbach.PortLinnikFouradicExceptionClosureAux

private lemma sqrt_div_four {X : ℝ} (hX : 0 ≤ X) :
    Real.sqrt (X / 4) = Real.sqrt X / 2 := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.sqrt_div hX, h4]

end Conjectures.Goldbach.PortLinnikFouradicExceptionClosureAux

theorem Conjectures.Goldbach.PortLinnikFouradicExceptionClosure : (by
  classical
  exact
    let goldbach : ℕ → Prop := fun N =>
        Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
    let empirical : Prop :=
      ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N → goldbach N
    let exceptional : ℝ → ℕ := fun X =>
      ((Finset.range (Nat.floor X + 1)).filter
        (fun N => 4 ≤ N ∧ Even N ∧ ¬ goldbach N)).card
    show Prop from empirical →
      ∀ C : ℝ, 0 ≤ C →
      (∀ Y : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ Y →
        (exceptional Y : ℝ) - (exceptional (Y / 4) : ℝ) ≤
          C * Real.sqrt Y * (Real.log Y) ^ 3) →
      ∀ X : ℝ, 4 ≤ X →
        (exceptional X : ℝ) ≤ (2 * C) * Real.sqrt X * (Real.log X) ^ 3) := by
  classical
  dsimp only
  intro hemp C hC hshell X hX4
  have hrec : ∀ m : ℕ, ∀ Z : ℝ, 4 ≤ Z → Nat.floor Z = m →
      ((((Finset.range (Nat.floor Z + 1)).filter
          (fun N => 4 ≤ N ∧ Even N ∧
            ¬ (Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q))).card : ℕ) : ℝ) ≤
        (2 * C) * Real.sqrt Z * (Real.log Z) ^ 3 := by
    intro m
    refine Nat.strongRecOn m ?_
    intro n ih Z hZ4 hfloor
    have hZ_ge1 : (1 : ℝ) ≤ Z := by linarith
    have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ_ge1
    by_cases hbase : Z ≤ ((4 * 10 ^ 18 : ℕ) : ℝ)
    · have hempty :
          (Finset.range (Nat.floor Z + 1)).filter
            (fun N => 4 ≤ N ∧ Even N ∧
              ¬ (Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro N hN
        have hN_le_floor : N ≤ Nat.floor Z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
        have hfloor_le : Nat.floor Z ≤ 4 * 10 ^ 18 := by
          have h1 : (Nat.floor Z : ℝ) ≤ ((4 * 10 ^ 18 : ℕ) : ℝ) :=
            le_trans (Nat.floor_le (by linarith : (0 : ℝ) ≤ Z)) hbase
          exact_mod_cast h1
        have hN_le : N ≤ 4 * 10 ^ 18 := le_trans hN_le_floor hfloor_le
        rintro ⟨h4N, hevenN, hnotg⟩
        exact hnotg (hemp N h4N hN_le hevenN)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg Z)) (pow_nonneg hlogZ_nn 3)
    · have hgt : ((4 * 10 ^ 18 : ℕ) : ℝ) < Z := lt_of_not_ge hbase
      have hZ4_ge4 : 4 ≤ Z / 4 := by
        have hbig : ((4 * 10 ^ 18 : ℕ) : ℝ) ≥ 16 := by norm_num
        linarith
      have hlt_floor : Nat.floor (Z / 4) < n := by
        rw [← hfloor]
        have h1 : ((Nat.floor (Z / 4) + 1 : ℕ) : ℝ) ≤ Z := by
          have hfl : (Nat.floor (Z / 4) : ℝ) ≤ Z / 4 := Nat.floor_le (by linarith)
          push_cast
          linarith
        exact Nat.lt_of_succ_le (Nat.le_floor h1)
      have hih := ih (Nat.floor (Z / 4)) hlt_floor (Z / 4) hZ4_ge4 rfl
      have hlog_div_nn : 0 ≤ Real.log (Z / 4) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (Z / 4) ≤ Real.log Z :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_pow_le : (Real.log (Z / 4)) ^ 3 ≤ (Real.log Z) ^ 3 :=
        pow_le_pow_left₀ hlog_div_nn hlog_le 3
      have hprev :
          ((((Finset.range (Nat.floor (Z / 4) + 1)).filter
              (fun N => 4 ≤ N ∧ Even N ∧
                ¬ (Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q))).card : ℕ) : ℝ) ≤
            C * Real.sqrt Z * (Real.log Z) ^ 3 := by
        calc
          ((((Finset.range (Nat.floor (Z / 4) + 1)).filter
              (fun N => 4 ≤ N ∧ Even N ∧
                ¬ (Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q))).card : ℕ) : ℝ)
              ≤ (2 * C) * Real.sqrt (Z / 4) * (Real.log (Z / 4)) ^ 3 := hih
          _ = C * Real.sqrt Z * (Real.log (Z / 4)) ^ 3 := by
            rw [Conjectures.Goldbach.PortLinnikFouradicExceptionClosureAux.sqrt_div_four
              (by linarith : (0 : ℝ) ≤ Z)]
            ring
          _ ≤ C * Real.sqrt Z * (Real.log Z) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog_pow_le (mul_nonneg hC (Real.sqrt_nonneg Z))
      have hstep := hshell Z (le_of_lt hgt)
      linarith
  exact hrec (Nat.floor X) X hX4 rfl
