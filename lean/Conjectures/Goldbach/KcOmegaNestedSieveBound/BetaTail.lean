import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

namespace KcNestedSieve

open Finset
open scoped BigOperators

noncomputable section

def factorialTerm (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  (m.factorial : ℝ) / (k.factorial : ℝ) * t ^ k

lemma factorialTerm_nonneg (m k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ factorialTerm m t k := by
  unfold factorialTerm
  positivity

lemma factorialTerm_succ (m : ℕ) (t : ℝ) (k : ℕ) :
    factorialTerm m t (k + 1) = factorialTerm m t k * (t / (k + 1 : ℝ)) := by
  rw [factorialTerm, factorialTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk, hf]

lemma geom_eighteenth_le (N : ℕ) : (∑ k ∈ range N, (1 / 18 : ℝ) ^ k) ≤ 18 / 17 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

lemma factorial_tail_le (m l N : ℕ) {t A : ℝ} (hl : 8 ≤ l)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (hA : factorialTerm m t l ≤ A) :
    (∑ k ∈ range N, factorialTerm m t (l + k)) ≤ 18 / 17 * A := by
  have hAnn := (factorialTerm_nonneg m l ht).trans hA
  have hstep : ∀ k : ℕ, factorialTerm m t (l + k) ≤ A * (1 / 18 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih =>
      rw [Nat.add_succ, factorialTerm_succ, pow_succ, ← mul_assoc]
      have hlarge : (9 : ℝ) ≤ ((l + k : ℕ) : ℝ) + 1 := by
        have : 8 ≤ l + k := by omega
        have : (8 : ℝ) ≤ ((l + k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpos : 0 < ((l + k : ℕ) : ℝ) + 1 := by positivity
      exact (mul_le_mul_of_nonneg_right ih (div_nonneg ht hpos.le)).trans <|
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).mpr (by linarith))
          (mul_nonneg hAnn (pow_nonneg (by norm_num) _))
  calc
    (∑ k ∈ range N, factorialTerm m t (l + k)) ≤
        ∑ k ∈ range N, A * (1 / 18 : ℝ) ^ k := sum_le_sum fun k _ => hstep k
    _ ≤ 18 / 17 * A := by
      rw [← mul_sum, mul_comm A]
      exact mul_le_mul_of_nonneg_right (geom_eighteenth_le N) hAnn

lemma factorial_overflow_large (m N : ℕ) {t : ℝ} (hm : 7 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∑ k ∈ range N, factorialTerm m t (m + 1 + k)) ≤ (9 / 136) * t ^ m := by
  have h8 : (8 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hbase : factorialTerm m t (m + 1) ≤ t ^ m / 16 := by
    rw [factorialTerm_succ, factorialTerm, div_self (by positivity : (m.factorial : ℝ) ≠ 0), one_mul]
    have hquot : t / ((m : ℝ) + 1) ≤ (1 / 16 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hquot (pow_nonneg ht m)
  have h := factorial_tail_le m (m + 1) N (by omega) ht ht' hbase
  linarith

lemma factorial_overflow_small (m N : ℕ) {t : ℝ} (hm : m ≤ 7) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∑ k ∈ range N, factorialTerm m t (8 + k)) ≤ (9 / 17408 : ℝ) := by
  have hfac : (m.factorial : ℝ) ≤ (7 : ℕ).factorial := by
    exact_mod_cast Nat.factorial_le hm
  have hbase : factorialTerm m t 8 ≤ 1 / 2048 := by
    calc
      factorialTerm m t 8 ≤ ((7 : ℕ).factorial : ℝ) / ((8 : ℕ).factorial : ℝ) * (1 / 2 : ℝ) ^ 8 := by
        unfold factorialTerm
        gcongr
      _ = 1 / 2048 := by norm_num [Nat.factorial]
  have h := factorial_tail_le m 8 N (by omega) ht ht' hbase
  linarith

end
end KcNestedSieve

