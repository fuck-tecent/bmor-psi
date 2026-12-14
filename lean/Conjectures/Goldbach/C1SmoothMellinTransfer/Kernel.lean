import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Band

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def row (m : ℕ) (x : ℝ) := g x * sinc (5*x)^m
def kern (m : ℕ) (x : ℝ) := smear (m/4) (row m) x
def coeff (m : ℕ) := ((m:ℝ)/(4*π)) / g 0

lemma row_zero : row 0 = g := by ext1; simp [row]
lemma row_succ (m : ℕ) : row (m+1) = smear 5 (row m) := by
  ext1; simp [row,smear,pow_succ,mul_assoc]

lemma row_props (m : ℕ) : Integrable (row m) ∧ Continuous (row m) ∧
    ∃ k, Band k (5*(m:ℝ)) (1/10^m) ∧ ∀ t, ft (liftC (row m)) t = k t := by
  induction m with
  | zero =>
    rw [row_zero,Nat.cast_zero,mul_zero,pow_zero,div_one]
    exact ⟨g_int,g_cont,base,base_band,ft_g⟩
  | succ m ih =>
    obtain ⟨hi,hc,k,hb,he⟩ := ih
    rw [row_succ]
    refine ⟨smear_int 5 hi,smear_cont 5 hc,avg 5 k,?_,smear_ft (by norm_num) hi hc he⟩
    rw [Nat.cast_succ,mul_add,mul_one,pow_succ,div_mul_eq_div_div]
    simpa only [show (2:ℝ)*5 = 10 by norm_num] using hb.step (a:=5) (by norm_num) hi hc he

lemma kern_int (m : ℕ) : Integrable (kern m) := smear_int _ (row_props m).1
lemma kern_cont (m : ℕ) : Continuous (kern m) := smear_cont _ (row_props m).2.1

lemma kern_band {m : ℕ} (hm : 4 ≤ m) :
    ∃ k, Band k (21/4*m) ((1/10^m)/(2*((m:ℝ)/4))) ∧
      ∀ t, ft (liftC (kern m)) t = k t := by
  have h : 1 ≤ (m:ℝ)/4 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨hi,hc,k,hb,he⟩ := row_props m
  rw [show (21:ℝ)/4*m = 5*m + m/4 by ring]
  exact ⟨avg _ k,hb.step h hi hc he,smear_ft (zero_lt_one.trans_le h) hi hc he⟩

lemma kern_le (m : ℕ) (x : ℝ) : |kern m x| ≤ |g x| := by
  rw [kern,smear,row,abs_mul, abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)))

lemma coeff_pos {m : ℕ} (hm : 0 < m) : 0 < coeff m := div_pos (by positivity) g0

lemma Band.fast {k : ℝ → ℝ} {r d : ℝ} (hb : Band k r d) {u : ℝ} (h : r ≤ |u|) :
    |k u| ≤ 1 * exp (-(1/2) * exp (6*(|u|-r))) := by
  rw [abs_of_nonneg (hb.nn _),one_mul]
  refine (hb.tail (|u|-r) u (by linarith) (by linarith)).trans ?_
  rw [base,Real.exp_le_exp,Real.cosh_eq]
  linarith [Real.exp_pos (-(6 * (|u| - r)))]

end SmoothCOne
