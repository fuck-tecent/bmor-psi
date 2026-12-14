import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.WeightedHarm

/-! Weighted close divisors. A row at b is controlled by the reciprocal
of the harmonic mass at b. The remaining harmonic sum telescopes after
taking logarithms, including the first term separately. -/

open Finset
noncomputable section
namespace Slim

private def nearConstant : ℝ :=
  4 * (1 + 2 * Real.log 4 + 2 * (Real.log 4 + 4))

private lemma nearConstant_pos : 0 < nearConstant := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold nearConstant
  positivity

/-- Closeness gives both b/d ≤ 2 and log(2b) ≤ log 4 + log d.
This permits using the global weighted logarithmic sum even on a narrow row. -/
private lemma row_term {b d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (hbd : near b d) :
    (b : ℝ) * harm 1 (2 * b) ^ 2 * (F 1 d / d) ≤
      2 * ((1 + 2 * Real.log 4) * F 1 d + 2 * (F 1 d * Real.log d)) := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hz : (b : ℝ) / d ≤ 2 := (div_le_iff₀ hd0).mpr (by exact_mod_cast hbd.1)
  have hlog : Real.log ((2 * b : ℕ) : ℝ) ≤ Real.log 4 + Real.log d := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hd0.ne']
    apply Real.log_le_log (by positivity)
    have : 2 * b ≤ 4 * d := by unfold near at hbd; omega
    exact_mod_cast this
  have hh : harm 1 (2 * b) ^ 2 ≤ 1 + 2 * Real.log 4 + 2 * Real.log d := by
    refine (harm_sq_le (show 1 ≤ 2 * b by omega)).trans ?_
    linarith only [hlog]
  have hf := F_nonneg 1 d
  calc
    _ = (b : ℝ) / d * (harm 1 (2*b) ^ 2 * F 1 d) := by ring
    _ ≤ 2 * ((1 + 2 * Real.log 4 + 2 * Real.log d) * F 1 d) :=
      mul_le_mul hz (mul_le_mul_of_nonneg_right hh hf) (by positivity) (by norm_num)
    _ = _ := by ring

private lemma row_total (X : ℕ) :
    (∑ d ∈ Icc 1 X, 2 * ((1 + 2 * Real.log 4) * F 1 d + 2 * (F 1 d * Real.log d))) ≤
      2 * ((1 + 2 * Real.log 4) * (X * harm 1 X) +
        2 * ((Real.log 4 + 4) * X * harm 1 X)) := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sum_F_le 1 X) (by positivity))
      (mul_le_mul_of_nonneg_left (sum_F_log_le X) (by norm_num))) (by norm_num)

private lemma row_sum (Z : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (∑ d ∈ (Icc 1 Z).filter (near b), F 1 d / d) ≤ nearConstant / harm 1 b := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hh : 0 < harm 1 b := zero_lt_one.trans_le (one_le_harm 1 hb)
  have hmono : harm 1 b ≤ harm 1 (2*b) := harm_mono _ (by omega)
  have hh' := hh.trans_le hmono
  have hs : 0 ≤ ∑ d ∈ (Icc 1 Z).filter (near b), F 1 d / d :=
    sum_nonneg fun d _ => div_nonneg (F_nonneg 1 d) (Nat.cast_nonneg _)
  rw [le_div_iff₀ hh, mul_comm]
  refine (mul_le_mul_of_nonneg_right hmono hs).trans ?_
  apply le_of_mul_le_mul_left _ (mul_pos hb0 hh')
  rw [← mul_assoc, mul_assoc (b : ℝ), ← sq, mul_sum]
  refine (sum_le_sum (fun d hd => row_term hb (mem_Icc.mp (mem_filter.mp hd).1).1
    (mem_filter.mp hd).2)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (t := Icc 1 (2*b)) ?_ ?_).trans ?_
  · intro d hd
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, hd'.2⟩
  · intro d hd _
    have hf := F_nonneg 1 d
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr (mem_Icc.mp hd).1 : (1 : ℝ) ≤ d)
    positivity
  refine (row_total (2*b)).trans_eq ?_
  unfold nearConstant
  push_cast
  ring

/-- The increment divided by the new mass is at most the logarithmic
increment. At b = 1 the normalized weight is precisely 1. -/
private lemma normalized_sum {Z : ℕ} (hZ : 1 ≤ Z) :
    (∑ b ∈ Icc 1 Z, F 1 b / b / harm 1 b) ≤ 1 + Real.log (harm 1 Z) := by
  induction Z, hZ using Nat.le_induction with
  | base => simp [harm, F_one]
  | succ n hn ih =>
    have h : 0 < harm 1 n := zero_lt_one.trans_le (one_le_harm 1 hn)
    have h' : 0 < harm 1 (n+1) := zero_lt_one.trans_le (one_le_harm 1 (by omega))
    have hlog := Real.log_le_sub_one_of_pos (div_pos h h')
    rw [Real.log_div h.ne' h'.ne'] at hlog
    have hinc : harm 1 (n+1) = harm 1 n + F 1 (n+1) / ((n+1 : ℕ) : ℝ) := by
      unfold harm
      exact sum_Icc_succ_top (by omega) _
    have heq : F 1 (n+1) / ((n+1 : ℕ) : ℝ) / harm 1 (n+1) =
        1 - harm 1 n / harm 1 (n+1) := by
      rw [← sub_eq_of_eq_add' hinc, sub_div, div_self h'.ne']
    rw [sum_Icc_succ_top (by omega), heq]
    linarith only [ih, hlog]

/-- The weighted mass of all pairs within a factor of two grows at most
like an iterated logarithm. No coprimality or product restriction is needed. -/
theorem near_harm : ∃ C : ℝ, 0 < C ∧ ∀ Z : ℕ, 1 ≤ Z →
    (∑ b ∈ Icc 1 Z, ∑ d ∈ (Icc 1 Z).filter (near b), F 1 b / b * (F 1 d / d)) ≤
      C * (1 + Real.log (1 + 2 * Real.log Z)) := by
  refine ⟨nearConstant, nearConstant_pos, ?_⟩
  intro Z hZ
  have h1 := one_le_harm 1 hZ
  have hh : harm 1 Z ≤ 1 + 2 * Real.log Z :=
    (le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)).trans (harm_sq_le hZ)
  have hz := Real.log_le_log (zero_lt_one.trans_le h1) hh
  calc
    _ ≤ ∑ b ∈ Icc 1 Z, nearConstant * (F 1 b / b / harm 1 b) := by
      refine sum_le_sum fun b hb => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (row_sum Z (mem_Icc.mp hb).1)
        (div_nonneg (F_nonneg 1 b) (Nat.cast_nonneg _))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((normalized_sum hZ).trans (by linarith only [hz]))
        nearConstant_pos.le

end Slim
