import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 把整系数多项式的输出与输入放在同一个高度以内

先按多项式构造归纳给出幂次上界，再将两个输出常数和预设阈值吸收到一个
固定实数中。选取的指数随误差目标缩小，最后高度里的多项式次数被抵消。
-/

namespace Conjectures.Goldbach.SectorPacking.JacobianTransfer
open MvPolynomial

/-- 输入坐标的绝对值由 M 控制时，输出至多按 M 的某个固定整数次幂增长。 -/
theorem growth (g : MvPolynomial (Fin 2) ℤ) :
    ∃ (C₀ : ℝ) (d : ℕ), 0 < C₀ ∧ ∀ (x : Fin 2 → ℤ) (M : ℝ), 1 ≤ M →
      (∀ i, |(x i:ℝ)| ≤ M) → |(eval x g : ℝ)| ≤ C₀*M^d := by
  -- 按常数、加法和乘坐标变量分解，逐步构造多项式的增长界。
  induction g using MvPolynomial.induction_on with
  | C r =>
    refine ⟨|(r:ℝ)|+1,0,by positivity,?_⟩
    intro x M _ _
    rw [eval_C,pow_zero,mul_one]
    exact le_add_of_nonneg_right zero_le_one
  | add p q hp hq =>
    obtain ⟨A,a,hA,ha⟩ := hp
    obtain ⟨B,b,hB,hb⟩ := hq
    -- 半径至少为一，故两项的指数可以统一提高到较大者。
    refine ⟨A+B,max a b,add_pos hA hB,?_⟩
    intro x M hm hx
    rw [map_add,Int.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((ha x M hm hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hm (le_max_left _ _)) hA.le))
      ((hb x M hm hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hm (le_max_right _ _)) hB.le)))
  | mul_X p i hp =>
    obtain ⟨A,a,hA,ha⟩ := hp
    -- 再乘一个坐标只需把增长指数增加一。
    refine ⟨A,a+1,hA,?_⟩
    intro x M hm hx
    have : 0 ≤ M := zero_le_one.trans hm
    rw [map_mul,eval_X,Int.cast_mul,abs_mul,pow_succ,← mul_assoc]
    exact mul_le_mul (ha x M hm hx) (hx i) (abs_nonneg _) (by positivity)

/-- 选择一个正整数次数，使两个输出的增长界共享它。 -/
theorem common_growth (g h : MvPolynomial (Fin 2) ℤ) :
    ∃ (B : ℝ) (d : ℕ), 0 < B ∧ 0 < d ∧ ∀ (x : Fin 2 → ℤ) (M : ℝ), 1 ≤ M →
        (∀ i, |(x i:ℝ)| ≤ M) →
        |(eval x g : ℝ)| ≤ B*M^d ∧ |(eval x h : ℝ)| ≤ B*M^d := by
  obtain ⟨A,a,hA,ha⟩ := growth g
  obtain ⟨B,b,hB,hb⟩ := growth h
  -- 把两个指数相加再加一，既覆盖两个增长界又保证统一次数为正。
  refine ⟨A+B,a+b+1,add_pos hA hB,by omega,?_⟩
  intro x M hm hx
  have : 0 ≤ M := zero_le_one.trans hm
  constructor
  · exact (ha x M hm hx).trans (mul_le_mul (le_add_of_nonneg_right hB.le)
      (pow_le_pow_right₀ hm (by omega)) (by positivity) (by positivity))
  · exact (hb x M hm hx).trans (mul_le_mul (le_add_of_nonneg_left hA.le)
      (pow_le_pow_right₀ hm (by omega)) (by positivity) (by positivity))

/-- 坐标的共同界，取下限一以便实数次幂的运算。 -/
noncomputable def radius (x : Fin 2 → ℤ) : ℝ := max 1 (max |(x 0:ℝ)| |(x 1:ℝ)|)

/-- 所有坐标都满足半径界。 -/
theorem radius_bound (x : Fin 2 → ℤ) (i : Fin 2) : |(x i:ℝ)| ≤ radius x := by
  -- 半径定义中的内层最大值同时控制两个坐标的绝对值。
  refine le_trans ?_ (le_max_right _ _)
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- 用统一高度 H 同时控制坐标、输出增长项和给定阈值。 -/
theorem height (B : ℝ) (hB : 0 < B) (d : ℕ) (hd : 0 < d)
    (H₀ ε : ℝ) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ M : ℝ, 1 ≤ M →
      ∃ H : ℝ, H₀ ≤ H ∧ M ≤ Real.exp H ∧ B*M^d ≤ Real.exp H ∧
        Real.exp (ε / d * H) = C₀*M^ε := by
  -- 常数项同时覆盖起始高度、零和系数的对数。
  let A := max H₀ (max 0 (Real.log B))
  have ha : 0 ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb : Real.log B ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Real.exp (ε/d*A),Real.exp_pos _,?_⟩
  intro M hm
  have hp : 0 < M := zero_lt_one.trans_le hm
  -- 将高度取为常数加 d 倍半径的对数，指数化后即可控制函数值。
  have hex : Real.exp (A + d*Real.log M) = Real.exp A * M^d := by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp]
  refine ⟨A+d*Real.log M, (le_max_left _ _).trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hm))),?_,?_,?_⟩
  · rw [hex]
    have hmd : M ≤ M^d := by simpa using pow_le_pow_right₀ hm (show 1 ≤ d from hd)
    exact hmd.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr ha))
  · rw [hex]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hB).mp hb) (by positivity)
  -- 把高度误差指数除以 d，恢复到原半径时恰好只损失 ε 次幂。
  · have hnd : (d:ℝ) ≠ 0 := by positivity
    rw [Real.rpow_def_of_pos hp,← Real.exp_add]
    congr 1
    field_simp

end Conjectures.Goldbach.SectorPacking.JacobianTransfer
