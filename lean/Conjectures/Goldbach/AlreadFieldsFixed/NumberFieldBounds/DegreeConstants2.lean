import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.UnipotentAverages2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.DegreeUniformity
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.RankComparison2

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在闵可夫斯基空间中控制分母，并把数域次数和判别式的贡献分开估计。 以显式误差比较子模格的秩与维特多项式空间的相对维数。 通过积分基和加权齐次化，把二元型的估计推广到任意次数的数域。 -/

/- P.M30835 -/
section
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace LeMinDivDivTheory

def oneLeOneLeOneLe2 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def oneLeMulOfOneLeOfOneLe_5 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * oneLeOneLeOneLe2 b k + 2 * b)
def oneLeOneLeOneLe3 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * oneLeOneLeOneLe2 b k ^ (b + 2)) ^ (8 * n ^ 2)
def prodGe1 (b n k : ℕ) : ℕ := 7 * n * oneLeOneLeOneLe3 b n k * b * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k ^ 2

theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k * prodGe1 b n k ^ (2 * b) + 100 := rfl

theorem powEq_897 (b k : ℕ) : (oneLeOneLeOneLe2 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold oneLeOneLeOneLe2; push_cast; ring

theorem addEq_660 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (oneLeOneLeOneLe2 b k : ℝ) + 2 * b) := by
  unfold oneLeMulOfOneLeOfOneLe_5; push_cast; ring

theorem powEq_845 (b n k : ℕ) : (oneLeOneLeOneLe3 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (oneLeOneLeOneLe2 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold oneLeOneLeOneLe3; push_cast; ring

theorem powEq_1099 (b n k : ℕ) : (prodGe1 b n k : ℝ) =
    7 * n * (oneLeOneLeOneLe3 b n k : ℝ) * b * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) ^ 2 := by
  unfold prodGe1; push_cast; ring

theorem comparisonConstantEqPow (b n k : ℕ) : (comparisonConstant b n k : ℝ) =
    100 * b * n * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) * (prodGe1 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [comparisonConstantEqMatrix]; push_cast; ring

theorem powEq_546 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem powEq_1165 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

/-- 以 (oneLeOneLeOneLe2 b k : ℝ) * minMax_2 b k 为上界。 -/
theorem oneLeMinMax (hC : MaxMinMaxCond) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (oneLeOneLeOneLe2 b k : ℝ) * minMax_2 b k := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hValueEqZero_15 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := powEq_897 b k
  have hE0 : 0 < (oneLeOneLeOneLe2 b k : ℝ) := by rw [hE]; positivity
  generalize hExpSymNonneg : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have hC0Aux : 0 ≤ C := hc0.trans hc1
  have hk0Aux : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg hC0Aux hk0Aux) hk0Aux]
  have h1 : 100 * ((b:ℝ) + 1) ≤ oneLeOneLeOneLe2 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (maxAux_15 b * k + 1) ≤ oneLeOneLeOneLe2 b k := by
    rw [hE]
    calc (k:ℝ) * (maxAux_15 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (maxAux_15 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 hk0Aux])
  have heq : minMax_2 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (maxAux_15 b * k + 1))) := rfl
  have hminAux : 1 / (oneLeOneLeOneLe2 b k : ℝ) ≤ minMax_2 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hE0]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ hE0] at hminAux; linarith

/-- 利用单调性证明 20 ≤ maxSqrt b n e 等条件。 -/
theorem maxSqrtBound {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (hOneLeMul_5 : 1 ≤ E * e) :
    20 ≤ maxSqrt b n e ∧ maxSqrt b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (maxSqrt b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hDivLeIffEq_4 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have diffExp : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hLogNonneg : 0 ≤ Real.log (1 / e) := Real.log_nonneg hie
  have hLogEq_5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hLogEqLogNonneg_84 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : maxSqrt b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have hExpEqIdeal : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  -- 用 L 代表上式，随后只需处理这个新变量。
  generalize hAddLeL : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA hExpEqIdeal
  have hL0Aux : 0 ≤ L := by
    rw [← hAddLeL]; exact add_nonneg (mul_nonneg (by positivity) hLogNonneg) (mul_nonneg (by positivity) hLogEqLogNonneg_84)
  have logDiscr_23 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left diffExp (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left hLogEq_5 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← hAddLeL]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have hDvdEq : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have hm2Aux : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt hL0Aux]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : maxSqrt b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2Aux (by positivity)
    calc Real.exp (maxSqrt b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExpEqIdeal _

/-- 清除分母后证明乘方的比较关系。 -/
theorem oneLePow_12 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * maxMaxSqrt b n e := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [maxMaxSqrt, expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hA0Aux : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Aux : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Aux : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ hA0Aux]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := powEq_1165 _ _ _ _ b

/-- 清除分母后证明乘方的比较关系。 -/
theorem powBoundAux_1019 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [expMaxSqrt, maxSqrtExp]
  -- 用 A 代表上式，随后只需处理这个新变量。
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hZ0 : 0 < Z := by rw [← hCenterEqTop]; exact Real.exp_pos _
  have hA0Aux : 0 < A := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Aux : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Aux : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    powEq_546 _ _ _ _ _ b
  have key2Impl : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, key2Impl]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMul_5) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hA0Aux]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ finiteIndexAux_16)) (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  rw [div_le_iff₀ hD]
  have hbnImpl : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hbnImpl
  linarith

end LeMinDivDivTheory

set_option maxHeartbeats 1000000 in
open LeMinDivDivTheory in
/-- 逐步推得条件 ArithConstantFamilyCond_12。 -/
theorem oneLeMulOfOneLeOfOneLe_4 : ArithConstantFamilyCond_12 := by
  intro hC b n k hb hn hk
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hOneLeMul_5 := oneLeMinMax hC hb hk
  -- 用 E 代表上式，随后只需处理这个新变量。
  generalize natural39 : (oneLeOneLeOneLe2 b k : ℝ) = E at hOneLeMul_5
  have hE0 : (0:ℝ) ≤ E := by rw [← natural39]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg hE0 (sub_nonneg.2 he1)]
  obtain ⟨hMaxSqrtBound, hMaxSqrtLeAb, hMvPolyNeMulNeZero_2⟩ := maxSqrtBound hb hn he0 he1 hOneLeMul_5
  have hCompAux_11 := addEq_660 b n k
  have hHc := powEq_845 b n k
  have hLocGt := powEq_1099 b n k
  have hF := comparisonConstantEqPow b n k
  rw [natural39] at hCompAux_11 hHc hLocGt hF
  rw [← hCompAux_11] at hMaxSqrtLeAb
  rw [← hHc] at hMvPolyNeMulNeZero_2
  generalize (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = Ab at hMaxSqrtLeAb hCompAux_11 hLocGt hF
  generalize (oneLeOneLeOneLe3 b n k : ℝ) = H at hMvPolyNeMulNeZero_2 hHc hLocGt
  generalize (prodGe1 b n k : ℝ) = Y at hLocGt hF
  generalize (comparisonConstant b n k : ℝ) = F at hF ⊢
  generalize he : minMax_2 b k = e at *
  have hA0Aux : 0 < maxSqrt b n e := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (maxSqrt b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans hMvPolyNeMulNeZero_2
  have hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2) := by
    have h0 : Real.exp (maxSqrt b n e ^ 2 / 2) * Real.exp (-(maxSqrt b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show maxSqrt b n e ^ 2 / 2 + -(maxSqrt b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hMvPolyNeMulNeZero_2 (Real.exp_pos _).le
  have hvAux := oneLePow_12 hb hn he0 hOneLeMul_5 hMaxSqrtBound hMaxSqrtLeAb hHZ
  have hx := powBoundAux_1019 hb hn he0 hOneLeMul_5 hE hH hMaxSqrtBound hMaxSqrtLeAb hHZ
  rw [← hLocGt] at hvAux hx
  have hY : 1 ≤ Y := by
    rw [hLocGt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) finiteIndexAux_16)
      (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  have hYbEqLam : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hSubringBound_6 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have hbnImpl : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le finiteIndexAux_16 hnR
  have hE2Aux : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hMap_3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hM0Aux : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hSubringBound_6)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hE2Aux) hSubringBound_6)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hOneLeMulOfOneLeOfOneLe_6) hYbEqLam)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hbnImpl hSubringBound_6)
  have varsX_2 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hOneLeMulOfOneLeOfOneLe_6)
  have hMaxSqrtEqLeDivIff : 1 ≤ Ab / maxSqrt b n e := by rw [le_div_iff₀ hA0Aux]; linarith
  have onePoint_30 : e / maxSqrt b n e ≤ 1 := by rw [div_le_iff₀ hA0Aux]; linarith
  have real32 : 0 ≤ e / maxSqrt b n e := by positivity
  have hMaxSqrtEqMulLeOfLeOneLeft : e * (e / maxSqrt b n e) ≤ 1 := (mul_le_of_le_one_left real32 he1).trans onePoint_30
  have hMaxSqrtEq_2 : 0 ≤ e * (e / maxSqrt b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / maxSqrt b n e) * (E * e) := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff hOneLeMul_5
      _ = Ab * E * (e / maxSqrt b n e) := by ring
      _ ≤ F * (e / maxSqrt b n e) := mul_le_mul_of_nonneg_right (by linarith) real32
  · have hv0Aux : 0 ≤ maxMaxSqrt b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * maxMaxSqrt b n e :=   hvAux
      _ = (2 * Y ^ b) * (maxMaxSqrt b n e /    2) := by ring
      _ ≤ F * (maxMaxSqrt b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : maxMaxSqrt_2 b n e = max 3 (8 / (e * (e * (e / maxSqrt b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h8Aux := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff (one_le_pow₀ (n := 3) hOneLeMul_5)
      calc (8:ℝ) ≤ 8 * ((Ab / maxSqrt b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / maxSqrt b n e))) := by ring
        _ ≤ F * (e * (e * (e / maxSqrt b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : maxMaxSqrt_3 b n e = max 2 (|maxSqrt_2 b n e + e * (e / maxSqrt b n e)| + 2) := rfl
      have hr : maxSqrt_2 b n e = max (5 * maxSqrtExp b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)))) := rfl
      have hMaxEq_18 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [hMaxEq_18]))
          _ = _ := Real.sqrt_sq (by linarith)
      have hnuImpl : maxSqrtExp b n e ≤ 1 := by unfold maxSqrtExp; exact onePoint_30
      have kAux : 0 ≤ maxSqrt_2 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : maxSqrt_2 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg kAux hMaxSqrtEq_2)]
      linarith

end Arithmetic.E.ConstantFamily
end
end

/- P.M26400 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace UnpairedMulOneDivCancelTheory

theorem oneLePow_17 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := oneLePow_17 a ha n
    nlinarith

theorem powBoundAux_1589 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := oneLePow_17 _ (by linarith) c
  nlinarith

theorem maxNonneg_7 (b : ℕ) : 0 ≤ maxAux_15 b := by
  have h : 0 ≤ maxAux_30 b (coeffEqF b) := by unfold maxAux_30 isAdicIdeal2 cVImpl; positivity
  unfold maxAux_15
  have := le_max_right (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
  linarith

/-- 给出 maxAux_15 b 的上界。 -/
theorem maxLePow_25 (b : ℕ) (hb : 1 ≤ b) : maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := powBoundAux_1589 b hb
  have hc0 : |coeffEqF b| = 65 * (b : ℝ) + 5 := by
    unfold coeffEqF
    rw [abs_of_nonneg (by positivity)]
    ring
  have hB2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right hB2 (by linarith)
  have pairIdentity : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3A : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : maxAux_30 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_30, isAdicIdeal2, cVImpl, hc0]; nlinarith
  have indepAux_40 : maxAux_28 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_28, maxAux_30, maxAux_45, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hLogBd47 : maxAux_22 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_22, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have loc62 : maxAux_37 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_37, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLogBd47 loc62) indepAux_40) hT
  unfold maxAux_15
  nlinarith

/-- 逐步推得 0 < minMax_2 b k 等条件。 -/
theorem minMaxPos (b k : ℕ) (hk : 1 ≤ k) : 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧ maxAux_15 b * k * minMax_2 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := maxNonneg_7 b
  have hTotalLePow : 0 ≤ maxAux_15 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < maxAux_15 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < minMax_2 b k := by unfold minMax_2; exact lt_min one_pos (lt_min h1 h2)
  have e1 : minMax_2 b k ≤ 1 := by unfold minMax_2; exact min_le_left _ _
  have e2 : minMax_2 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3A : minMax_2 b k ≤ (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left e3A hTotalLePow
    have h4 : maxAux_15 b * k * ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def mat52 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def matrixAux_63 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * mat52 b k + 2 * b)
def computableGt_20 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * mat52 b k ^ (b + 2)) ^ (8 * n ^ 2)
def computableGtMatrix (b n k : ℕ) : ℕ := 7 * n * computableGt_20 b n k * b * mat52 b k ^ 3 * matrixAux_63 b n k ^ 2

theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * mat52 b k ^ 3 * matrixAux_63 b n k * computableGtMatrix b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbbImpl : b ≤ b') (hnn : n ≤ n') (hkkImpl : k ≤ k')
include hb hk in
theorem matrixPos_14 : 0 < mat52 b k := by
  unfold mat52
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbbImpl hkkImpl in
theorem matrixBound_254 : mat52 b k ≤ mat52 b' k' := by
  unfold mat52
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbbImpl
  gcongr
include hb hk hbbImpl hnn hkkImpl in
theorem matrixBound_232 : matrixAux_63 b n k ≤ matrixAux_63 b' n' k' := by
  unfold matrixAux_63
  have := matrixBound_254 hb hbbImpl hkkImpl
  gcongr
include hb hn hk in
theorem matrixPos_15 : 0 < matrixAux_63 b n k := by
  unfold matrixAux_63
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem computableGtPos : 0 < computableGt_20 b n k := by
  unfold computableGt_20
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) _
include hb hk hbbImpl hnn hkkImpl in
theorem computableGtBound_2 : computableGt_20 b n k ≤ computableGt_20 b' n' k' := by
  unfold computableGt_20
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : mat52 b k ^ (b + 2) ≤ mat52 b' k' ^ (b' + 2) := pm (matrixPos_14 hb hk) (matrixBound_254 hb hbbImpl hkkImpl) (by omega)
  have h3 : 3 ^ (25 + b) * mat52 b k ^ (b + 2) ≤ 3 ^ (25 + b') * mat52 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) h3 h4
include hb hn hk in
theorem valuePos_172 : 0 < computableGtMatrix b n k := by
  unfold computableGtMatrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (computableGtPos hb hk)) (by omega)) (pow_pos (matrixPos_14 hb hk) _)) (pow_pos (matrixPos_15 hb hn hk) _)
include hb hn hk hbbImpl hnn hkkImpl in
theorem unfoldMatrixBoundLe : computableGtMatrix b n k ≤ computableGtMatrix b' n' k' := by
  unfold computableGtMatrix
  have h1 := computableGtBound_2 (n := n) (n' := n') hb hk hbbImpl hnn hkkImpl
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  gcongr
include hb hn hk hbbImpl hnn hkkImpl in
theorem comparisonConstantBound : comparisonConstant b n k ≤ comparisonConstant b' n' k' := by
  rw [comparisonConstantEqMatrix, comparisonConstantEqMatrix]
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  have h4 : computableGtMatrix b n k ^ (2 * b) ≤ computableGtMatrix b' n' k' ^ (2 * b') :=
    pm (valuePos_172 hb hn hk) (unfoldMatrixBoundLe hb hn hk hbbImpl hnn hkkImpl) (by omega)
  gcongr
end mono

theorem comparisonConstantEq (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant b n k = 100 := by
  rw [comparisonConstantEqMatrix]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, mat52]

theorem coeffEq {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computableGtC (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end UnpairedMulOneDivCancelTheory

open UnpairedMulOneDivCancelTheory in
theorem maxNonneg : MaxMinMaxCond :=
  ⟨fun b hb => ⟨maxNonneg_7 b, maxLePow_25 b hb⟩, fun b k hk => minMaxPos b k hk⟩

open UnpairedMulOneDivCancelTheory in
theorem leAddLeftPosOfNeZero : ComparisonConstantComputable := by
  intro b b' n n' k k' hbbImpl hnn hkkImpl
  by_cases h : b * n * k = 0
  · rw [comparisonConstantEq b n k h, comparisonConstantEqMatrix]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonConstantBound hb hn hk hbbImpl hnn hkkImpl

open UnpairedMulOneDivCancelTheory in
/-- 逐点验证条件 ComputableComparisonConstant。 -/
theorem ncardCard_2 : ComputableComparisonConstant := by
  have hidAux : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computableGtPow hidAux (computableGtC 2)
  have hE : Computable fun k : ℕ => mat52 (k ^ 2) k := by
    have h := coeffMemW (coeffMemW (coeffMemW (computableGtC 100) (coeffEq hb (computableGtC 1))) hidAux)
      (coeffEq (coeffMemW (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow hb (computableGtC 2))) (computableGtPow (coeffMemW (computableGtC 2) hb) hb)) hidAux) (computableGtC 1))
    exact h
  have hA : Computable fun k : ℕ => matrixAux_63 (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (computableGtC 4) hidAux) (coeffEq (coeffEq (computableGtC 5) (coeffMemW (coeffEq hb (computableGtC 2)) hE)) (coeffMemW (computableGtC 2) hb))
    exact h
  have hH : Computable fun k : ℕ => computableGt_20 (k ^ 2) k k := by
    have h := computableGtPow (coeffMemW (computableGtPow (computableGtC 3) (coeffEq (computableGtC 25) hb)) (computableGtPow hE (coeffEq hb (computableGtC 2))))
      (coeffMemW (computableGtC 8) (computableGtPow hidAux (computableGtC 2)))
    exact h
  have hY : Computable fun k : ℕ => computableGtMatrix (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 7) hidAux) hH) hb) (computableGtPow hE (computableGtC 3))) (computableGtPow hA (computableGtC 2))
    exact h
  have h := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
    (computableGtC 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
      (computableGtPow hY (coeffMemW (computableGtC 2) hb))) (computableGtC 100)
    exact h2
  have heq : comparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonConstantEqMatrix (k ^ 2) k k
  unfold ComputableComparisonConstant
  rw [heq]
  exact h'

end Arithmetic.E.ConstantFamily
end
end

/- P.M83432 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open Arithmetic.G
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 atTopAux_4 depSurj saMvP2)

theorem addLePow_80 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}

theorem existsDep_2 (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩

variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)

theorem arithmeticGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (Arithmetic.G.depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depE7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PPM.WCP.natEqPoly p dep _ P.N _ = PPM.WCP.natEqPoly p dep _ P.N _
    rw [hB.depE15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime

/-- 逐步推得条件 DepCond_14。 -/
theorem depCond_3 : DepCond_14 := by
  intro hB ι _ _ dep n k hNeA hDepPos_3 algebraMapAux_179 C ε hε hC hzeroDep_2 hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvAux par
  have hne' : Nonempty (InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  set b : ℝ := (Fintype.card (PPM.WCP.inrE dep) : ℝ) with hb
  have hAddEq_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ σ E V y ex valE2 hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PPM.ValMvP ζ (σ ^ 2) := ex
  have lt : ∀ β : PPM.WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex'.blocks (fIff dep) E lt valE2
  let d : CardSubMemH ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := existsDep_2 d ok hCutEqMin hp2
  let S := Arithmetic.G.depAux_50 d ok hCutEqMin h
  have analyticAtA : relDep ⟨A, ε, hA, hε⟩ ζ E σ = S.X.analyticAtA S.P :=
    congrArg₂ RLat.rel (hB.dep25 d hne' InrGtCond) (hB.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (PPM.WittGeo.coeffCond _ P.N))) ≤
      S.X.analyticAtA S.P - P.r * volume.real (PPM.WittGeo.coeffCond _ P.N) at opTgt
    nlinarith
  · have pr := arithmeticGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, hε⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := hzeroDep_2 S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, hε⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hFinrankEqBy_2

end Arithmetic.E.ConstantFamily
end
end

/- P.M34259 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumField

namespace OneMonomZeroTheory
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mulEqEval {L : Type} (v : inrE fun _ : L => m + 1) : natBd p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natBd]
  field_simp
  ring

theorem inlInrEqDep_2 (a : ProjH fun _ : ArithCarrier ι φ s => m + 1) :
    idlEqP p (inlInr_3 (m + 1) k τ) a * (p : ℝ) ^ m = dep3 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP, dep3]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, dep3, dep3, dep3, map_add, Nat.cast_add]
  | single v c =>
    have e : inlInr_3 (m + 1) k τ v.1.1 = inlInr_14 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [inlInr_3, inlInr_14]
    rw [SigDep.finsuppEqMul, dep3, Finsupp.weight_single, mul_assoc, mul_assoc, mulEqEval, e,
        smul_eq_mul]
    push_cast
    rfl

theorem addIffInlInr {N : ℕ} {F : psIdl K fun _ : ArithCarrier ι φ s => m + 1} :
    F ∈ submodAux_141 p K (m + 1) k τ N ↔ F ∈ smDep p _ K (inlInr_3 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show dep3 p (m + 1) k τ a ≤ N ↔ idlEqP p _ a ≤ _
  rw [le_div_iff₀ hp, inlInrEqDep_2, Nat.cast_le]

/-- 分情况证明左端元素属于 submodAux_141 p K (m + 1) k τ N。 -/
theorem succPosMemAdd {N : ℕ} {T : psIdl K fun _ : ArithCarrier ι φ s => m + 1} (h : T ∈ submodAux_111 p K (m + 1) k τ N) :
    pNeTotalDegree K (m + 1) m.succ_pos T ∈ submodAux_141 p K (m + 1) k τ N := by
  classical
  have key := (WVD.mvP14 K fun v : inrE (fun _ : ArithCarrier ι φ s => m + 1) =>
      ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvPEqMap2 (WVD.mvPMem _)
    (fun v => ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [pNeTotalDegree, aeval_X]
      split_ifs
      · exact WVD.monotoneMvP _ (Int.natCast_nonneg _) (WVD.MulSubgroups.one _)
      · exact WVD.mvPMem2 _ v)
    fun a ha => by rw [WVD.finsupp2]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) T = pNeTotalDegree K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WVD.mvPIffSupp.1 (e ▸ key) a ha
  rw [WVD.finsupp2] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def detNeZMod (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem aevalEqMemMul {x : ℝ} {B : psIdl K fun _ : κ => m + 1} (h : B ∈ smDep3 p _ K 1 1 ⊓ smDep p _ K 1 x) :
    ev K _ (fun i => aevalId p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * aevalId p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      smDep3 p _ K (valLtOne2 (detNeZMod κ)) 1 ⊓ smDep p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨ContainsSpecialLinearNumField.tensorProductMemAdjoin _ fun a ha => ?_, SigDep.depMemDep (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WVD.AnalyticAtH (dep10 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (detNeZMod κ)
        (0 : Pt p _ K))
        (if y ∈ detNeZMod κ then -1 else 0) m (aevalId p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := depMem9 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (detNeZMod κ)
          (0 : Pt p _ K) y
        (Nat.lt_succ_self m)
      simpa [Pt.map] using this
    have h1 := SigDep.depMemSubmodDep_5 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).ofeqA (by simp [detNeZMod])) a
    rw [depEqHom, AlgHom.id_apply] at h1
    exact depIffSupp3.2 fun b hb => (depIffSupp3.1 h.1 a ha).trans (depIffSupp3.1 h1 b hb)
  · exact ((depMem3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (depMem3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).ofeqA
          (by simp)

/-- 构造满足维特向量条件的 N。 -/
theorem evalEqEval {b : Pt p κ (psIdl K fun _ : ArithCarrier ι φ s => m + 1)}
    {r : Pt p (ArithCarrier_3 κ φ s) (psIdl K fun _ : ArithCarrier ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ submodAux_141 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : ProjH (fun _ : ArithCarrier ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submodAux_111 p K (m + 1) k τ (e i * p ^ j))
    (a : ProjH fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : psIdl K fun _ : ArithCarrier ι φ s => m + 1) (a' : ProjH fun _ : ArithCarrier_3 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (pNeTotalDegree K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        pNeTotalDegree K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submodAux_111 p K (m + 1) k τ N ∧ idlEqP p 1 a' = idlEqP p (valLtOne2 (detNeZMod κ)) a ∧
      (N : ℝ) ≤ c * idlEqP p 1 a * (p : ℝ) ^ m ∧
      β ∈ smDep p _ K (inlInr_3 (m + 1) k τ) (m * idlEqP p 1 a) ∧ β ∈ smDep p _ K 1 (m * idlEqP p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ArithCarrier ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : psIdl K fun _ : ArithCarrier ι φ s => m + 1) ∈ smDep p _ K ω x :=
    fun ω x hx => depBound_3 hx (by simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : ArithCarrier_3 κ φ s => m + 1) r (monomial 0 1) ∈ submodAux_111 p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : ProjH fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  -- 对 hm 作归纳，分别处理初始情形与归纳步骤。
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [idlEqP], by simp [idlEqP], one _ (by simp [idlEqP]),
              one _ (by simp [idlEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3A, f4, f5, pairEq_2⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvAux, rfl⟩ := suppEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvAux))
    · rw [mLeAdd, mLeAdd, e3A, f3A]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulDep e6 pairEq_2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := mulEqEval (p := p) v
    have h0 := (valPos16 (p := p) v).le
    simp only [SigDep.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : psIdl K fun _ : κ ⊕ κ => m + 1) = X v from rfl, depEqCoeff]
    generalize hvAux : natBd p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffInlInr.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [idlEqP, valLtOne2, detNeZMod],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupp.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupp.1 h1 z hz)⟩
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : inrE fun _ : ArithCarrier_3 κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar : ev K (fun _ : ArithCarrier_3 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : psIdl K fun _ : ArithCarrier_3 κ φ s => m + 1) = X w from rfl,
            depEqCoeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDep.finsuppEqMul, ← hvAux]
        simp [valLtOne2, detNeZMod, natBd, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end OneMonomZeroTheory
open OneMonomZeroTheory

end Arithmetic.E.ConstStmt

end

end

noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial WVD

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def depAevalIff (N : ℤ) : Set (ProjH (fun _ : ArithCarrier ι φ s => n)) :=
  {a | (dep3 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2}

/-- 给出 restrictSupportToAddSubgroup 的逐点定义。 -/
def restrictSupportToAddSubgroup : MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F N := (restrictSupport K (depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, ite_eq_right (Ne.symm h)])
    subst h0
    refine ⟨by simp [dep3], fun v hvAux => absurd rfl hvAux⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := suppEqAdd hc
    obtain ⟨hd1Aux, hd2Impl⟩ := ha hd
    obtain ⟨he1, he2Impl⟩ := hb he
    refine ⟨?_, fun v hvAux => ?_⟩
    · have : dep3 p n k τ (d + e) = dep3 p n k τ d + dep3 p n k τ e := by
        unfold dep3; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hd1Aux he1
    · rw [Finsupp.add_apply] at hvAux
      by_cases h : d v = 0
      · exact he2Impl v (by rw [h, zero_add] at hvAux; exact hvAux)
      · exact hd2Impl v h

variable {p K n k τ}

theorem supportIff_6 {N : ℤ} {x : psIdl K (fun _ : ArithCarrier ι φ s => n)} :
    x ∈ (restrictSupportToAddSubgroup p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem monotoneAux_49 : Monotone (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supportIff_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem wittVectorMapIntCast (m : ℕ) (c : ℤ) :
    AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) := by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) = coeffEqSupp p ℤ _ (c : WittVector p ℤ) := by
    rw [WVD.coeffEqSupp, map_intCast]
  classical
  rw [e]
  refine AnalyticAtH.coeffEqSupp (fun d => ?_) _
  rw [supportIff_6]
  intro a ha
  have hC : algebraMap ℤ (psIdl K (fun _ : ArithCarrier ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, ite_eq_right (Ne.symm h)])
  subst h0
  exact ⟨by simp [dep3], fun v hvAux => absurd rfl hvAux⟩

/-- 用反证法证明AnalyticAtH的等式。 -/
theorem wittVectorWittVector_3 (m : ℕ) : AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (wittVector_26 p K n) := by
  classical
  intro j _
  rw [wittVector_26, WittVector.coeff_mk]
  split_ifs with h
  · rw [supportIff_6]
    intro a ha
    have ha' : Finsupp.single (⟨(evalIff5, j), h.2⟩ : inrE (fun _ : ArithCarrier ι φ s => n)) 1 = a := by
      by_contra hNeA
      exact (mem_support_iff.1 ha) (by erw [coeff_X, ite_eq_right hNeA])
    subst ha'
    refine ⟨?_, fun v hvAux => ?_⟩
    · unfold dep3
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [inlInr_14, evalIff5]
    · erw [Finsupp.single_apply] at hvAux
      split_ifs at hvAux with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hvAux
  · exact zero_mem _

theorem wittVectorUnfold_2 (m kkA : ℕ) :
    AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittVector_5 p K n kkA) := by
  unfold wittVector_5
  refine AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hpowA := ((wittVectorWittVector_3 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    monotoneAux_49 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((wittVectorMapIntCast m _).mul hpowA).ofeqA (zero_add _)

end

/-- 改写后证明条件 PrimeWittVectorCond_5。 -/
theorem leRflSupportIff : PrimeWittVectorCond_5 := by
  intro ι φ _ _ n s k τ p _ K _ kkA j hj
  have h := wittVectorUnfold_2 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j kkA j le_rfl
  rw [supportIff_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold submodAux_141
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show dep3 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end Arithmetic.E.ConstStmt

end

noncomputable section
namespace Arithmetic.E.ConstStmt
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def arithmeticAux_79 (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem isWeightedHomog_11 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem isWeightedHomogMemRange {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomog_11 p w (f i) e i n hi' (hf i hi')

theorem isWeightedHomogEqPow (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticAux_79 p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := isWeightedHomogMemRange p (arithmeticAux_79 p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (arithmeticAux_79 p b) (c, i) using 1
      simp only [arithmeticAux_79]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

/-- 用归纳法证明关于维特向量的断言。 -/
theorem isWeightedHomogWittVector (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticAux_79 p b) (WittVector.wittMul p n) (p ^ n) := by
  -- 对 n 作归纳，分别处理初始情形与归纳步骤。
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hprop : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hprop
  have hA := isWeightedHomogEqPow p b 0 n
  have hB := isWeightedHomogEqPow p b 1 n
  have hAB : IsWeightedHomogeneous (arithmeticAux_79 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (arithmeticAux_79 p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomog_11 p (arithmeticAux_79 p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (arithmeticAux_79 p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← hprop]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

/-- 用反证法证明条件 PrimeWittVectorCond_7。 -/
theorem hsuppWittVector_2 : PrimeWittVectorCond_7 := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have hvAux : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars_iff_mem_support x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j hvAux
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := isWeightedHomogWittVector p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • arithmeticAux_79 p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [arithmeticAux_79, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end Arithmetic.E.ConstStmt

end
end

/- P.M99771 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)

theorem totAux (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) : DepMaxCond := by
  have polyMvP3 : VolumeRealCond := h1
  have caA : DepVolumeCond := h3 polyMvP3
  have cl : DepPtsCond := h4 polyMvP3
  have la : DepElimInrCond := h5 polyMvP3
  have cn : DepGeneralPositionCond := h6Aux la
  have tot : DepDepCondCond_4 := h7 caA
  have basAux : DepDepCondCond_7 := h8Aux cl
  have existsAlgIndepOnInjective : DepMaxCond_2 := h9Aux tot basAux
  have lt : DepDepCondCond_2 := h10Aux existsAlgIndepOnInjective la cn
  have lc : DepDepCondCond_3 := h11Aux existsAlgIndepOnInjective tot cn
  have gen : DepDepCondCond_6 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @existsAlgIndepOnInjective @tot dep

/-- 逐步推得条件 Arithmetic.E.ComputableMonotoneCond_3。 -/
theorem arithmeticAux_351 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (dep132 : ComparisonConstantComputable) (memComplSingletonIff_4 : ComputableComparisonConstant) : Arithmetic.E.ComputableMonotoneCond_3 := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  refine ⟨comparisonConstantDiagonal, memComplSingletonIff_4, fun a c hac => dep132 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
  intro ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast dep132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.E.ConstantFamily
end
end

/- P.M19622 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)

/-- 逐步推得关于DepCardCond_2的断言。 -/
theorem arithmeticComparisonConstant_2 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10)
    (h6Aux : ArithConstantFamilyCond_6) (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Aux : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (dep132 : ComparisonConstantComputable) : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonal := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  intro ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonal k := by
    exact_mod_cast dep132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonal k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.E.ConstantFamily
end
end

/- P.M99170 -/
section
namespace Arithmetic.E.ConstantFamily

theorem arithmeticComparisonConstant : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonal :=
  arithmeticComparisonConstant_2 G.depDepE unfoldAddMul depGeneralPosition evalBoundDep evalBoundDep_2 evalBoundDep_3 cardBoundDep depCount_2 depCount totDep depWide depSubmod_3 depMax cardMulNonneg
    depCond_3 maxNonneg oneLeMulOfOneLeOfOneLe_4 leAddLeftPosOfNeZero

end Arithmetic.E.ConstantFamily
end

/- P.M62678 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier evalIff5 zilberHeights inlInr_3 inlInr_14 supportMonom_2 aevalEqInl_3 submodAux_111 PrimeSubmodCond PrimeRestrictSupportCond)

def PrimeSubfieldCond_25 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)), F ∈ submodAux_111 p (ResGeo.PFC p) n k τ N →
  ∀ (x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p) (c : ResGeo.PFC p),
    ev (ResGeo.PFC p) _ (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) F =
        c ^ N * ev (ResGeo.PFC p) _ x F

def PrimeSubfieldCond_21 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)) (x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p),
      (x evalIff5).coeff 0 = 1 →
    ev (ResGeo.PFC p) _ x (supportMonom_2 p (ResGeo.PFC p) n k hn τ E F) = ev (ResGeo.PFC p) _ x F

def PrimeSubfieldCond_26 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : psIdl (ResGeo.PFC p) (fun _ : ι => n)) (x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p) (v : WittVectorSubfieldCarrier p), 0 < n →
    (x evalIff5).coeff 0 = 1 → v * x evalIff5 = 1 →
    ev (ResGeo.PFC p) _ x (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P) =
      ev (ResGeo.PFC p) _ (fun l => v ^ zilberHeights n k τ l * x (Sum.inl l)) P

def PrimeSubfieldCond_27 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : psIdl (ResGeo.PFC p) (fun _ : ι => n)),
  aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) E →
  ∀ (m : WittVectorSubfieldCarrier p) (z' : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p), m * z' evalIff5 = 1 →
    ev (ResGeo.PFC p) _ z' (supportMonom_2 p (ResGeo.PFC p) n k hn τ E
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P)) = 0 →
    ev (ResGeo.PFC p) _ (fun l => m ^ zilberHeights n k τ l * z' (Sum.inl l)) P = 0

def ArithAllDegreesFormCond_14 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → PrimeSubfieldCond_25 → PrimeSubfieldCond_21 → PrimeSubfieldCond_26 → PrimeSubfieldCond_27

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA mvPolySupport zilberHeights trEqMul mvPolySupport_2 subgroupAux_14 inlSubgroup inrAevalIff_2 inlInr_3 supportMonom_2 aevalEqInl_3 submodAux_111 PrimeSubmodCond PrimeRestrictSupportCond PrimeWittVectorCond_5
  PrimeWittVectorCond_7 arithmeticAux_15
  arithmeticAux_29 wittVector_5 inrInl_8 pNeTotalDegree inrInl_9)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def evalWittVector_2 (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)
def subfieldAux_41 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → psIdl (ResGeo.PFC p) fun _ : ι => n :=
  fun j _ => grpOver p _ _ (X (u j)) ^ g j
end

def TotalDegreeSupportCond_2 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def PrimeMvPolyCond_54 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    TotalDegreeSupportCond_2 n k τ ρ E →
  ∀ i < s, ∀ P ∈ ConstTuple.submodSubfield_8 p n k (evalWittVector_2 p n ρ) τ γ (subfieldAux_41 p n u g) i,
    aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P ∈ smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ)
        (arithmeticAux_15 n k γ i) ∧
    supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_15 n k γ i)
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P) ∈
      null p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ)
        (subfieldAux_41 p n (arithmeticAllDegreesForm_6 s) g) (i + 1)

def PrimeMvPolyCond_24 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ).toRingHom
      (evalWittVector_2 p n ρ i)).coeff j =
    (wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n (E i) *
      eval₂ (WittVector.map C) (inrInl_8 p (ResGeo.PFC p) n)
          (mvPolyAux_76 (s := s) (zilberHeights n k τ) (E i) (ρ i))).coeff j ∧
  pNeTotalDegree (ResGeo.PFC p) n hn ((evalWittVector_2 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (inrInl_8 p (ResGeo.PFC p) n)
        (mvPolyAux_76 (s := s) (zilberHeights n k τ) (E i) (ρ i))).coeff j

def PrimeMvPolyCond_25 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (zilberHeights n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (evalWittVector_2 p n (relativeLogHeight (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ submodAux_111 p (ResGeo.PFC p) n k τ
      (E i * p ^ j)

def PrimeMvPolyCond_53 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → TotalDegreeSupportCond_2 n k τ ρ E →
  ∀ c ∈ sm15 p (ResGeo.PFC p) n k (evalWittVector_2 p n ρ), ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (c * A) ∈ smDep p _ (ResGeo.PFC p)
        (inlInr_3 n k τ) (arithmeticAux_29 n k) ∧
    supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k)
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (c * A)) ∈
      sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) * smDep p _ (ResGeo.PFC p) 1
          (2 * (arithmeticAux_29 n k : ℝ))

def ArithAllDegreesFormCond_57 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → PrimeWittVectorCond_5 → PrimeWittVectorCond_7 → PrimeMvPolyCond_24 → PrimeMvPolyCond_25 →
    PrimeMvPolyCond_53

def PrimeMvPolyCond_21 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ smDep p _ (ResGeo.PFC p) 1 k,
    aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (subfieldAux_41 p n u g j () * A) ∈
      smDep p _ (ResGeo.PFC p) (inlInr_3 n k τ) (arithmeticAux_29 n k) ∧
    supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_29 n k)
        (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ (subfieldAux_41 p n u g j () * A)) ∈
      (Submodule.span _ {subfieldAux_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g j ()} ⊔
        sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u))) * smDep p _
            (ResGeo.PFC p) 1 (2 * (arithmeticAux_29 n k : ℝ))

def PrimeMvPolyCond_23 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ)
      (j : Fin s),
  ((evalWittVector_2 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n),
    α ∈ smDep p _ _ 1 (2 * (a + G)) ∧ β ∈ smDep p _ _ 1 (2 * (a + G)) ∧ γ ∈ smDep p _ _ 1 (2 * (a + G)) ∧
    1 = inrInl_9 p _ n hn ^ a * α + grpOver p _ _ (X (inrA j () 0)) ^ G * β +
      ((evalWittVector_2 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def ArithAllDegreesFormCond_59 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (zilberHeights n k τ l : ℝ) ≤ mvPolySupport n k * τ l + 1 ∧ zilberHeights n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (mvPolySupport n k : ℝ) * γ i + n * k ≤ arithmeticAux_15 n k γ i ∧ n * k + arithmeticAux_15 n k γ i ≤ arithmeticAux_29 n k ∧
      subgroupAux_14 n k * arithmeticAux_15 n k γ i ≤ inrAevalIff_2 k γ i) ∧
  4 * arithmeticAux_29 n k + 2 * k ≤ trEqMul k

def ArithAllDegreesFormCond_52 : Prop := PrimeSubmodCond → PrimeRestrictSupportCond → PrimeMvPolyCond_53 → PrimeMvPolyCond_21 → PrimeMvPolyCond_23 → ArithAllDegreesFormCond_59 → PrimeMvPolyCond_54

def ArithAllDegreesFormCond_13 : Prop := PrimeMvPolyCond_54 → PrimeSubfieldCond_27 → CardMvPolyCond_4

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open Arithmetic.E.ConstStmt (PrimeSubmodCond PrimeRestrictSupportCond PrimeWittVectorCond_5 PrimeWittVectorCond_7)

theorem hPdimT_2 (hH : PrimeSubmodCond) (hΦ : PrimeRestrictSupportCond) (hB : PrimeWittVectorCond_5) (hW : PrimeWittVectorCond_7) (hRP : PrimeMvPolyCond_24)
    (nhdsAux : PrimeMvPolyCond_25)
    (hRT : ArithAllDegreesFormCond_57) (hPdimT : PrimeMvPolyCond_21) (argumentAux_77 : PrimeMvPolyCond_23) (hN : ArithAllDegreesFormCond_59) (hC : ArithAllDegreesFormCond_52)
    (hSc : PrimeSubfieldCond_25)
    (hOne : PrimeSubfieldCond_21) (argumentAux_22 : PrimeSubfieldCond_26) (hE : ArithAllDegreesFormCond_14) (eReal_11 : ArithAllDegreesFormCond_13) : CardMvPolyCond_4 :=
  eReal_11 (hC hH hΦ (hRT hH hΦ hB hW hRP nhdsAux) hPdimT argumentAux_77 hN) (hE hH hΦ hSc hOne argumentAux_22)

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF

theorem wittVectorIsUnitOfCoeffZeroNeZero_2 : PrimeCoprimeCond_3 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (ResGeo.PFC p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end Arithmetic.AllDegreesForm.IsPoslyHomog

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier inlInr_14 dep3 submodAux_111)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem wittVectorEqInlInr (k : ℕ) (τ : ι → ℝ) (x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p)
    (c : ResGeo.PFC p) (l : ArithCarrier ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l).coeff j =
        c ^ (inlInr_14 n k τ l * p ^ j) * (x l).coeff j := by
  rw [WVD.wittEqCoeff, ← pow_mul]

private theorem subfieldEqDep (k : ℕ) (τ : ι → ℝ) (x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p)
    (c : ResGeo.PFC p)
    (a : ProjH (fun _ : ArithCarrier ι Unit s => n)) (r : ResGeo.PFC p) :
    ev (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ inlInr_14 n k τ l) * x l) (monomial a r) =
      c ^ dep3 p n k τ a * ev (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, wittVectorEqInlInr, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (inlInr_14 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ dep3 p n k τ a := by
    simp only [Arithmetic.E.ConstStmt.dep3, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

/-- 改写后证明条件 PrimeSubfieldCond_25。 -/
theorem hsuppSupport_2 : PrimeSubfieldCond_25 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, dep3 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [subfieldEqDep, hsupp a ha]

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier evalIff5 tendstoAtTop)

private theorem finsuppEqProd_4 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p) (hx : (x evalIff5).coeff 0 = 1) (b : ProjH (fun _ : ArithCarrier ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (tendstoAtTop n hn) e).prod fun (i : inrE (fun _ : ArithCarrier ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : inrE (fun _ : ArithCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := tendstoAtTop n hn) (b := e) (pow_zero ((x evalIff5).coeff 0))
    (h := fun (i : inrE (fun _ : ArithCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

/-- 改写后证明条件 PrimeSubfieldCond_21。 -/
theorem supportMonom_20 : PrimeSubfieldCond_21 := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact finsuppEqProd_4 hn x hx a _

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier evalIff5 zilberHeights wittVector_5 aevalEqInl_3 depEq_18 coeffTruncatedWittVectorGt wittVectorGtToRingHom)

/-- 逐步推得条件 PrimeSubfieldCond_26。 -/
theorem subfieldAevalEq : PrimeSubfieldCond_26 := by
  intro ι s n k τ p _ P x v _ hx hvAux
  rw [show aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P =
      ev (ResGeo.PFC p) (fun _ : ι => n)
          (fun l => aevalId p (fun _ : ArithCarrier ι Unit s => n) (ResGeo.PFC p) (Sum.inl l) *
        wittVector_5 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n (zilberHeights n k τ l)) P from rfl, depEq_18]
  refine coeffTruncatedWittVectorGt (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtToRingHom (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ zilberHeights n k τ l * WittVector.truncate n
      (x evalIff5) ^ zilberHeights n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, hvAux, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ zilberHeights n k τ l := by
    calc b = (WittVector.truncate n v ^ zilberHeights n k τ l * WittVector.truncate n
          (x evalIff5) ^ zilberHeights n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ zilberHeights n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier evalIff5 zilberHeights inlInr_3 inlInr_14 supportMonom_2 BinFm aevalEqInl_3 submodAux_111 tendstoAtTop)

namespace ArithAllDegreesFormCond_14

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

/-- 给出 Arithmetic.E.ConstStmt.dep3 p n k τ a 的上界。 -/
theorem powBoundAux_502 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : ProjH (fun _ : ArithCarrier ι Unit s => n))
    (h : idlEqP p (inlInr_3 n k τ) a ≤ E) : Arithmetic.E.ConstStmt.dep3 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ArithCarrier ι Unit s, inlInr_3 n k τ t = (inlInr_14 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [inlInr_3, inlInr_14]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (Arithmetic.E.ConstStmt.dep3 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * idlEqP p (inlInr_3 (m + 1) k τ) a := by
    simp only [Arithmetic.E.ConstStmt.dep3, idlEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, natBd]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (Arithmetic.E.ConstStmt.dep3 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : Arithmetic.E.ConstStmt.dep3 p (m + 1) k τ a ≤ p ^ m * E)

/-- 借助整数运算证明左端元素属于 submodAux_111 p (ResGeo.PFC p) n k τ N。 -/
theorem subfieldMembership_2 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier ι Unit s => n))
    (hF : ∀ a ∈ F.support, Arithmetic.E.ConstStmt.dep3 p n k τ a ≤ N) :
    BinFm p (ResGeo.PFC p) n k hn τ N F ∈ submodAux_111 p (ResGeo.PFC p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show Arithmetic.E.ConstStmt.dep3 p n k τ _ = N
  have h1 : Arithmetic.E.ConstStmt.dep3 p n k τ (Finsupp.single (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn)
      (N - Arithmetic.E.ConstStmt.dep3 p n k τ a)) =
      N - Arithmetic.E.ConstStmt.dep3 p n k τ a := by
    show Finsupp.weight (fun v : inrE (fun _ : ArithCarrier ι Unit s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show Arithmetic.E.ConstStmt.dep3 p n k τ (a + _) =
      Arithmetic.E.ConstStmt.dep3 p n k τ a + Arithmetic.E.ConstStmt.dep3 p n k τ _ from map_add _ _ _, h1]
  omega

end ArithAllDegreesFormCond_14

open ArithAllDegreesFormCond_14 in
/-- 逐点验证条件 ArithAllDegreesFormCond_14。 -/
theorem sub92 : ArithAllDegreesFormCond_14 := by
  intro _ _ rpowNonneg_2 hEval argumentAux_22 ι s n k hn τ p _ E P hP m z' mulRightAux hzeroA
  set c : ResGeo.PFC p := (z' evalIff5).coeff 0 with hCEqAdd
  have hmcImpl : m.coeff 0 * c = 1 := by
    rw [hCEqAdd, ← WittVector.mul_coeff_zero, mulRightAux, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hmcImpl
    exact zero_ne_one hmcImpl
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : ArithCarrier ι Unit s → WittVectorSubfieldCarrier p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ inlInr_14 n k τ l) * z' l with hx
  have hxt : (x evalIff5).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show inlInr_14 n k τ (evalIff5 : ArithCarrier ι Unit s) = 1 from rfl, pow_one, ← hCEqAdd, inv_mul_cancel₀ hc]
  have hW := subfieldMembership_2 (k := k) hn τ (p ^ (n - 1) * E)
    (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P)
    fun a ha => powBoundAux_502 hn τ E a (((Finsupp.mem_supported (ResGeo.PFC p) _).mp hP) ha)
  have h1 := rpowNonneg_2 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (ResGeo.PFC p) _ z' (BinFm p (ResGeo.PFC p) n k hn τ (p ^ (n - 1) * E)
      (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P)) = 0 := hzeroA
  rw [h0, mul_zero] at h1
  have h2 : ev (ResGeo.PFC p) _ x (aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ P) = 0 := by
    rw [← hEval ι s n k hn τ p E _ x hxt]
    exact h1
  have hvAux : (WittVector.teichmuller p c * m) * x evalIff5 = 1 := by
    simp only [hx]
    rw [show inlInr_14 n k τ (evalIff5 : ArithCarrier ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' evalIff5) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' evalIff5) by
          ring, hcc, mulRightAux, one_mul]
  rw [argumentAux_22 ι s n k τ p P x _ hn hxt hvAux] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (ResGeo.PFC p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show inlInr_14 n k τ (Sum.inl l : ArithCarrier ι Unit s) = zilberHeights n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ zilberHeights n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ zilberHeights n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ zilberHeights n k τ l *
        (m ^ zilberHeights n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end
end

/- P.M18419 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 evalIff5 inrA zilberHeights supportSup hom mvPolyAux_53 subfieldAux_16 subfieldAux_33 subfieldAux_30 inrAevalIff)

namespace PrimeMvPolyCond_21

def elimInr_11 {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : inrE fun _ : κ' => n) : inrE fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem injectiveElimInr_2 {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (elimInr_11 n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [elimInr_11, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem finsupp5 {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : ProjH fun _ : κ' => n) :
    idlEqP p 1 (Finsupp.mapDomain (elimInr_11 n e) a) = idlEqP p 1 a := by
  unfold idlEqP
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

/-- 改写后证明下确界的归属条件。 -/
theorem renameMembership_2 {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : psIdl K fun _ : κ' => n}
    (hF : F ∈ smDep3 p (fun _ : κ' => n) K 1 1 ⊓ smDep p (fun _ : κ' => n) K 1 k) :
    rename (elimInr_11 n e) F ∈ smDep3 p (fun _ : κ => n) K 1 1 ⊓ smDep p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [smDep3, mem_restrictSupport_iff] at h1
  rw [smDep, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [smDep3, mem_restrictSupport_iff, support_rename_of_injective (injectiveElimInr_2 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ idlEqP p 1 _
    rw [finsupp5]
    exact h1 hb
  · rw [smDep, mem_restrictSupport_iff, support_rename_of_injective (injectiveElimInr_2 n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show idlEqP p 1 _ ≤ k
    rw [finsupp5]
    exact h2 hb

theorem renameElimInrLe {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    sm15 p K n k (r ∘ e) ≤ sm15 p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (elimInr_11 n e) F, renameMembership_2 p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem mvPolyInl_4 {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (supportSup w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, supportSup, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem subfieldAux_97 {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ) (x : ArithCarrier_3 Empty Unit s) :
    subfieldAux_16 (s := s) p n k τ (fun i => i.elim) (mvPolyAux_138 u) x =
      evalWittVector_2 p n (relativeLogHeight n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [subfieldAux_16, evalWittVector_2, relativeLogHeight, mvPolyAux_53, mvPolyAux_138, mvPolyInl_4]

theorem subfieldEq_31 {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    subfieldAux_33 p n (mvPolyAux_138 u) (fun j _ => g j) j () = subfieldAux_41 p n u g j () := by
  simp [subfieldAux_33, subfieldAux_41, mvPolyAux_138]

theorem subfieldAux_91 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    subfieldAux_30 (ι := ι) (s := s) p n (fun j _ => g j) j () =
        subfieldAux_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g j () := by
  simp [subfieldAux_30, subfieldAux_41, arithmeticAllDegreesForm_6]

end PrimeMvPolyCond_21

open PrimeMvPolyCond_21 in
/-- 逐点验证条件 PrimeMvPolyCond_21。 -/
theorem leTransArith : PrimeMvPolyCond_21 := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := Arithmetic.E.ConstStmt.transLeCeilLe Arithmetic.E.ConstStmt.exa Arithmetic.E.ConstStmt.castPosOut
    Arithmetic.E.ConstStmt.haveICharP_2 ι Empty Unit n s k hn hnk τ (fun i => i.elim) (mvPolyAux_138 u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [mvPolyAux_138] using hk) hg A hA
  rw [subfieldEq_31] at h1 h2
  rw [subfieldAux_91] at h2
  refine ⟨h1, ?_⟩
  have hr : subfieldAux_16 (s := s) p n k τ (fun i => i.elim) (mvPolyAux_138 u) =
      evalWittVector_2 p n (relativeLogHeight n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (subfieldAux_97 p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := renameElimInrLe p (ResGeo.PFC p) n (Arithmetic.E.ConstStmt.trEqMul k)
      (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
end Arithmetic.AllDegreesForm.IsPoslyHomog
end
end

/- P.M11578 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier evalIff5 zilberHeights trEqMul inrAevalIff_2 inlInr_3 supportMonom_2 aevalEqInl_3 arithmeticAux_15)

namespace ArithAllDegreesFormCond_13

theorem nullBound_4 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end ArithAllDegreesFormCond_13

/-- 用归纳法证明条件 ArithAllDegreesFormCond_13。 -/
theorem hkillKey : ArithAllDegreesFormCond_13 := by
  intro hkill_3 schemeAux_22 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' mulRightAux hkill
  have key : ∀ j ≤ s, ∀ F ∈ submodSubfield_6 p n k ρ u g τ γ j,
      ev (ResGeo.PFC p) (fun _ : ι => n) (fun l => m ^ zilberHeights n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, mvPolyAux_1019⟩ := hkill_3 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact schemeAux_22 ι s n k hn τ p (arithmeticAux_15 n k γ j) b hle m z' mulRightAux
        (hkill _ (ArithAllDegreesFormCond_13.nullBound_4 p _ n (trEqMul k) _ _ _ _ (by omega : j + 1 ≤ s) mvPolyAux_1019))
  exact key s le_rfl

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open Arithmetic.E.ConstStmt (mvPolySupport zilberHeights trEqMul subgroupAux_14 inrAevalIff_2 arithmeticAux_15 arithmeticAux_29 mvPolySupport_3 mvPolySupport_2)

private theorem powEq_204 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold mvPolySupport
  push_cast
  ring

private theorem mulLePow_45 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(mvPolySupport n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [powEq_204]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]

private theorem powBoundAux_432 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : arithmeticAux_15 n k γ i ≤ 3 * k ^ 5 := by
  have hc := mulLePow_45 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold arithmeticAux_15
  linarith

/-- 以 inrAevalIff_2 k γ i 为上界。 -/
private theorem mulBoundAux_116 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hValueNonneg_24 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : subgroupAux_14 n k * (arithmeticAux_15 n k γ i : ℝ) ≤ inrAevalIff_2 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hR0Aux : (0 : ℝ) < (mvPolySupport n k : ℝ) := by rw [powEq_204]; positivity
  have hr0 : (0 : ℝ) ≤ (mvPolySupport n k : ℝ) * γ i := mul_nonneg hR0Aux.le hValueNonneg_24
  have hD1 : (arithmeticAux_15 n k γ i : ℝ) ≤ (mvPolySupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold arithmeticAux_15
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hD2Aux : (arithmeticAux_15 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast powBoundAux_432 hk hn hγ
  have hA : 1 / (mvPolySupport n k : ℝ) * (arithmeticAux_15 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (mvPolySupport n k : ℝ) * (arithmeticAux_15 n k γ i : ℝ)
        ≤ 1 / (mvPolySupport n k : ℝ) * ((mvPolySupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [powEq_204]
          field_simp
  have hB : mvPolySupport_3 k * (arithmeticAux_15 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ mvPolySupport_3 k := by unfold mvPolySupport_3; positivity
    calc mvPolySupport_3 k * (arithmeticAux_15 n k γ i : ℝ) ≤ mvPolySupport_3 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hD2Aux hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold mvPolySupport_3
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * (arithmeticAux_15 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (mvPolySupport_2 k : ℝ) := by unfold mvPolySupport_2; push_cast; positivity
  unfold subgroupAux_14 inrAevalIff_2
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (mvPolySupport_2 k : ℝ) - (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) *
      (arithmeticAux_15 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * (arithmeticAux_15 n k γ i : ℝ)) /
          (mvPolySupport_2 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le

/-- 逐步推得条件 ArithAllDegreesFormCond_59。 -/
theorem unfoldMulNonneg : ArithAllDegreesFormCond_59 := by
  intro ι n s k τ γ g hn hnk hτ hCardLeG_3
  have hk : 1 ≤ k := by omega
  have hk0Aux : 0 < k := by omega
  have e : arithmeticAux_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithmeticAux_29 mvPolySupport; ring
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := hτ l
    have hr0 : (0 : ℝ) ≤ (mvPolySupport n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨(Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold zilberHeights
    apply Nat.ceil_le.2
    rw [powEq_204]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨-, hValueNonneg_24, hγ⟩ := hCardLeG_3 i hi
    refine ⟨?_, ?_, mulBoundAux_116 hk hnk hValueNonneg_24 hγ⟩
    · unfold arithmeticAux_15
      push_cast
      linarith [Nat.le_ceil ((mvPolySupport n k : ℝ) * γ i)]
    · have hc := mulLePow_45 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hk0Aux (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hk0Aux (by norm_num)
      rw [e]
      unfold arithmeticAux_15
      linarith
  · have b1A : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have b2A : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk0Aux (by norm_num)
    have b3A : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hk0Aux (by norm_num)
    rw [e]
    unfold trEqMul
    linarith

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumField
open Arithmetic.E.ConstStmt (ArithCarrier evalIff5 inrA mvPolySupport zilberHeights trEqMul inlSubgroup inrAevalIff_2 inlInr_3 supportMonom_2 aevalEqInl_3 PrimeSubmodCond PrimeRestrictSupportCond arithmeticAux_15 arithmeticAux_29 inrInl_9 nullBound)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem pMemDep_4 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : psIdl K dep} (h₁ : P ∈ smDep p dep K ω₁ a)
    (h₂ : P ∈ smDep p dep K ω₂ b) :
    P ∈ smDep p dep K ω (x * a + y * b) := depIffSupp.2 fun m hm => by
  have e : ∀ m : ProjH dep, idlEqP p (fun l => x * ω₁ l + y * ω₂ l) m =
      x * idlEqP p ω₁ m + y * idlEqP p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [idlEqP]
    | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
    | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (suppLeSumLe h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₂ m hm) hy

private theorem depMembership_15 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : psIdl K dep) ∈ smDep p dep K ω x := by
  refine depBound_3 hx ?_
  simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem powBoundAux_390 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    arithmeticAux_15 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ arithmeticAux_29 n k := by
  have h1 : ⌈(mvPolySupport n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mvPolySupport]
    push_cast
    ring)
  have rkEqSm : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := rkEqSm 4 (by norm_num)
  have h3 := rkEqSm 3 (by norm_num)
  have h4 := rkEqSm 1 (by norm_num)
  have e : arithmeticAux_29 n k = 12 * ((n + 1) * k ^ 5) := by rw [arithmeticAux_29, mvPolySupport]; ring
  have e3A : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [arithmeticAux_15, e, e3A]
  omega

/-- 用归纳法证明条件 ArithAllDegreesFormCond_52。 -/
theorem powNeZeroCastNeZero : ArithAllDegreesFormCond_52 := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn ofNatH _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFlag, cardAux_147, oneLeOneLeOneLe2⟩ := hN ι n s k τ γ g hn ofNatH hτ hγ
  have law := hH ι Unit n s k hn τ p (ResGeo.PFC p)
  have phi := hΦ ι Unit n s k hn τ p (ResGeo.PFC p)
  have rel := hR ι κ n s k hn ofNatH τ u p ρ E hτ hρ
  have mvPIffVal := hP ι κ n s k hn ofNatH τ u g p ρ E hτ
  have finsuppSingle6 := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have hSmNe2 : 4 * (arithmeticAux_29 n k : ℝ) + 2 * k ≤ trEqMul k := by exact_mod_cast oneLeOneLeOneLe2
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have subalgebraAux_4 : (0 : ℝ) ≤ arithmeticAux_29 n k := Nat.cast_nonneg _
  generalize aevalEqInl_3 (s := s) (φ := Unit) p (ResGeo.PFC p) n k τ = Φ at phi rel mvPIffVal ⊢
  have mul : ∀ {a b : ℕ} {F G : psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι Unit s => n},
      F ∈ smDep p _ _ (inlInr_3 n k τ) a →
      G ∈ smDep p _ _ (inlInr_3 n k τ) b → supportMonom_2 p _ n k hn τ (a + b) (F * G) =
          supportMonom_2 p _ n k hn τ a F * supportMonom_2 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [supportMonom_2, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF)
        (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι Unit s => n},
      F ∈ smDep p _ _ 1 d →
      supportMonom_2 p _ n k hn τ a F ∈ smDep p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k,
      Φ A ∈ smDep p _ _ (inlInr_3 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ smDep p _ _ 1 (n * k) :=
          fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (pMemDep_4 (x := ((n + 1) * k ^ 2 : ℕ))
        (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2
                     (hFlag l).2) hA hA)
    refine ⟨depBound_3 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  -- 对 i 作归纳，分别处理初始情形与归纳步骤。
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P hSumMemRange
  obtain ⟨d1, d2, d3⟩ := cardAux_147 i hi
  have hDistGtInl : (n : ℝ) * k + arithmeticAux_15 n k γ i ≤ arithmeticAux_29 n k := by exact_mod_cast d2
  have wt : Φ P ∈ smDep p _ _ (inlInr_3 n k τ) (arithmeticAux_15 n k γ i) := by
    refine depBound_3 ?_ ((phi P).2.2.1 _ _ hSumMemRange.1.1
        (pMemDep_4 (Nat.cast_nonneg (mvPolySupport n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hFlag l).1) hSumMemRange.1.2 hSumMemRange.1.1)).1
    linarith
  have derivationSubmod := depBound_3 hDistGtInl (dg (arithmeticAux_15 n k γ i) (cof P hSumMemRange.1.1).2)
  refine ⟨wt, ?_⟩
  rw [nullEq]
  refine Submodule.mem_sup_right ⟨⟨depBound_3 (by linarith) derivationSubmod, ?_⟩,
      (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : supportMonom_2 p _ n k hn τ (arithmeticAux_15 n k γ i) (Φ P) ∈ smDep p _ _ (inlInr_3 n k τ) (arithmeticAux_15 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * arithmeticAux_15 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ Arithmetic.E.ConstStmt.subgroupAux_14 n k := by unfold Arithmetic.E.ConstStmt.subgroupAux_14 Arithmetic.E.ConstStmt.mvPolySupport_3; positivity
    refine depBound_3 (by linarith) (pMemDep_4 (y := ∑ l, |mvPolyAux_70 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |mvPolyAux_70 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [mvPolyAux_70, inlSubgroup, inlInr_3, Arithmetic.E.ConstStmt.algebraicIndependent_2]; ring)
    · exact le_of_eq (by simp only [mvPolyAux_70, inlSubgroup, inlInr_3, Arithmetic.E.ConstStmt.algebraicIndependent_2]; ring)
    · simpa only [inlInr_3, Arithmetic.E.ConstStmt.algebraicIndependent_2, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {subfieldAux_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g i f} ⊔
    sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) ⊔ null p
        (ResGeo.PFC p) n (trEqMul k)
      (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) (mvPolyAux_70 n k τ u) (inrAevalIff_2 k γ) (subfieldAux_41 p n (arithmeticAllDegreesForm_6 s) g) i :=
          ⟨_, rfl⟩
  have s1 : Submodule.span _ {subfieldAux_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g i f} ⊔
    sm15 p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (ResGeo.PFC p) n (trEqMul k) (evalWittVector_2 p n (relativeLogHeight n k τ E ρ u)) (mvPolyAux_70 n k τ u)
      (inrAevalIff_2 k γ)
    (subfieldAux_41 p n (arithmeticAllDegreesForm_6 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supportMonom_2 p _ n k hn τ (arithmeticAux_29 n k) (Φ X) ∈ S * smDep p _ _ 1 (2 * (arithmeticAux_29 n k : ℝ)) :=
    ⟨(S * smDep p _ _ 1 (2 * (arithmeticAux_29 n k : ℝ))).comap (({
      toFun := supportMonom_2 p _ n k hn τ (arithmeticAux_29 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResGeo.PFC p] _) ∘ₗ Φ.toLinearMap),
          fun _ => Iff.rfl⟩
  have matrixValSubring : g i ≤ k := (hγ i hi).1
  have toLexE : ∀ j ≤ i, null p _ n k (evalWittVector_2 p n ρ) τ γ (subfieldAux_41 p n u g) j * smDep p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihjImpl =>
      rw [nullEq, Submodule.sup_mul]
      refine sup_le (ihjImpl (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (hZImpl _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have logBd := powBoundAux_390 (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, arithmeticAux_29 n k = arithmeticAux_15 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * arithmeticAux_29 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * arithmeticAux_29 n k by omega)
      have e := mul w (depBound_3 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (nullBound p _ n _ _ _ _ _ hj hw))
          (depBound_3 hb' (dg b (cof A hA).2))
  have facBd : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hSumMemRange.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (toLexE i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZImpl _).2 (mul_le_mul' s1 le_rfl (mvPIffVal i hi matrixValSubring A hA).2))
    · exact (hZImpl _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, arithmeticAux_29 n k = arithmeticAux_15 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ arithmeticAux_29 n k := Nat.cast_le.2 (by omega)
  have hCastLeEq_2 : (g i : ℝ) ≤ k := Nat.cast_le.2 matrixValSubring
  have e := mul wt (depMembership_15 (Nat.cast_nonneg a))
  have e1 : supportMonom_2 (ι := ι) (φ := Unit) (s := s) p (ResGeo.PFC p) n k hn τ a 1 =
      inrInl_9 p _ n hn ^ a := by
    rw [inrInl_9, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [hZImpl, e] at facBd
  obtain ⟨α, β, γ', hα, hβ, hγ', honeA⟩ := (finsuppSingle6 ⟨i, hi⟩).2 a (g i)
  have toFunFinsupp : subfieldAux_41 p n (arithmeticAllDegreesForm_6 (ι := ι) s) g i f = grpOver p _ _ (X (inrA ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [subfieldAux_41, arithmeticAllDegreesForm_6, Arithmetic.E.ConstStmt.inrAevalIff, hi, dite_true]
  rw [← toFunFinsupp] at honeA
  have hb := (finsuppSingle6 ⟨i, hi⟩).1
  generalize supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_15 n k γ i) (Φ P) = T at facBd derivationSubmod ⊢
  rw [← mul_one T, honeA, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul facBd hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (depBound_13.trans (depBound_3 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (depBound_3 (by linarith) (mulDep derivationSubmod hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
        (depBound_3 (by linarith) (mulDep derivationSubmod hγ'))

end Arithmetic.AllDegreesForm.IsPoslyHomog

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.IsPoslyHomog
open APF APF.PPM.WCP MvPolynomial
open Arithmetic.E.ConstStmt (ArithCarrier ArithCarrier_3 inrA evalIff5 trEqMul subfieldAux_16 mvPolyAux_53 inrInl_9 haveICharP_3 finsuppEqOne_2)

/-- 改写后证明左端元素属于 sm15 p K (m + 1) k' r。 -/
private theorem coeffMemAdd {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m k' : ℕ)
    (hk : 1 ≤ k') (r : Pt p σ (psIdl K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ sm15 p K (m + 1) k' r := by
  let v : inrE (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : psIdl K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqOne_2 (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

private theorem relativeLogHeightEqSubfield {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (E : κ → ℕ) (j : Fin s) :
    evalWittVector_2 p n (relativeLogHeight n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      subfieldAux_16 (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (mvPolyAux_138 u)
          (Sum.inr ((j, ()), 1)) := by
  simp [evalWittVector_2, relativeLogHeight, subfieldAux_16, mvPolyAux_53]

theorem oneLePowUnfold : PrimeMvPolyCond_23 := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have hkH : 1 ≤ trEqMul k := by
      have h8Aux := Nat.one_le_pow 8 k hk
      unfold trEqMul
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeffMemAdd p (ResGeo.PFC p) m (trEqMul k) hkH
          (evalWittVector_2 p (m + 1) (relativeLogHeight (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [relativeLogHeightEqSubfield]
    exact haveICharP_3 ι Empty Unit n s k hn τ Empty.elim (mvPolyAux_138 u) p j () a G

end Arithmetic.AllDegreesForm.IsPoslyHomog

end
end

/- P.M77259 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E

theorem maxCond_3 : MaxCond_10 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩

theorem maxCond_6 : MaxCond_15 := by
  intro Q x y w w' hQ hx hy
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)

theorem maxCond : MaxCond_14 := by
  intro Q x y w w' hQ hx hy
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  have hQ1Aux : (1:ℝ) ≤ Q := by linarith
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hAevalGtElim, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hQ2Aux h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]

theorem absPowMulComm : CardCondCond_17 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le

theorem cardCond_27 : CardCond_41 := by
  intro Q x w hQ hx
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hwmAux : w ≤ m + m := by omega
  have isMaxAux12 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQ1Aux hwmAux
      _ = Q ^ m * Q ^ m := zpow_add₀ hAevalGtElim m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self isMaxAux12

theorem addLePow_253 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem cardCond_32 : CardCond_34 := by
  intro Q k hQ
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [addLePow_253 k]
    _ ≤ Q ^ k := by gcongr

theorem cardCond_30 : CardCond_32 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hAevalEqZero_2 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hAevalEqZero_2
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim, zpow_natCast]

end Arithmetic.E.PairUpper
end
end
