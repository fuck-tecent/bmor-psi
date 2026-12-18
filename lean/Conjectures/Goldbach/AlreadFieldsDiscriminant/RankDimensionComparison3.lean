import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits5

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M60705 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep finrankAux)
open APF.PPM.WittGeo (CardSubMemH ResidueParameter BindD distLeAdd PrimeDepDepData fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : PrimeDepDepData p (dep := dep) m.a.T D P.N)
/-- 组合各分量定义depAux_50。 -/
abbrev depAux_50 : ResidueParameter dep := ⟨p, W.M, κ, d.midMem, P, ok, D, m, hCutEqMin, h⟩
end Prime
end Arithmetic.G
end
end

/- P.M09089 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 要求v₀的上界。 -/
def PrimeNeZeroCond_87 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
    (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
      PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
      |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
        1 / k * G.relDep s ζ E σ
/-- 要求PrimeNeZeroCond_87。 -/
def DepCond_14 : Prop := G.DepNeZeroDep → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → DepCondDepCond dep C 1 → ε ≤ 1 → 100 * ((sgEval dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : PPM.WittGeo.BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.SrLam (PPM.WittGeo.fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_87 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
/-- 要求maxAux_15等条件同时成立。 -/
def MaxMinMaxCond : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ maxAux_15 b ∧ maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧
    maxAux_15 b * k * minMax_2 b k ≤ 1 / k
/-- 要求乘积至少为一。 -/
def ComparisonConstantMaxCond : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ maxSqrt b n (minMax_2 b k) ∧
  1 ≤ (comparisonConstantCore b n k : ℝ) * (minMax_2 b k / maxSqrt b n (minMax_2 b k)) ∧
  maxSqrt b n (minMax_2 b k) ≤ comparisonConstantCore b n k ∧
  1 ≤ (comparisonConstantCore b n k : ℝ) * (maxMaxSqrt b n (minMax_2 b k) / 2) ∧
  max (maxMaxSqrt_2 b n (minMax_2 b k)) (maxMaxSqrt_3 b n (minMax_2 b k)) ≤ comparisonConstantCore b n k
/-- 要求该结论。 -/
def ArithConstantFamilyCond_12 : Prop := MaxMinMaxCond → ComparisonConstantMaxCond
/-- 要求b'的上界。 -/
def ComparisonConstantComputable : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstantCore b n k ≤ comparisonConstantCore b' n' k'
/-- 要求Computable。 -/
def ComputableComparisonConstant : Prop := Computable comparisonConstantDiagonalCore
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M30835 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
namespace LeMinDivDiv
/-- 用幂运算定义oneLeOneLeOneLe2。 -/
def oneLeOneLeOneLe2 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
/-- 由oneLeOneLeOneLe2构造该量。 -/
def oneLeMulOfOneLeOfOneLe_5 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * oneLeOneLeOneLe2 b k + 2 * b)
/-- 用幂运算定义oneLeOneLeOneLe3。 -/
def oneLeOneLeOneLe3 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * oneLeOneLeOneLe2 b k ^ (b + 2)) ^ (8 * n ^ 2)
/-- 用幂运算定义prodGe1。 -/
def prodGe1 (b n k : ℕ) : ℕ := 7 * n * oneLeOneLeOneLe3 b n k * b * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k ^ 2
/-- 由定义得幂恒等式。 -/
theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstantCore b n k = 100 * b * n * oneLeOneLeOneLe2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k * prodGe1 b n k ^ (2 * b) + 100 := rfl
/-- 整理多项式得oneLeOneLeOneLe2恒等式。 -/
theorem powEq_897 (b k : ℕ) : (oneLeOneLeOneLe2 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold oneLeOneLeOneLe2; push_cast; ring
/-- 整理多项式得乘积恒等式。 -/
theorem addEq_660 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (oneLeOneLeOneLe2 b k : ℝ) + 2 * b) := by
  unfold oneLeMulOfOneLeOfOneLe_5; push_cast; ring
/-- 整理多项式得oneLeOneLeOneLe3恒等式。 -/
theorem powEq_845 (b n k : ℕ) : (oneLeOneLeOneLe3 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (oneLeOneLeOneLe2 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold oneLeOneLeOneLe3; push_cast; ring
/-- 整理多项式得prodGe1恒等式。 -/
theorem powEq_1099 (b n k : ℕ) : (prodGe1 b n k : ℝ) =
    7 * n * (oneLeOneLeOneLe3 b n k : ℝ) * b * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) ^ 2 := by
  unfold prodGe1; push_cast; ring
/-- 整理多项式得幂恒等式。 -/
theorem comparisonConstantEqPow (b n k : ℕ) : (comparisonConstantCore b n k : ℝ) =
    100 * b * n * (oneLeOneLeOneLe2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) * (prodGe1 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [comparisonConstantEqMatrix]; push_cast; ring
/-- 整理多项式得幂恒等式。 -/
theorem powEq_546 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring
/-- 化简后证明幂恒等式。 -/
theorem powEq_1165 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]
/-- 由多项式不等式推出乘积至少为一。 -/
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
/-- 由多项式不等式推出指数的上界。 -/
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
/-- 清分母后证明幂至少为一。 -/
theorem oneLePow_12 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * maxMaxSqrt b n e := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [maxMaxSqrt, expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hA0Core : 0 < A := by linarith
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
        · rw [le_div_iff₀ hA0Core]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := powEq_1165 _ _ _ _ b
/-- 清分母后证明幂的上界。 -/
theorem powBoundAux_1019 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hZ0 : 0 < Z := by rw [← hCenterEqTop]; exact Real.exp_pos _
  have hA0Core : 0 < A := by linarith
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
  have key2Core : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, key2Core]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMul_5) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hA0Core]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ finiteIndexAux_16)) (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  rw [div_le_iff₀ hD]
  have hbnCore : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hbnCore
  linarith
end LeMinDivDiv
set_option maxHeartbeats 1000000 in
open LeMinDivDiv in
/-- 由多项式不等式推出该结论。 -/
theorem oneLeMulOfOneLeOfOneLe_4 : ArithConstantFamilyCond_12 := by
  intro hC b n k hb hn hk
  have finiteIndexAux_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hOneLeMul_5 := oneLeMinMax hC hb hk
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
  generalize (comparisonConstantCore b n k : ℝ) = F at hF ⊢
  generalize he : minMax_2 b k = e at *
  have hA0Core : 0 < maxSqrt b n e := by linarith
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
  have hbnCore : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le finiteIndexAux_16 hnR
  have hE2Core : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hMap_3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hM0Aux : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnCore hMap_3) hSubringBound_6)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnCore hE2Core) hSubringBound_6)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hbnCore hMap_3) hOneLeMulOfOneLeOfOneLe_6) hYbEqLam)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hbnCore hSubringBound_6)
  have varsX_2 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hOneLeMulOfOneLeOfOneLe_6)
  have hMaxSqrtEqLeDivIff : 1 ≤ Ab / maxSqrt b n e := by rw [le_div_iff₀ hA0Core]; linarith
  have onePoint_30 : e / maxSqrt b n e ≤ 1 := by rw [div_le_iff₀ hA0Core]; linarith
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
      have hnuCore : maxSqrtExp b n e ≤ 1 := by unfold maxSqrtExp; exact onePoint_30
      have kAux : 0 ≤ maxSqrt_2 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : maxSqrt_2 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg kAux hMaxSqrtEq_2)]
      linarith
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M26400 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
namespace UnpairedMulOneDivCancel
/-- 由多项式不等式推出幂至少为一。 -/
theorem oneLePow_17 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := oneLePow_17 a ha n
    nlinarith
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_1589 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := oneLePow_17 _ (by linarith) c
  nlinarith
/-- 由线性关系推出maxAux_15非负。 -/
theorem maxNonneg_7 (b : ℕ) : 0 ≤ maxAux_15 b := by
  have h : 0 ≤ maxAux_30 b (coeffEqF b) := by unfold maxAux_30 isAdicCompleteIdeal_2 cVCore; positivity
  unfold maxAux_15
  have := le_max_right (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
  linarith
/-- 由多项式不等式推出maxAux_15的上界。 -/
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
  have pairEq : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3A : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : maxAux_30 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_30, isAdicCompleteIdeal_2, cVCore, hc0]; nlinarith
  have indepAux_40 : maxAux_28 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_28, maxAux_30, maxAux_45, isAdicCompleteIdeal_2, maxAux_40, cVCore, hc0]; nlinarith
  have hLogBd47 : maxAux_22 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_22, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicCompleteIdeal_2, maxAux_40, cVCore, hc0]; nlinarith
  have locAux_62 : maxAux_37 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_37, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicCompleteIdeal_2, maxAux_40, cVCore, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLogBd47 locAux_62) indepAux_40) hT
  unfold maxAux_15
  nlinarith
/-- 由多项式不等式推出乘积为正。 -/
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
/-- 用幂运算定义mat52。 -/
def mat52 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
/-- 由mat52构造matrixAux_63。 -/
def matrixAux_63 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * mat52 b k + 2 * b)
/-- 用幂运算定义computableGt_20。 -/
def computableGt_20 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * mat52 b k ^ (b + 2)) ^ (8 * n ^ 2)
/-- 用幂运算定义computableGtMatrix。 -/
def computableGtMatrix (b n k : ℕ) : ℕ := 7 * n * computableGt_20 b n k * b * mat52 b k ^ 3 * matrixAux_63 b n k ^ 2
/-- 由定义得幂恒等式。 -/
theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstantCore b n k = 100 * b * n * mat52 b k ^ 3 * matrixAux_63 b n k * computableGtMatrix b n k ^ (2 * b) + 100 := rfl
/-- 由整数约束推出幂的上界。 -/
theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)
section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbbCore : b ≤ b') (hnn : n ≤ n') (hkkCore : k ≤ k')
include hb hk in
/-- 由整数约束推出mat52为正。 -/
theorem matrixPos_14 : 0 < mat52 b k := by
  unfold mat52
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbbCore hkkCore in
/-- 由整数约束推出mat52的上界。 -/
theorem matrixBound_254 : mat52 b k ≤ mat52 b' k' := by
  unfold mat52
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbbCore
  gcongr
include hb hk hbbCore hnn hkkCore in
/-- 借助单调性证明matrixAux_63的上界。 -/
theorem matrixBound_232 : matrixAux_63 b n k ≤ matrixAux_63 b' n' k' := by
  unfold matrixAux_63
  have := matrixBound_254 hb hbbCore hkkCore
  gcongr
include hb hn hk in
/-- 由整数约束推出matrixAux_63为正。 -/
theorem matrixPos_15 : 0 < matrixAux_63 b n k := by
  unfold matrixAux_63
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
/-- 由computableGt_20推出computableGt_20为正。 -/
theorem computableGtPos : 0 < computableGt_20 b n k := by
  unfold computableGt_20
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) _
include hb hk hbbCore hnn hkkCore in
/-- 由整数约束推出computableGt_20的上界。 -/
theorem computableGtBound_2 : computableGt_20 b n k ≤ computableGt_20 b' n' k' := by
  unfold computableGt_20
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : mat52 b k ^ (b + 2) ≤ mat52 b' k' ^ (b' + 2) := pm (matrixPos_14 hb hk) (matrixBound_254 hb hbbCore hkkCore) (by omega)
  have h3 : 3 ^ (25 + b) * mat52 b k ^ (b + 2) ≤ 3 ^ (25 + b') * mat52 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) h3 h4
include hb hn hk in
/-- 由整数约束推出computableGtMatrix为正。 -/
theorem valuePos_172 : 0 < computableGtMatrix b n k := by
  unfold computableGtMatrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (computableGtPos hb hk)) (by omega)) (pow_pos (matrixPos_14 hb hk) _)) (pow_pos (matrixPos_15 hb hn hk) _)
include hb hn hk hbbCore hnn hkkCore in
/-- 借助单调性证明computableGtMatrix的上界。 -/
theorem unfoldMatrixBoundLe : computableGtMatrix b n k ≤ computableGtMatrix b' n' k' := by
  unfold computableGtMatrix
  have h1 := computableGtBound_2 (n := n) (n' := n') hb hk hbbCore hnn hkkCore
  have h2 := matrixBound_254 hb hbbCore hkkCore
  have h3 := matrixBound_232 hb hk hbbCore hnn hkkCore
  gcongr
include hb hn hk hbbCore hnn hkkCore in
/-- 由整数约束推出b'的上界。 -/
theorem comparisonConstantBound : comparisonConstantCore b n k ≤ comparisonConstantCore b' n' k' := by
  rw [comparisonConstantEqMatrix, comparisonConstantEqMatrix]
  have h2 := matrixBound_254 hb hbbCore hkkCore
  have h3 := matrixBound_232 hb hk hbbCore hnn hkkCore
  have h4 : computableGtMatrix b n k ^ (2 * b) ≤ computableGtMatrix b' n' k' ^ (2 * b') :=
    pm (valuePos_172 hb hn hk) (unfoldMatrixBoundLe hb hn hk hbbCore hnn hkkCore) (by omega)
  gcongr
end mono
/-- 改写后证明两项恒等式。 -/
theorem comparisonConstantEq (b n k : ℕ) (h : b * n * k = 0) : comparisonConstantCore b n k = 100 := by
  rw [comparisonConstantEqMatrix]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, mat52]
/-- 由comp推出Computable。 -/
theorem coeffEq {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
/-- 由comp推出Computable。 -/
theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
/-- 由1推出Computable。 -/
theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
/-- 由const推出Computable。 -/
theorem computableGtC (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c
end UnpairedMulOneDivCancel
open UnpairedMulOneDivCancel in
/-- 由hb推出MaxMinMaxCond。 -/
theorem maxNonneg : MaxMinMaxCond :=
  ⟨fun b hb => ⟨maxNonneg_7 b, maxLePow_25 b hb⟩, fun b k hk => minMaxPos b k hk⟩
open UnpairedMulOneDivCancel in
/-- 分情形证明该结论。 -/
theorem leAddLeftPosOfNeZero : ComparisonConstantComputable := by
  intro b b' n n' k k' hbbCore hnn hkkCore
  by_cases h : b * n * k = 0
  · rw [comparisonConstantEq b n k h, comparisonConstantEqMatrix]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonConstantBound hb hn hk hbbCore hnn hkkCore
open UnpairedMulOneDivCancel in
/-- 逐点验证该结论。 -/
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
  have heq : comparisonConstantDiagonalCore = fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonConstantEqMatrix (k ^ 2) k k
  unfold ComputableComparisonConstant
  rw [heq]
  exact h'
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M99771 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 由polyMvP3推出DepMaxCond。 -/
theorem totAux (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Core : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) : DepMaxCond := by
  have polyMvP3 : VolumeRealCond := h1
  have caA : DepVolumeCond := h3 polyMvP3
  have cl : DepPtsCond := h4 polyMvP3
  have la : DepElimInrCond := h5 polyMvP3
  have cn : DepGeneralPositionCond := h6Aux la
  have tot : DepDepCondCond_4 := h7 caA
  have basAux : DepDepCondCond_7 := h8Aux cl
  have existsAlgebraicIndepOnInjective : DepMaxCond_2 := h9Aux tot basAux
  have lt : DepDepCondCond_2 := h10Aux existsAlgebraicIndepOnInjective la cn
  have lc : DepDepCondCond_3 := h11Core existsAlgebraicIndepOnInjective tot cn
  have gen : DepDepCondCond_6 := @h2
  intro ι _ _ dep
  exact h12 @gen @lt @lc @existsAlgebraicIndepOnInjective @tot dep
/-- 由线性关系推出该结论。 -/
theorem arithAux_351 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10) (h6Aux : ArithConstantFamilyCond_6)
    (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Core : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (depAux_132 : ComparisonConstantComputable) (memComplSingletonIff_4 : ComputableComparisonConstant) : Arithmetic.E.ComputableMonotoneCond_3 := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Core h12
  have hnum : ComparisonConstantMaxCond := exp148 dep131
  refine ⟨comparisonConstantDiagonalCore, memComplSingletonIff_4, fun a c hac => depAux_132 _ _ _ _ _ _ (Nat.pow_le_pow_left hac 2) hac hac, ?_⟩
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
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialAux_120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 polynomialAux_120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstantCore (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonalCore k := by
    exact_mod_cast depAux_132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonalCore k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstantCore (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonalCore k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M83432 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.Ultralimits
open Arithmetic.G
open APF.PPM (sm6 mat7 UFRep finrankAux)
open APF.PPM.WittGeo (CardSubMemH ResidueParameter BindD distLeAdd PrimeDepDepData fIff evalEqZero3 eval3 atTopAux_4 depSurj saMvP2)
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_80 {ρ a : ℝ} (σ : ℝ) (h : max 2 (|ρ + a| + 2) ≤ σ) : ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
/-- 由线性关系推出所需的D存在。 -/
theorem existsDep_2 (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (PrimeDepDepData p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : PrimeDepDepData p (dep := dep) m.a.T D P.N)
/-- 改写后证明depAux_50。 -/
theorem arithGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (Arithmetic.G.depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submSubfield_11 p dep P.N y a) := by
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
/-- 由多项式不等式推出DepCond_14。 -/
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
  · have pr := arithGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, hε⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := hzeroDep_2 S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, hε⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submSubfield_11 p dep P.N y) x x'
      (hx.mono fun a ha => pr a ha) (hx'.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC) hε.le).trans hFinrankEqBy_2
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M19622 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 由线性关系推出DepCardCond_2。 -/
theorem arithComparisonConstant_2 (h0 : G.DepNeZeroDep) (h1 : ArithConstantFamilyCond_5) (h2 : ArithConstantFamilyCond_11) (h3 : ArithConstantFamilyCond_4) (h4 : ArithConstantFamilyCond_9) (h5 : ArithConstantFamilyCond_10)
    (h6Aux : ArithConstantFamilyCond_6) (h7 : ArithConstantFamilyCond_13) (h8Aux : ArithConstantFamilyCond_8) (h9Aux : ArithConstantFamilyCond) (h10Aux : ArithConstantFamilyCond_2) (h11Core : ArithConstantFamilyCond_3) (h12 : ArithConstantFamilyCond_7) (h13 : CardMaxSqrtCond)
    (depCond_6 : DepCond_14) (dep131 : MaxMinMaxCond) (exp148 : ArithConstantFamilyCond_12) (depAux_132 : ComparisonConstantComputable) : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonalCore := by
  have hzeroDep_2 : DepMaxCond := totAux h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Core h12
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
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialAux_120⟩ := dep131.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := dep131.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := h13 (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_6 h0 dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 polynomialAux_120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstantCore (sgEval dep) n k : ℝ) ≤ comparisonConstantDiagonalCore k := by
    exact_mod_cast depAux_132 _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstantDiagonalCore k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstantCore (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstantDiagonalCore k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M73257 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
section depAux_174
variable {B : Type} [Fintype B]
/-- 分情形证明volume.real的上界。 -/
theorem volumeBound_6 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (CoeffEvalCond τ c' N') ≤ volume.real (CoeffEvalCond τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let signE : Set (B → ℝ) := (fun x => x + e) ⁻¹' CoeffEvalCond τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have hfarAux : volume signE = volume (CoeffEvalCond τ c N) := measure_preimage_add_right _ _ _
  have consValFinOne : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : CoeffEvalCond τ c' N' ⊆ signE ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (singleLeSumMemUnivMem τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (signE ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (hfarAux ▸ volumeNeTop τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (CoeffEvalCond τ c' N') ≤ volume.real (signE ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real signE + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [consValFinOne, measureReal_def, hfarAux, measureReal_def]
/-- 清分母后证明基数的上界。 -/
theorem cardBound_305 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (coeffCond B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have hvAux := cardLeVolume (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr
end depAux_174
/-- 由cVCore推出cVCore非负。 -/
theorem valueNonneg_315 (b : ℕ) : 0 ≤ cVCore b := by unfold cVCore; positivity
/-- 由多项式不等式推出该结论。 -/
theorem unfoldAddMul : ArithConstantFamilyCond_5 := by
  intro B _ N s hN hs hsN
  unfold cVCore
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : coeffCond B (N + s) ⊆ coeffCond B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (volumeNeTop _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := volumeBound_6 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := volumeBound_6 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (cardBound_305 hN hs hsN))
/-- 由多项式不等式推出该结论。 -/
theorem evalBoundDep : ArithConstantFamilyCond_4 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : (Fintype.card (WCP.inrE dep) : ℝ) / S.P.N ≤
      (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : (Fintype.card (WCP.inrE dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (ProbabilityMin.cardBound_79 S))
    linarith
  refine (ptsLeVolume (ProbabilityMin.oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [ProbabilityMin.coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((evalBd (WCP.inrE dep) _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  unfold isAdicCompleteIdeal_2
  rw [mul_assoc]
  gcongr
/-- 由多项式不等式推出该结论。 -/
theorem evalBoundDep_2 : ArithConstantFamilyCond_9 := by
  intro evalBd ι _ _ dep S
  have hC := valueNonneg_315 (sgEval dep)
  have hb0Aux : (0 : ℝ) ≤ (Fintype.card (WCP.inrE dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ) with hBEqMatrix
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [ProbabilityMin.cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      volume.real (coeffCond (WCP.inrE dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)),
    volumeLePts (ProbabilityMin.oneLeLam S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (evalBd (WCP.inrE dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : cVCore (sgEval dep) * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      cVCore (sgEval dep) * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  have e : maxAux_40 (sgEval dep) = cVCore (sgEval dep) * (8 * b) := rfl
  rw [e]
  linarith
/-- 由线性关系推出该结论。 -/
theorem evalBoundDep_3 : ArithConstantFamilyCond_10 := by
  intro evalBd ι _ _ dep S τ c hτ
  have hC := valueNonneg_315 (sgEval dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd (WCP.inrE dep) S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7
    (by positivity) (by linarith [ProbabilityMono.cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (ProbabilityMono.volumeLeAnalyticAt_2 S)
    (show 0 ≤ cVCore (sgEval dep) * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  have e : maxAux_26 (sgEval dep) = 8 * (Fintype.card (WCP.inrE dep) : ℝ) * cVCore (sgEval dep) := rfl
  rw [e]
  unfold ProbabilityMono.zMod7
  linarith
/-- 由线性关系推出该结论。 -/
theorem cardBoundDep : ArithConstantFamilyCond_6 := by
  intro cardBd2 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ maxAux_26 (sgEval dep) := by
    unfold maxAux_26; have := valueNonneg_315 (sgEval dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => ProbabilityMin.oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (ProbabilityMono.mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalCond τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (ProbabilityMono.zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans
    (cardBd2 dep S τ c' hτ)
  have small : maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P ≤ maxAux_26 (sgEval dep) * 1 * S.X.analyticAtA S.P := by
    gcongr; exact ProbabilityMono.oneBound_44 S
  have bound : ProbabilityMono.zMod7 S τ (c + Fintype.card (WCP.inrE dep))
      (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + maxAux_26 (sgEval dep)) * S.X.analyticAtA S.P := by
    linarith [ProbabilityMono.zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold maxAux_35
  unfold ProbabilityMono.zMod7 ProbabilityMono.logLeRk ResidueParameter.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M99170 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
namespace Arithmetic.E.ConstantFamilyCore
/-- 由G.depDepE推出DepCardCond_2。 -/
theorem arithComparisonConstant : Arithmetic.E.DepCardCond_2 comparisonConstantDiagonalCore :=
  arithComparisonConstant_2 G.depDepE unfoldAddMul depGeneralPosition evalBoundDep evalBoundDep_2 evalBoundDep_3 cardBoundDep depCount_2 depCount totDep depWide depSubm_3 depMax cardMulNonneg
    depCond_3 maxNonneg oneLeMulOfOneLeOfOneLe_4 leAddLeftPosOfNeZero
end Arithmetic.E.ConstantFamilyCore
end

/- P.M57821 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 要求该量为正。 -/
def PrimeCond_15 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J
end Arithmetic.E.AtomRulesTh
end

/- P.M64596 -/
/- 将每条规则要求的格元素及其交统一列出。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
/-- 先列规则的两个基本表达式，再逐项列出配对时需要的交。 -/
def unifEqRoot (T : Arithmetic.FinRules) (s : UFRep) : List (sm6 (RelativeAt T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]
end Arithmetic.E.AtomRulesTh
end
end

/- P.M08194 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 要求saMvP2的上界。 -/
def ArithOrderReductionHypotheses_7 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (b : Bool) (x : sm6 (Arithmetic.IhCases T.ι T.V)),
  saMvP2 (up T s b x) ≤ 7 * m ^ 2 * saMvP2 x
/-- 要求saMvP2恒等式。 -/
def ArithRulesCond_3 : Prop := ∀ (T : Arithmetic.FinRules), T.ArBd → ∀ r ∈ T.rules,
  saMvP2 (r.K T.o) = 1 + (r.pl.map fun f => saMvP2 f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) ∧
    (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k
/-- 要求G.UFRep.M等条件同时成立。 -/
def ArithOrderReductionHypotheses_5 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) ∧
  (G.UFRep.psIdl T.dep s : sm6 (RelativeAt T)).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a)
/-- 要求up。 -/
def ArithOrderReductionHypotheses_4 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ x : sm6 (Arithmetic.IhCases T.ι T.V),
  x.ForAllA (fun a => a.SrLam T.k ∧ a.saA T.small) → (up T s false x).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a)
/-- 要求up。 -/
def ArithOrderReductionHypotheses_6 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (Arithmetic.IhCases.t z U θ : Arithmetic.IhCases T.ι T.V).SrLam T.k →
  (up T s true (.atom (.t z U θ))).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a)
/-- 要求求值的上界。 -/
def ArithLatticeCond_3 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (b : Bool)
  (x : sm6 (Arithmetic.IhCases T.ι T.V)), (up T s b x).eval val ≤ (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val
/-- 要求求值的上界。 -/
def ArithLatticeCond : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (β : G.InrD T.dep),
  (G.UFRep.M T.dep s : sm6 (RelativeAt T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩
/-- 要求求值的上界。 -/
def ArithLatticeCond_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) (r : Arithmetic.SmRules T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val
/-- 要求乘积的上界。 -/
def ArithRelativeInequalityAt : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε) (v : Option T.V) (x : sm6 (RelativeAt T)), x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x ≤ w →
  -((3 * (saMvP2 x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
/-- 要求求值的上界。 -/
def ArithRelativeInequalityAt_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : sm6 (RelativeAt T)),
  x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → x'.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → saMvP2 x + saMvP2 x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
/-- 要求该结论。 -/
def ArithCond_169 : Prop := ArithRelativeInequalityAt → ArithRelativeInequalityAt_2
/-- 要求和式的上界。 -/
def ArithOrderReductionHypotheses_11 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
/-- 要求该结论。 -/
def ArithOrderReductionHypotheses_8 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_5 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_11
/-- 要求L.ixA的上界。 -/
def ArithOrderReductionHypotheses_10 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.ixA r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
/-- 要求该结论。 -/
def ArithOrderReductionHypotheses_9 : Prop := ArithRelativeInequalityAt_2 → ArithOrderReductionHypotheses_11 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses_10
/-- 要求乘积的上界。 -/
def ArithOrderReductionHypotheses : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : RelativeAr T s m dp w ε), OrderHypotheses T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (RLat.rel (L.ev T true r.S) (L.ev T false f.P) +
      RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
/-- 要求该结论。 -/
def ArithCond_189 : Prop := ArithOrderReductionHypotheses_10 → ArithRelativeInequalityAt → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithOrderReductionHypotheses_7 → ArithLatticeCond_3 → ArithLatticeCond → ArithRulesCond_3 → ArithRulesCond → ArithLatticeCond_2 → ArithOrderReductionHypotheses
/-- 要求unifEqRoot等条件同时成立。 -/
def ArithOrderReductionHypotheses_2 : Prop := ∀ (T : Arithmetic.FinRules) (s : UFRep) (m : ℕ), OrderHypotheses T s m →
  (∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) ∧ saMvP2 x ≤ 35 * m ^ 3) ∧ ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ unifEqRoot T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ unifEqRoot T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ unifEqRoot T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ unifEqRoot T s
/-- 要求该结论。 -/
def ArithCond_146 : Prop := ArithOrderReductionHypotheses_7 → ArithOrderReductionHypotheses_4 → ArithOrderReductionHypotheses_6 → ArithRulesCond_3 → ArithRulesCond → ArithOrderReductionHypotheses_2
/-- 要求差的上界。 -/
def LatticeRelCond : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [RLat L₁] [Lattice L₂] [RLat L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |RLat.val a - RLat.val a'| ≤ α → |RLat.val (a ⊓ b) - RLat.val (a' ⊓ b')| ≤ β →
  |RLat.rel a b - RLat.rel a' b'| ≤ α + β
/-- 要求乘积的上界。 -/
def SumCond_3 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
/-- 要求幂的上界。 -/
def ArithCond_174 : Prop := ∀ (k m : ℕ) (C γ spanList : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * spanList → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / spanList +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)
end Arithmetic.E.AtomRulesTh
end
end

/- P.M88900 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open scoped NNReal
namespace ForallMemMapMemToList
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ}
/-- 改写后证明商至多为一。 -/
theorem oneBound_132 : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num
/-- 化简后证明Pi.single至多为一。 -/
theorem singleDep (β β' : G.InrD T.dep) : (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNeA
  · simp
  · simp [hNeA]
/-- 由定义得所需的β存在。 -/
theorem rangeE (h : T.ArBd) (l : T.ι) : ∃ β : G.InrD T.dep, G.InrD.submatId β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩
/-- 用外延性验证基数的上界。 -/
theorem cardBound_46 (h : T.ArBd) : Fintype.card (G.InrD T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.InrD T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.InrD T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)
/-- 由G.sgEval推出G.sgEval的上界。 -/
theorem depLePow (h : T.ArBd) (U : Finset T.ι) : G.sgEval T.dep U ≤ T.k ^ 2 := by
  unfold G.sgEval
  exact (Finset.card_le_univ _).trans (cardBound_46 h)
/-- 由succ_le_of_lt推出大小关系。 -/
theorem logBd2 (h : OrderHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this
/-- 由多项式不等式推出幂的上界。 -/
theorem cardLePow6 (h : OrderHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]
/-- 由线性关系推出s.A的上界。 -/
theorem powBoundAux_1506 (h : OrderHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Core := s.cartanMatrixPosDef
  rw [abs_le]; constructor <;> linarith
/-- 由线性关系推出乘积的上界。 -/
theorem addLePow_205 (h : OrderHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hA := h.A
  have hA0Core := s.cartanMatrixPosDef
  have hMulEqMulLeMulOfNonnegRight_3 : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.valPos7.le
  have hN := h.N
  have hMulEqMulPos_16 : 0 < s.ε * s.N := mul_pos s.ε_pos s.valPos7
  rw [abs_le]; constructor <;> linarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulLePow_121 (h : OrderHypotheses T s m) {γ : ℝ} (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hValueNonneg_24 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hValueNonneg_24 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
/-- 由线性关系推出乘积的上界。 -/
theorem depLogBound (h : OrderHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.sgEval T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := logBd2 h
  have h3 := cardLePow6 h
  have hnb : (G.sgEval T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.sgEval T.dep U ≤ m ^ 2 := (depLePow h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0Core := s.cartanMatrixPosDef
  have hDepEqMulLeMul : (G.sgEval T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0Core.le (sq_nonneg _)
  have toIntegerAux : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepEqMulNonneg : 0 ≤ (G.sgEval T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0Core.le
  have hNBound_7 : θ * s.N ≤ θ := mul_le_of_le_one_right hValuePos_26 h.N
  have hMulEqMulNonneg_70 : 0 ≤ θ * s.N := mul_nonneg hValuePos_26 s.valPos7.le
  rw [abs_le]; constructor <;> linarith
/-- 改写后证明SrLam等条件同时成立。 -/
theorem relativeInequalityAtIntegral (h : OrderHypotheses T s m) (β : G.InrD T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.intE (V := Pt T) T.dep β α) ∧ RelativeAt.DistH T (G.UFRep.intE (V := Pt T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨singleDep β β', singleDep β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact oneBound_132
/-- 改写后证明SrLam等条件同时成立。 -/
theorem relativeInequalityAtSingle (h : OrderHypotheses T s m) (β : G.InrD T.dep) :
    RelativeAt.SrLam T m (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) ∧ RelativeAt.DistH T (⟨0, 0, Pi.single β 1, 0⟩ : RelativeAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  refine ⟨fun β' => ⟨zero_le_one, singleDep β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.InrD T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact oneBound_132
  · have := cardLePow6 h
    have := logBd2 h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity
/-- 改写后证明SrLam等条件同时成立。 -/
theorem relativeInequalityAt_28 (h : OrderHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hSc4 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    RelativeAt.SrLam T m (G.UFRep.evRange (V := Pt T) T.dep s ω γ) ∧ RelativeAt.DistH T (G.UFRep.evRange (V := Pt T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hSc4
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.InrD.submatId β)
  rw [hβ]
  exact hl
/-- 改写后证明SrLam。 -/
theorem relativeInequalityAt_27 (h : OrderHypotheses T s m) {y : Pt T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hValuePos_26 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    RelativeAt.SrLam T m (G.UFRep.opTgt (V := Pt T) T.dep s y U θ) := by
  unfold RelativeAt.SrLam
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := rangeE h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, depLogBound h U hValuePos_26 (hθ.trans hk), hy⟩
  · show (if G.InrD.submatId β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.InrD.submatId β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact oneBound_132
/-- 改写后证明G.UFRep.M。 -/
theorem depAux_64 (h : OrderHypotheses T s m) :
    (G.UFRep.M (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  have hDepEq_5 : ∀ β, (G.UFRep.dep7 (V := Pt T) T.dep s β).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) :=
    fun β => ⟨relativeInequalityAtIntegral h β (powBoundAux_1506 h), relativeInequalityAtSingle h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := rangeE h.wf l
  have hNeA : (Finset.univ : Finset (G.InrD T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.UFRep.M
  split
  · rename_i he
    exact absurd he hNeA
  · exact (sm6.smIffAll ..).2 ⟨hDepEq_5 _, List.forall_mem_map.2 fun β _ => hDepEq_5 β⟩
/-- 由h.wf.ne推出G.UFRep.psIdl。 -/
theorem depAux_57 (h : OrderHypotheses T s m) :
    (G.UFRep.psIdl (V := Pt T) T.dep s).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨depAux_64 h, (sm6.forAllD ..).2 ⟨relativeInequalityAt_28 h (fun _ => le_rfl) ⟨l, oneBound_132⟩
    (mulLePow_121 h zero_le_one (logBd2 h)), List.forall_mem_map.2 fun β _ => relativeInequalityAtIntegral h β (addLePow_205 h)⟩⟩
end ForallMemMapMemToList
open ForallMemMapMemToList
/-- 由depAux_64推出该结论。 -/
theorem depAux_43 : ArithOrderReductionHypotheses_5 := fun _ _ _ h => ⟨depAux_64 h, depAux_57 h⟩
/-- 改写后证明该结论。 -/
theorem relativeInequalityAtDistCond : ArithOrderReductionHypotheses_4 := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine sm6.ForAllA.accCard (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hDecEq : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), ⟨relativeInequalityAt_27 h hDecEq.1.1 hDecEq.1.2.1 hDecEq.1.2.2 (fun _ => hDecEq.2), rfl⟩⟩,
      sm6.ForAllA.mono hfix (depAux_57 h)⟩
  | c ω γ =>
    have hDecEq : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h), hfix _ (relativeInequalityAt_28 h hDecEq.1 hDecEq.2.1
      (mulLePow_121 h hDecEq.2.2.1 (hDecEq.2.2.2.trans hk)))⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
/-- 化简后证明该结论。 -/
theorem hokRelativeInequalityAt : ArithOrderReductionHypotheses_6 := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : RelativeAt T, RelativeAt.SrLam T m a ∧ RelativeAt.DistH T a → RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨sm6.ForAllA.mono hfix (depAux_64 h),
    ⟨relativeInequalityAt_27 h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, sm6.ForAllA.mono hfix (depAux_57 h)⟩
end Arithmetic.E.AtomRulesTh
end
end

/- P.M46796 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 验证l.sum的上界。 -/
theorem sumBound_68 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (sumBound_68 l x hx).trans (Nat.le_add_left _ _)
/-- 验证l.map的上界。 -/
theorem sumBound_67 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sumBound_67 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 验证l.flatMap的上界。 -/
theorem flatMapLeSum {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMapLeSum g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
/-- 由多项式不等式推出ArithCond_146。 -/
theorem rulesForAllData : ArithCond_146 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hMaxEqEq : ∀ r ∈ T.rules, (up T s true r.S).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hForAllDataEq_2 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).ForAllA (RelativeAt.SrLam T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hForAllDataEq_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hRules_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).ForAllA (RelativeAt.SrLam T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hallAux : ∀ x ∈ unifEqRoot T s, x.ForAllA (RelativeAt.SrLam T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hMaxEqEq r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_2 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hForAllDataEq_3 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hMaxEqEq r hr, hRules_2 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hupAux : ∀ (b : Bool) x, saMvP2 (up T s b x) ≤ c * saMvP2 x := fun b x => hW T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ c * (3 * saMvP2 (r.K T.o)) := by
    intro r hr
    have hS1 : saMvP2 (up T s true r.S) ≤ c := by simpa [SmRules.S, saMvP2] using hupAux true r.S
    have hK := hupAux false (r.K T.o)
    have hplAux : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          saMvP2).sum ≤ (r.pl.map fun f => c * (saMvP2 f.P + 1 + 1 + 1)).sum := by
      refine flatMapLeSum _ _ _ r.pl fun f _ => ?_
      have h1 := hupAux false f.P
      have h2 : saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [saMvP2] using hupAux true (.atom (.t r.z {f.ϖ} r.θ))
      show saMvP2 (up T s true r.S) + saMvP2 (up T s false f.P) +
        (saMvP2 (up T s true r.S) + saMvP2 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have htLeRk := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => saMvP2 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (saMvP2 f.P + 1)).sum :=
      sumBound_67 _ _ r.pl fun f _ => by
        have := APF.PPM.WittGeo.oneBd17 f.P
        omega
    rw [List.sum_map_mul_left] at hplAux htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * saMvP2 (r.K T.o) = c + c * (r.pl.map fun f => saMvP2 f.P + 1).sum := by rw [htLeRk]; ring
    have e0 : saMvP2 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        saMvP2 (up T s true r.S) + saMvP2 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have coeff52 : ((unifEqRoot T s).map saMvP2).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMapLeSum _ saMvP2 (fun r => c * (3 * saMvP2 (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * saMvP2 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((unifEqRoot T s).map saMvP2).sum ≤ c * 3 * (T.rules.map fun r => saMvP2 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hallAux x hx, (sumBound_68 _ _ (List.mem_map_of_mem hx)).trans coeff52⟩, coeff52, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ unifEqRoot T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M42227 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 由定义得ForAllA的等价刻画。 -/
theorem forAllDataIff_2 {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
/-- 用归纳法证明saMvP2的上界。 -/
theorem accCardLeMul {α β : Type} (g : α → sm6 β) (c : ℕ) (hg : ∀ a, saMvP2 (g a) ≤ c) (x : sm6 α) :
    saMvP2 (x.accCard g) ≤ c * saMvP2 x := by
  induction x with
  | atom a => simpa [sm6.accCard, saMvP2] using hg a
  | sup x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [sm6.accCard, saMvP2]
    rw [Nat.mul_add]
    exact Nat.add_le_add ih ih'
/-- 由整数约束推出saMvP2恒等式。 -/
theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 由整数约束推出saMvP2恒等式。 -/
theorem submEqSum_5 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm118 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm118]
  | a :: l => by
    have ih := submEqSum_5 x₀ l
    simp only [sm6.sm118] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
/-- 验证l.map恒等式。 -/
theorem submEq_124 {α β : Type} (f : β → α) :
    ∀ l : List β, ((l.map fun b => sm6.atom (f b)).map saMvP2).sum = l.length
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, submEq_124 f l, saMvP2]
    omega
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : UFRep) {V : Type} [Zero V]
/-- 逐点验证saMvP2的上界。 -/
theorem depLeMax : saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) ≤ 2 * max (Fintype.card (G.InrD dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (G.InrD dep))
  rw [Finset.card_univ] at hlen
  unfold G.UFRep.M
  split
  · simp only [saMvP2]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [submEqSum_5, List.map_map]
    have hfunCore : (saMvP2 ∘ G.UFRep.dep7 dep s (V := V) : G.InrD dep → ℕ) = fun _ => 2 := funext fun _ => rfl
    rw [hfunCore, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : saMvP2 (G.UFRep.dep7 dep s β : sm6 (G.DepTight dep V)) = 2 := rfl
    rw [h2]
    omega
/-- 由整数约束推出saMvP2恒等式。 -/
theorem depEq_56 : saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + Fintype.card (G.InrD dep) := by
  have h := sumEq_49 (sm6.atom (G.UFRep.evRange dep s 1 1 : G.DepTight dep V))
    ((Finset.univ : Finset (G.InrD dep)).toList.map fun β => sm6.atom (G.UFRep.intE dep β (s.A + s.ε * s.N)))
  rw [submEq_124, Finset.length_toList, Finset.card_univ] at h
  show saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + saMvP2 (sm6.sm45 _ _) = _
  rw [h]
  simp only [saMvP2]
  omega
/-- 由定义得saMvP2恒等式。 -/
theorem depEq_70 (a : Arithmetic.IhCases ι V) : saMvP2 (G.UFRep.S dep s a) =
    saMvP2 (G.UFRep.M dep s : sm6 (G.DepTight dep V)) + 1 + saMvP2 (G.UFRep.psIdl dep s : sm6 (G.DepTight dep V)) := by
  cases a <;> rfl
/-- 由整数约束推出saMvP2的上界。 -/
theorem depLeMax_2 (a : Arithmetic.IhCases ι V) :
    saMvP2 (G.UFRep.S dep s a) ≤ 5 * max (Fintype.card (G.InrD dep)) 1 + 2 := by
  rw [depEq_70, depEq_56]
  have h1 := depLeMax dep s (V := V)
  have h2 : Fintype.card (G.InrD dep) ≤ max (Fintype.card (G.InrD dep)) 1 := le_max_left _ _
  omega
/-- 用外延性验证基数的上界。 -/
theorem cardBound_46 (n : ℕ) (h : ∀ l, dep l ≤ n) : Fintype.card (G.InrD dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (G.InrD dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v : G.InrD dep => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (h _)⟩ : Fin n)))
      (by
        intro v w hvw
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
        exact Subtype.ext (Prod.ext hvw.1 hvw.2))
  simpa [Fintype.card_prod, Fintype.card_fin] using hc
end UFRep
/-- 由整数约束推出该结论。 -/
theorem cardDep : ArithOrderReductionHypotheses_7 := by
  intro T s m h b x
  have hk := h.wf.card
  have hAddBound_18 : Fintype.card (G.InrD T.dep) ≤ m ^ 2 := by
    have h1 := cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
    have h2 : Fintype.card T.ι * T.n ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
    rw [sq]
    exact h1.trans h2
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hm2Aux : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hS : ∀ a : Arithmetic.IhCases T.ι T.V,
      saMvP2 (G.UFRep.S (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)) ≤ 7 * m ^ 2 := by
    intro a
    have h3 := depLeMax_2 (V := Pt T) T.dep s (G.ptA (fun v => ((v, b) : Pt T)) a)
    have h4 : max (Fintype.card (G.InrD T.dep)) 1 ≤ m ^ 2 := max_le hAddBound_18 hm2Aux
    generalize m ^ 2 = M at *
    omega
  exact accCardLeMul _ _ hS x
/-- 改写后证明ArithRulesCond_3。 -/
theorem ruleUnfold : ArithRulesCond_3 := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Arithmetic.SmRules.K at hK
  rw [sm6.forAllD] at hK
  refine ⟨?_, fun f hf => ?_⟩
  · unfold Arithmetic.SmRules.K
    rw [sumEq_49, List.map_map]
    rfl
  · have hf' := (forAllDataIff_2 _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
    exact ⟨hf'.1, ((sm6.atomIff _ _).1 hf'.2).1⟩
end Arithmetic.E.AtomRulesTh
end
end
