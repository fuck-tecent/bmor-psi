import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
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

/- P.M03253 -/
/- 在给定相对次数下比较各项的误差。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_7
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由aeval_X推出degNeEval恒等式。 -/
lemma sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _
omit [Fact p.Prime] in
/-- 由aeval_C推出和式恒等式。 -/
lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    degNeEval p m J (C s : psIdl S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _
/-- 改写后证明degNeEval恒等式。 -/
lemma sumEq_25 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m B (degNeEval p m J P) = degNeEval p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (degNeEval p m B).comp (degNeEval p m J) = degNeEval p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, sumEq_35, sumEq_35, map_sum]
    simp only [map_mul, coeffEqZero_3, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [sumEq_35]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h
omit [Fact p.Prime] in
/-- 化简后证明degNeEval恒等式。 -/
lemma mvPolyEq_28 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) :
    (degNeEval p m J P).map f = degNeEval p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (degNeEval p m J).toRingHom =
      (degNeEval p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeffEqZero_3,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sumEq_35,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h
/-- 改写后证明ev恒等式。 -/
lemma sfE {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : Pt p ι S) (Q : psIdl K dep) :
    f (ev K dep z Q) = ev K dep (Pt.map (f : S →+* S') z) Q := by
  simp only [APF.PPM.WCP.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
/-- 逐点验证shift恒等式。 -/
lemma shiftEqAlgebraMap {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (Pt.map (f : S →+* S') x) Q := by
  have h := sfE (MvPolynomial.mapAlgHom (σ := inrE fun _ : ι => m + 1) f)
    (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : Pt.map ((MvPolynomial.mapAlgHom (σ := inrE fun _ : ι => m + 1) f :
      psIdl S (fun _ : ι => m + 1) →ₐ[K] psIdl S' fun _ : ι => m + 1) :
      psIdl S (fun _ : ι => m + 1) →+* psIdl S' fun _ : ι => m + 1)
      (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) =
      Pt.map (C : S' →+* psIdl S' fun _ : ι => m + 1) (Pt.map (f : S →+* S') x) + aevalId p _ S' := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, APF.PPM.WCP.aevalId, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]
omit [Fact p.Prime] in
/-- 用外延性验证zRange恒等式。 -/
lemma coeffMapCoeffWeightedHomogeneousEq {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : psIdl S fun _ : ι => m + 1) : (zRange p m w P).map f = zRange p m w (P.map f) := by
  classical
  ext a
  simp only [zRange, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp
omit [Fact p.Prime] in
/-- 由ha推出HermiteH。 -/
lemma subE7 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : psIdl S fun _ : ι => m + 1} (h : HermiteH p m w P) : HermiteH p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)
/-- 用外延性验证shift恒等式。 -/
lemma shiftEq_4 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : Pt p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : MatCoeffCarrier K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply APF.PPM.WCP.evalId5L
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [Pt.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
lemma evalEqInr {ι S : Type} [CommRing S] (v : inrE fun _ : ι => m + 1) :
    (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold APF.PPM.WCP.aevalId
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
lemma depEqMonomial {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : ProjH fun _ : ι => m + 1) :
    ev K _ (aevalId p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [APF.PPM.WCP.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (evalEqInr (p := p) v)
/-- 改写后证明系数恒等式。 -/
lemma mvPolyEqCoeff_2 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : MatCoeffCarrier K (m + 1) ι) (a : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := eval10 (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x) (aevalId p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [APF.PPM.WCP.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, depEqMonomial, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [pderiv2, h, map_zero]
/-- 改写后证明所需的b存在。 -/
lemma supportBound_5 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, domDeg p a l ≤ domDeg p b l := by
  intro a ha
  rw [mem_support_iff, mvPolyEqCoeff_2] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := add12 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩
/-- 逐点验证系数恒等式。 -/
lemma coeffEqConstantCoeff_5 {ι K : Type} [Field K] (Q : MatCoeffCarrier K (m + 1) ι)
    (a : ProjH fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : Pt p ι K) Q = Q := by
    have h0 : Pt.map (C : K →+* psIdl K fun _ : ι => m + 1) (0 : Pt p ι K) + aevalId p _ K =
        aevalId p _ K := by
      funext l
      simp [Pt.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [APF.PPM.WCP.ev]
    congr 2
    funext v
    exact evalEqInr v
  have h2 := mvPolyEqCoeff_2 (p := p) (m := m) (0 : Pt p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [APF.PPM.WCP.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl
omit [Fact p.Prime] in
/-- 分情形证明幂的上界。 -/
lemma xBound {ι : Type} [DecidableEq ι] (a : ProjH fun _ : ι => m + 1)
    (v : inrE fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ domDeg p a v.1.1 := by
  classical
  rw [domDeg, Finsupp.weight_apply, Finsupp.sum]
  by_cases hvAux : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) hvAux)
    simp
  · rw [Finsupp.notMem_support_iff.mp hvAux, zero_mul]
    exact Nat.zero_le _
/-- 用反证法证明所需的w存在。 -/
lemma shiftNeZero {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (Q : MatCoeffCarrier K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, HermiteH p m w (shift p m x Q) ∧ zRange p m w (shift p m x Q) ≠ 0 := by
  classical
  have hNeA : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (domDeg p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := add12 ha'
      have hle : domDeg p I ≤ domDeg p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have hgeAux := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, domDeg p a' l = 0 := by
        intro l
        have h1 := hgeAux l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra hvAux
      have h1 := xBound (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero hvAux) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hvAux
      omega
    have nextCoeffAux : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeffEqConstantCoeff_5 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, hahnEqPS]
    rw [mvPolyEqCoeff_2, nextCoeffAux] at h1
    simp only [APF.PPM.WCP.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hNeA)
  obtain ⟨a₀, ha₀, hminAux⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a₀,
    fun a ha => hminAux a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : psIdl Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [hahnEqPS] at h1
  rw [zRange, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1
omit [Fact p.Prime] in
/-- 改写后证明属于domDeg。 -/
lemma sumEqFinsupp_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : ProjH dep)
    (U : Finset ι) :
    ∑ k ∈ U, domDeg p a k =
      Finsupp.weight (fun v : inrE dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
omit [Fact p.Prime] in
/-- 化简后证明Finsupp.weight恒等式。 -/
lemma finsupp10 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 改写后证明Finsupp.weight的上界。 -/
lemma finsuppLeAdd {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)
/-- 用归纳法证明Finsupp.weight的上界。 -/
lemma finsuppLeMul {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := finsuppLeAdd ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]
/-- 用归纳法证明Finsupp.weight的上界。 -/
lemma supportLeSum_2 {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact finsuppLeAdd ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha
/-- 改写后证明所需的b存在。 -/
lemma supportLeSum {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (degNeEval p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, domDeg p a k ≤ ∑ l ∈ V, domDeg p b l := by
  classical
  set elimInr_90 : inrE (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set hOneLtEq : inrE (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : inrE (fun _ : ι => m + 1), ∀ a ∈ (degNeEval p m J (X v)).support,
      Finsupp.weight elimInr_90 a ≤ hOneLtEq v := by
    intro v a ha
    simp only [degNeEval, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have hz0Aux := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst hz0Aux
    rw [zero_add]
    erw [finsupp10]
    simp only [elimInr_90, hOneLtEq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have hmonAux : ∀ (b : ProjH fun _ : ι => m + 1) (c : S), ∀ a ∈ (degNeEval p m J (monomial b c)).support,
      Finsupp.weight elimInr_90 a ≤ Finsupp.weight hOneLtEq b := by
    intro b c a ha
    simp only [degNeEval, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (psIdl S fun _ : κ => m + 1) c).support, Finsupp.weight elimInr_90 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := supportLeSum_2 elimInr_90 b.support (fun v => (degNeEval p m J (X v)) ^ b v) (fun v => b v * hOneLtEq v)
      (fun v _ => finsuppLeMul elimInr_90 (hX v) (b v))
    have := finsuppLeAdd elimInr_90 h1 (by simpa [Finsupp.prod, degNeEval] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sumEqFinsupp_2, sumEqFinsupp_2]
  exact hmonAux b _ a hab
/-- 整理多项式得idlEqP恒等式。 -/
lemma depE {ι : Type} [Fintype ι] [DecidableEq ι] (I : ProjH fun _ : ι => m + 1) :
    idlEqP p (1 : ι → ℝ) I = ((∑ i, domDeg p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, domDeg p I i) = ∑ i ∈ Finset.univ, domDeg p I i from rfl, sumEqFinsupp_2]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring
/-- 改写后证明w'。 -/
lemma polynomialAeval {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
/-- 改写后证明Finsupp.weight恒等式。 -/
lemma finsuppEqW {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : psIdl S fun _ : ι => m + 1) :
    ∀ a ∈ (degNeEval p m J (zRange p m w P)).support,
      Finsupp.weight (fun v => depAux_2 p m v.1.2) a = w := by
  intro a ha
  have hom := polynomialAeval
    (w := fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)
    (w' := fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)
/-- 逐点定义homOfLECore。 -/
def homOfLECore (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    inrE (fun _ : μ => m + 1) → inrE (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩
/-- 用外延性验证Function.Injective。 -/
lemma injectiveHomOfLE (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (homOfLECore m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [homOfLECore, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2
omit [Fact p.Prime] in
/-- 改写后证明degNeEval恒等式。 -/
lemma renameEq_8 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : psIdl S fun _ : μ => m + 1) :
    degNeEval p m (fun i j => a (e.symm i) (e.symm j)) (rename (homOfLECore m e) P) =
      rename (homOfLECore m e) (degNeEval p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [degNeEval, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [homOfLECore]
  · exact (rename_X (R := S) (homOfLECore m e) (⟨(k, v.1.2), v.2⟩ : inrE fun _ : μ => m + 1)).symm
omit [Fact p.Prime] in
/-- 用归纳法证明domDeg恒等式。 -/
lemma finsupp31 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : ProjH fun _ : μ => m + 1) (i : μ) :
    domDeg p (Finsupp.mapDomain (homOfLECore m e) I) (e i) = domDeg p I i := by
  unfold domDeg
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [homOfLECore]
/-- 逐点验证系数恒等式。 -/
lemma coeffEq_82 (hT : FromBlocksDetCond) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : psIdl S fun _ : μ => m + 1)
    (I : ProjH fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => domDeg p I' (e.symm i)) ≤
      toLex (fun i => domDeg p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I := by
  classical
  have htwAux : ∀ J : ProjH fun _ : μ => m + 1,
      domDeg p (Finsupp.mapDomain (homOfLECore m e) J) = fun i => domDeg p J (e.symm i) := by
    intro J
    funext i
    simpa using finsupp31 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (homOfLECore m e) P) (Finsupp.mapDomain (homOfLECore m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [renameEq_8, coeff_rename_mapDomain _ (injectiveHomOfLE m e),
      coeff_rename_mapDomain _ (injectiveHomOfLE m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [finsupp31]
  · intro I' hI'
    rw [support_rename_of_injective (injectiveHomOfLE m e), Finset.mem_image] at hI'
    obtain ⟨J, hJA, rfl⟩ := hI'
    rw [htwAux, htwAux]
    exact hI J hJA
  · intro i j hij
    apply ha
    simpa using hij
/-- 由coeffEq_82推出系数恒等式。 -/
lemma coeffEq_30 (hT : FromBlocksDetCond) {r' r : ℕ} {S : Type} [CommRing S]
    (P : psIdl S fun _ : Fin r' ⊕ Fin r => m + 1) (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => domDeg p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => domDeg p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I :=
  coeffEq_82 hT finSumFinEquiv P I a hI ha
end Helpers
end Arithmetic.V.SubIffFam.PrimeCharPCond_7
end
end
end

/- P.M42994 -/
/- 在给定相对次数下比较各项的误差。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_7
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 按条件分段定义elimCoeff_2。 -/
def elimCoeff_2 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : Pt p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0
/-- 逐点定义denAux。 -/
def denAux (K σ : Type) [Field K] (r' r : ℕ) :
    Pt p (σ ⊕ Fin r) (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => aevalId p _ K (.inl l)
/-- 逐点定义wittVector_54。 -/
def wittVector_54 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => aevalId p _ K (.inr la)
/-- 由degNeEval构造elimCoeffDen。 -/
def elimCoeffDen (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
    (zRange p m w (shift p m (denAux K σ r' r) Q))).coeff I
/-- 逐点验证ev恒等式。 -/
lemma elimAux_42 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : Pt p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      (degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((aevalId p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (aevalId p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : inrE fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact APF.PPM.WCP.depEqCoeff (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k)) =
      elimCoeff_2 x ν := by
    funext l k
    rcases k with a | k
    · simp only [elimCoeff_2, Sum.elim_inl, denAux, wittVector_54, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [elimCoeff_2, Sum.elim_inr, denAux, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (Pt.map (φ : _ →+* Ω) (denAux (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shiftEq_4 (fun l j hj => ?_) Q
    simp only [Pt.map, denAux, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      ((degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
        (zRange p m w (shift p m (denAux K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, mvPolyEq_28, coeffMapCoeffWeightedHomogeneousEq, shiftEqAlgebraMap φ, hshift, hcols]
/-- 改写后证明属于smDep。 -/
lemma fMemDep {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : psIdl K dep} (hf : f ∈ smDep p dep K 1 γ) : f ∈ smDep p dep K 1 γ' := by
  rw [depIffSupp] at hf ⊢
  exact fun a ha => (hf a ha).trans h
omit [Fact p.Prime] in
/-- 改写后证明idlEqP非负。 -/
lemma valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ idlEqP p (1 : ι → ℝ) a := by
  rw [idlEqP, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, natBd, nsmul_eq_mul]
    positivity
/-- 改写后证明属于smDep。 -/
lemma depMembership_2 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  rw [depIffSupp]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : psIdl K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [idlEqP]
/-- 用归纳法证明属于smDep。 -/
lemma powMemDep_4 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : psIdl K dep}
    (hf : f ∈ smDep p dep K 1 γ) (n : ℕ) : f ^ n ∈ smDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_2
  | succ n ih =>
    rw [pow_succ]
    have := mulDep ih hf
    convert this using 2
    push_cast
    ring
/-- 清分母后证明属于smDep。 -/
lemma addMemPow_2 {ι K : Type} [CommRing K] (v : inrE fun _ : ι => m + 1)
    (hvAux : v.1.2 = 0) : (X v : psIdl K fun _ : ι => m + 1) ∈ smDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [depIffSupp]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, natBd, hvAux,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl
/-- 改写后证明属于smDep。 -/
lemma coeffMemDep {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : psIdl (psIdl K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ smDep p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ smDep p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ smDep p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulDep (hF _) (hG _)
/-- 改写后证明属于smDep。 -/
lemma depMembership_27 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : psIdl (psIdl K dep) fun _ : κ => m + 1).coeff b ∈ smDep p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact depMembership_2
  · exact Submodule.zero_mem _
/-- 用归纳法证明属于smDep。 -/
lemma coeffMemDep_2 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : psIdl (psIdl K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ smDep p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ smDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_27 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeffMemDep ih hF b
    convert this using 2
    push_cast
    ring
/-- 用归纳法证明属于smDep。 -/
lemma coeffMemDep_3 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → psIdl (psIdl K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ smDep p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ smDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_27 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffMemDep (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
/-- 用外延性验证属于smDep。 -/
lemma denAux_5 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : psIdl K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ smDep p _ K 1 γ) :
    ev K _ (denAux (p := p) (m := m) K σ r' r) f ∈ smDep p _ K 1 γ := by
  let φ : (inrE fun _ : σ ⊕ Fin r => m + 1) →
      inrE fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (denAux (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (denAux (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [APF.PPM.WCP.depEqCoeff, rename_X]
      simp only [denAux, APF.PPM.WCP.aevalId, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, depIffSupp]
  rw [depIffSupp] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl
/-- 由多项式不等式推出属于smDep。 -/
lemma coeffMemMvPoly {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : psIdl K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, domDeg p b l ≤ (d + 1) * p ^ m)
    (a : ProjH fun _ : ι => m + 1) :
    APF.PPM.WCP.D p K a Q ∈
      smDep p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - idlEqP p 1 a) := by
  rw [depIffSupp]
  intro c hc
  obtain ⟨b, hb, htwAux⟩ := add12 hc
  rw [depE, depE]
  have hsum : ∑ i, domDeg p b i = ∑ i, domDeg p c i + ∑ i, domDeg p a i := by
    rw [htwAux]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, domDeg p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (domDeg p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, domDeg p c i : ℕ) : ℝ) + ((∑ i, domDeg p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith
/-- 改写后证明属于smDep。 -/
lemma aevalEqMemPow {ι K : Type} [Field K] (i : ι) :
    (aevalId p (fun _ : ι => m + 1) K i).coeff 0 ∈ smDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (aevalId p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [APF.PPM.WCP.aevalId, WittVector.coeff_mk]
  rw [this]
  exact addMemPow_2 _ rfl
/-- 由线性关系推出属于smDep。 -/
lemma elimCoeffDen_4 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k ∈
      smDep p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mulDep (aevalEqMemPow (p := p) (m := m) (K := K) (Sum.inl l))
      (aevalEqMemPow (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine fMemDep (le_of_eq ?_) this
    ring
  · simp only [elimCoeff_2, Sum.elim_inr]
    split_ifs
    · refine fMemDep ?_ (aevalEqMemPow (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _
omit [Fact p.Prime] in
/-- 改写后证明属于smDep。 -/
lemma depMembership_24 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : psIdl K dep}
    (hc : c ∈ smDep p dep K 1 γ) (w : inrE fun _ : κ => m + 1) (b : ProjH fun _ : κ => m + 1) :
    (C c * X w : psIdl (psIdl K dep) fun _ : κ => m + 1).coeff b ∈ smDep p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _
/-- 清分母后证明属于smDep。 -/
lemma elimCoeffDen_2 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : inrE fun _ : σ ⊕ Fin r => m + 1) (b : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : psIdl _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      smDep p _ K 1 (2 * natBd p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => depMembership_24 ?_ _ _
  refine fMemDep (le_of_eq ?_) (powMemDep_4 (elimCoeffDen_4 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp
/-- 由线性关系推出属于smDep。 -/
lemma elimCoeffDen_3 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : psIdl (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ smDep p _ K 1 (θ - idlEqP p 1 a)) (hdegAux : ∀ a ∈ F.support, idlEqP p 1 a ≤ θ)
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    (degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
      F).coeff I ∈
      smDep p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [degNeEval, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprodA := coeffMemDep_3 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * natBd p v))
    (fun v _ => coeffMemDep_2 (elimCoeffDen_2 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : psIdl _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      smDep p _ K 1 (θ - idlEqP p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeffMemDep hC hprodA I
  refine fMemDep ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * natBd p v) = 2 * idlEqP p 1 a := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := hdegAux a ha
  linarith
/-- 由线性关系推出属于smDep。 -/
lemma cardShift {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m)
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    elimCoeffDen (p := p) (m := m) K σ r' r w Q I ∈
      smDep p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have hValuePos_26 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      smDep p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - idlEqP p 1 a) := by
    intro a
    rw [zRange, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [mvPolyEqCoeff_2]
      exact denAux_5 (coeffMemMvPoly D Q hQ a)
    · exact Submodule.zero_mem _
  have hdegAux : ∀ a ∈ (zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).support,
      idlEqP p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have hNeA := mem_support_iff.mp ha
    have h := hF a
    rw [depIffSupp] at h
    obtain ⟨c, hc⟩ : ((zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hNeA (support_eq_empty.mp h)
    have := h c hc
    have := valNonneg32 (p := p) c
    linarith
  refine fMemDep ?_ (elimCoeffDen_3 _ hF hdegAux I)
  push_cast
  push_cast at hValuePos_26
  linarith
/-- 改写后证明degNeEval恒等式。 -/
lemma linearMapAux {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : degNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [degNeEval, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl
/-- 逐点验证degNeEval非零。 -/
lemma elimCoeffNeZero (hInv : PrimeCharPCond_13) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : HermiteH p m w (shift p m x Q)) (hslCore : HermiteCondCond p m K x fun l k => (x l).coeff 0 * A l k)
    (hspanA : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : zRange p m w (shift p m x Q) ≠ 0) :
    degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose bbA hAddEqMatrixEq hbbCore using fun l' : σ ⊕ Fin r => hspanA fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let sgEquiv3 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => hAddEqMatrixEq l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * hAddEqMatrixEq l' a - ∑ k', A (.inr k) k' * bbA l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => bbA l' k
  have binLam : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, elimCoeff_2 x ν l a * sgEquiv3 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := hbbCore l' s
      have hx0 := hx (.inl s)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgEquiv3, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * hAddEqMatrixEq l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * bbA l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * bbA l' k + ∑ a, (ν (.inl s, a)).coeff 0 * hAddEqMatrixEq l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgEquiv3, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    hslCore Ω (fun l l' => ∑ a, elimCoeff_2 x ν l a * sgEquiv3 a l') b
  have hfunCore : (fun l a => ∑ a', elimCoeff_2 x ν l a' * sgEquiv3 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (binLam l a).symm
  rw [hfunCore, Algebra.algebraMap_self, MvPolynomial.map_id, linearMapAux, ← sumEq_25, hT, map_zero] at key
  exact key
end Section
end Arithmetic.V.SubIffFam.PrimeCharPCond_7
end
end
end

/- P.M10519 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
open Arithmetic.V.SubIffFam.PrimeCharPCond_7
section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 以乘积定义inrSuccPos。 -/
def inrSuccPos {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    psIdl K fun _ : LeadCarrier ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀
/-- 清分母后证明属于smDep。 -/
private lemma depMembership_13 {ι : Type} {K : Type} [Field K] (v : inrE fun _ : ι => m + 1)
    (hvAux : v.1.2 = 0) (a : ℕ) :
    (X v : psIdl K fun _ : ι => m + 1) ^ a ∈ smDep p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [depIffSupp]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : inrE (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * natBd p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [natBd, hvAux, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)
/-- 用归纳法证明属于smDep。 -/
private lemma prodMemSubmDep_9 {ι κ : Type} {K : Type} [Field K] (v : κ → inrE fun _ : ι => m + 1)
    (hvAux : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : psIdl K fun _ : ι => m + 1) ^ b j) ∈
      smDep p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [depIffSupp]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : psIdl K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [idlEqP]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mulDep (depMembership_13 (p := p) (K := K) (v j) (hvAux j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this
/-- 整理多项式得属于smDep。 -/
private lemma renameMemSubmDep_3 {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : psIdl K fun _ : ι => m + 1} (hR : R ∈ smDep p _ K 1 γ) :
    (rename (fun v : inrE (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      inrE fun _ : ζ => m + 1)) R : psIdl K fun _ : ζ => m + 1) ∈ smDep p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := depIffSupp.1 hR
  refine depIffSupp.2 ?_
  have hinj : Function.Injective (fun v : inrE (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      inrE fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [idlEqP]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl
/-- 整理多项式得属于smDep。 -/
private lemma submDepCApply {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ smDep p _ K 1 γ) :
    inrSuccPos (m := m) c a b R₀ ∈ smDep p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : psIdl K fun _ : LeadCarrier ι r' r => m + 1) ∈ smDep p _ K 1 0 := by
    rw [depIffSupp]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [idlEqP]
  have h1 := mulDep (mulDep (mulDep hC (depMembership_13 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : inrE fun _ : LeadCarrier ι r' r => m + 1) rfl a))
    (prodMemSubmDep_9 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      inrE fun _ : LeadCarrier ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (renameMemSubmDep_3 (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1
omit [Fact p.Prime] in
/-- 改写后证明ev恒等式。 -/
private lemma algebraMapInr {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : psIdl K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : Pt p (LeadCarrier ι r' r) S) :
    ev K _ z (inrSuccPos (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold inrSuccPos
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact APF.PPM.WCP.depEqCoeff z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact APF.PPM.WCP.depEqCoeff z _
  · exact aeval_rename _ _ _
/-- 改写后证明属于smDep。 -/
private lemma depBound_11 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : psIdl K dep} (h : R ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : R ∈ smDep p dep K ω γ' := by
  rw [depIffSupp] at h ⊢
  exact fun a ha => (h a ha).trans hγ
/-- 由hNeA推出artinLSeriesFilter恒等式。 -/
private lemma algebraMapEq_37 {F : Type} [Field F] {artinLSeriesFilter b U E binaryPolySubIff_2 n1 n2A toNNRealSubm X colEqMemValRing BinaryPolyCore subIff ConstAlgebraMapMemCond submAux_31 : F}
    (hR : U * (submAux_31 * artinLSeriesFilter) = X * ConstAlgebraMapMemCond) (hMp : submAux_31 * subIff = E * n2A) (hMulEqOne_5 : E * binaryPolySubIff_2 = 1)
    (h12 : n1 * n2A = toNNRealSubm) (hP : colEqMemValRing * BinaryPolyCore = subIff) (hβ : b * toNNRealSubm * U = X * BinaryPolyCore)
    (hNeA : U * E * n2A * BinaryPolyCore ≠ 0) : artinLSeriesFilter = b * (binaryPolySubIff_2 * n1 * colEqMemValRing * ConstAlgebraMapMemCond) := by
  apply mul_left_cancel₀ hNeA
  linear_combination (-(U * BinaryPolyCore * artinLSeriesFilter)) * hMp + (BinaryPolyCore * subIff) * hR -
    (U * n2A * n1 * colEqMemValRing * BinaryPolyCore * b * ConstAlgebraMapMemCond) * hMulEqOne_5 - (U * b * ConstAlgebraMapMemCond * colEqMemValRing * BinaryPolyCore) * h12 -
    (U * b * ConstAlgebraMapMemCond * toNNRealSubm) * hP - (subIff * ConstAlgebraMapMemCond) * hβ
end Section
/-- 整理多项式得和式恒等式。 -/
private lemma sumEq_192 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- 用反证法证明ArithCond_52。 -/
theorem hspanCharP : ArithCond_52 := by
  intro hInv hNO hTypeAux_8 hIntegrableGtMul p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ hjacCore hx hslCore hν
    hspanA θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨hAevalGtElim, hSection_2, hQV, hLogLePow_11⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := shiftNeZero x Q hAevalGtElim
  have hT := elimCoeffNeZero hInv Q x A ν w hx hw hslCore hspanA hP
  set T := degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q)) with hTdef
  obtain ⟨I, hI, hIsMaximalEqIdeal_2⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => domDeg p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → elimCoeff_2 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, domDeg p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := supportLeSum _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold zRange at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := supportBound_5 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (hSection_2 c hc l))
  have hper : ∀ k : Fin r, domDeg p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' hNeA
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact hNeA (by simp [elimCoeff_2, hl]))
    simpa using this
  have coeff52 : ∑ i, domDeg p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (mvPolyWittVector p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have hAddEq_64 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w hQV
    (fun i j _ => by rw [hρ i]) hjacCore htan hw I hI
  have hlowAux : ∀ j : Fin r, l' * p ^ m ≤ domDeg p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => domDeg p I (.inr k))
      (Finset.mem_univ j)
    have hrestA : ∑ k ∈ Finset.univ.erase j, domDeg p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have hByEq_12 : idlEqP p 1 I ≤ θ := by
    rw [PrimeCharPCond_7.depE, div_le_iff₀ hpos]
    exact_mod_cast coeff52
  refine ⟨elimCoeffDen (p := p) (m := m) K σ r' r w Q I, cardShift D w Q hSection_2 I, ?_, ?_⟩
  · rw [elimAux_42]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ sectionAux he₀
  obtain ⟨R₀, hR₀, hPowEqPowMul_5⟩ := hIntegrableGtMul p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (hLogLePow_11 e ε N sectionAux) hByEq_12
  refine ⟨inrSuccPos (m := m) ((e₀ : K)⁻¹ ^ (∑ i, domDeg p I i)) (θ * p ^ m - ∑ a, domDeg p I (.inl a))
    (fun j => domDeg p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine depBound_11 (submDepCApply _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, domDeg p I (.inl a) + ∑ j, (domDeg p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (domDeg p I (.inr j) - l' * p ^ m) ≤ ∑ j, domDeg p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, domDeg p I (.inr j) ≤ ∑ i, domDeg p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, domDeg p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have hdivAux : (((θ * p ^ m - ∑ a, domDeg p I (.inl a) +
        ∑ j, (domDeg p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at hdivAux ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy gam_3 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', Pt.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have hsh : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := shiftEqAlgebraMap (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : HermiteH p m w (shift p m x' Q) := hsh ▸ subE7 _ hw
  have hwI := finsuppEqW (p := p) (m := m) (elimCoeff_2 x ν) w _ I hI
  have hR := hPowEqPowMul_5 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := gam_3
  choose indepCond hAddEqEq using hA1
  choose bjCore sectionAux_2 cjA sectionAux_4 hValuationDistinct_6 sectionAux_3 using hA2
  set E : Ω' := (e₀ : Ω') with hBallEq_2
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * sectionAux_2 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * cjA j i / π₀ (some j)) a) b
  let matA20 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * indepCond a' k) (fun j => E * bjCore j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (elimCoeff_2 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * matA20 k a := by
    funext l a
    have hCoeffEqAlgebraMap_2 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', Pt.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := hAddEqEq a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * indepCond a k) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      simp only [Fintype.sum_sum_type, elimCoeff_2, M, matA20, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := sectionAux_3 j l
      simp only at h
      have hSection : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * bjCore j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * sectionAux_2 j a +
            Sum.elim (fun _ => 0) (cjA j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [hCoeffEqAlgebraMap_2, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matA20]
        simp only [sumEq_192]
        ring
      · simp [Fintype.sum_sum_type, elimCoeff_2, M, matA20]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sumEq_192]
        ring
  have hlinAux : degNeEval p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (zRange p m w (shift p m x' Q)) =
      degNeEval p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, hsh, ← coeffMapCoeffWeightedHomogeneousEq,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw hslCore
        Ω' _ matA20, hTdef, mvPolyEq_28, sumEq_25]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, hValuationDistinct_6 j i (by rw [Fin.lt_def]; omega)]
  have htriAux := coeffEq_30 hTypeAux_8 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => hIsMaximalEqIdeal_2 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [hlinAux, htriAux, MvPolynomial.coeff_map] at hR
  have filter54 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at filter54
  rw [elimAux_42, algebraMapInr]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at filter54
  have hValueNeZero : ∀ o, π₀ o ≠ 0 := hπ
  have zMod_271 : ∑ a, domDeg p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ coeff52
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ domDeg p I i) * ∏ j, π₀ (some j) ^ domDeg p I (.inr j) =
      E ^ (∑ i, domDeg p I i) * π₀ none ^ (∑ a, domDeg p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ domDeg p I (.inr j) * π₀ (some j) ^ domDeg p I (.inr j) =
        E ^ domDeg p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, sectionAux_4, mul_one]
      field_simp [hValueNeZero (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine algebraMapEq_37 hR hMp (E := E ^ (∑ i, domDeg p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, domDeg p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel zMod_271]) ?_ filter54 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (domDeg p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ domDeg p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (hlowAux j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (hValueNeZero none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => hValueNeZero (some j)
end Arithmetic.V.SubIffFam
end
end
end
