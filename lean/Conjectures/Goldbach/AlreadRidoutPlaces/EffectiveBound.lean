import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.RationalRadicalInequality
import Conjectures.Goldbach.AlreadRidoutPlaces.ExplicitConstants
import Conjectures.Goldbach.AlreadRidoutPlaces.PolynomialConstants
import Conjectures.Goldbach.AlreadRidoutPlaces.RidoutProducts

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 从统一估计取出 Ridout 分量，并核对次数和精度对应的显式常数。 -/

/- P.M24323 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.KeyUnfoldConstantZero
   直接导入 P.M41319、P.M25128、P.M21151、P.M22917、P.M28862、P.M96778、P.M64656、P.M10435、P.M39392、P.M04727、P.M49727、P.M04607、P.M41514、P.M85739、P.M11013、P.M44553、P.M16407、P.M64804、P.M93580、P.M96789、P.M91422、P.M29870、P.M90438、P.M94886、P.M58770、P.M02504、P.M13869、P.M32421、P.M78530、P.M91274、P.M24891、P.M64528、P.M28021、P.M04231、P.M43862、P.M83465、P.M05637、P.M22961、P.M65000、P.M18306、P.M95937、P.M37779、P.M93182。-/
section
namespace Arithmetic.Roth
/-- 由 Witt 导子与系数非零条件组装所需的良好代数数据。 原名 w439130.v447140.w551244。-/
theorem assembleGoodData : quadraticNonvanishing :=
  quadraticGoodWitness WittDerivationOperator.existenceAtPoint WittDerivationOperator.changeDirection (WittDerivationOperator.chooseDirections WittDerivationOperator.weightProductDivides) WittDerivationOperator.provePrimeSupIdentity WittDerivationOperator.expansionAtPoint WittDerivationOperator.evaluateConstant
/-- 结合基、拉回非零性与子域条件得到平方根尺度的判据。 原名 w439130.v447140.w040601。-/
theorem assembleSqrtCriterion : selectQuadraticParameters :=
  deduceQuadraticParameters chooseQuadraticParameters proveQuadraticTransfer (WittDerivationOperator.controlBadPrimes WittDerivationOperator.weightProductDivides) assembleGoodData auxiliaryHomogeneousImage specializePrimePolynomial
    (proveDerivativeImage verifyCoordinateIdeal) proveWittVanishing binaryWittSpecialization exponentTruncation exceptionalCoprime proveMultiplicityGroups proveAxisDivisibility
/-- 汇集最小值、整数绝对值及模约化条件，建立多项式判据。 原名 w439130.v447140.w138499。-/
theorem assemblePolynomialCriterion : LocalToPositive :=
  assembleFormConditions combineGroupedHeights proveAxisDivisibility exceptionalCoprime exponentTruncation proveMultiplicityGroups groupedTruncationLog proveHeightBalance
end Arithmetic.Roth
end

/- P.M86714 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.ComputableCondition
   直接导入 P.M24323、P.M02091、P.M11013、P.M24449、P.M95229、P.M35427、P.M38481、P.M89663、P.M48624。-/
section
namespace Arithmetic.Roth
/-- 合并平方根尺度与辅助多项式估计，建立 Roth 论证所用的条件。 原名 w439130.v447140.w399955。-/
theorem assembleRothCriterion : TailBudget :=
  splitHeightCases tailScaling chooseTailParameters assembleSqrtCriterion quadraticThreshold
    (verifySliceRange (provePrimeSliceCount deriveSimplexCover weightedVolumeFormula)) assembleHeightCriterion controlBadPrimes auxiliaryPrimeWitness proveWittIdealCondition differentiateOrder
    homogeneousDescent homogeneousDivision verifyCoordinateIdeal auxiliaryHomogeneousImage specializePrimePolynomial (proveDerivativeImage verifyCoordinateIdeal) nonzeroAfterReduction
/-- 从基数预算导出多项式辅助结论与含参数的 Ridout 界。 原名 w439130.v447140.w925279。-/
theorem ridoutAndAuxiliaryBounds {B : ℕ → ℕ} (hB : UniformVanishing B) :
    TruncatedFamily (binaryHeightBudget B) ∧ OutsideFamily (binaryHeightBudget B) ∧ SupportedFamily (binaryHeightBudget B) ∧ RidoutWith (ridoutBound (binaryHeightBudget B)) ∧
      RadicalForPrecision (cubicBound (binaryHeightBudget B)) :=
  ridoutWith hB assembleRothCriterion assemblePolynomialCriterion normalizeHeightEstimate allowExcludedPrimes transferSupportedForm packageRidoutThreshold
    (applyCubicEstimate binaryCubicSquarefree) combineAdmissibility
end Arithmetic.Roth
end

/- P.M51623 → P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
   直接导入 P.M95433、P.M02305、P.M45407、P.M98521、P.M58664、P.M06835、P.M57735、P.M67847、P.M13117、P.M22244、P.M09154、P.M54064、P.M21659、P.M61166、P.M11490、P.M66485、P.M12751、P.M42666、P.M27662、P.M70476、P.M63021。-/
section
namespace Arithmetic
/-- 结合提升判据与宽度估计，给出整系数素数消失判据的统一规模。 原名 w439130.w873140.w794403。-/
theorem AbcPoly.uniformIntegerVanishing : RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7) :=
  AbcPoly.uniformPrimeVanishing_of_lifting_inputs @AbcPoly.prCoeff @E.WidthExpThry.ar60
end Arithmetic
end

/- P.M79380 → P.AbcPolynomialMethod.TowerConstants.SizeMvPolynomial
   直接导入 P.M51623、P.M26213、P.M74175。-/
section
namespace Arithmetic.DepZMODTheory
open E
/-- 取以二为底、指数为八十次多项式的幂作为统一消失规模。 原名 w439130.v823908.v088870。-/
def vanishingBudget (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80
/-- 在层深与阶段数均不超过次数参数时，用单参数界控制复合规模函数。 原名 w439130.v823908.w366352。-/
theorem dominateTower {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    AbcPoly.towerSz AbcPoly.ar7 k s n k ≤ vanishingBudget k := by
  have expE : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (AbcPoly.towerBinaryBound (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)) h₁)).trans_eq (by ring)
/-- 放宽统一判据的两项规模，得到同一显式函数控制的素数消失结论。 原名 w439130.v823908.w488247。-/
theorem explicitUniformVanishing : UniformVanishing vanishingBudget := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (AbcPoly.uniformIntegerVanishing ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (dominateTower hn hnk hs) (dominateTower hn hnk hs)
end Arithmetic.DepZMODTheory
end

/- P.M49544 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.Poly
   直接导入 P.M79380、P.M96925。-/
section
namespace Arithmetic.D.ExplicitConstantsFormImpl
/-- 表示自然数 a 不超过 (y+2) 的 e 次幂。 原名 w439130.D.w363232.Poly。-/
def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
/-- 表示 a ≤ 2^((y+2)^e)，其中 e 控制指数的次数。 原名 w439130.D.w363232.w623612。-/
def ExpBound (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e
variable {y e e' a b : ℕ}
/-- 放宽次数保持多项式上界。 原名 w439130.D.w363232.Poly.mono。-/
theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
/-- 将常数的估计写成统一的多项式上界。 原名 w439130.D.w363232.Poly.const。-/
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
/-- 两个多项式上界相乘时次数相加。 原名 w439130.D.w363232.Poly.mul。-/
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
/-- 两个多项式上界相加时取较大次数再加一。 原名 w439130.D.w363232.Poly.add。-/
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
/-- 自然数截断减法不增大被减数的多项式上界。 原名 w439130.D.w363232.Poly.v121055。-/
theorem Poly.subLe (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
/-- 取 b 次幂把多项式界的次数乘以 b。 原名 w439130.D.w363232.Poly.pow。-/
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
/-- 从 a 的多项式界得到 2 的 a 次幂的指数界。 原名 w439130.D.w363232.Poly.w476123。-/
theorem Poly.twoPowBound (h : Poly y e a) : ExpBound y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
/-- 用同次数的指数界放宽多项式界。 原名 w439130.D.w363232.Poly.w986759。-/
theorem Poly.toExpBound (h : Poly y e a) : ExpBound y e a := Nat.lt_two_pow_self.le.trans h.twoPowBound
/-- 放宽次数保持指数上界。 原名 w439130.D.w363232.w623612.mono。-/
theorem ExpBound.mono (h : ExpBound y e a) (he : e ≤ e') : ExpBound y e' a := h.trans (Poly.twoPowBound (Poly.mono le_rfl he))
/-- 两个指数上界相乘时指数多项式取较大次数加一。 原名 w439130.D.w363232.w623612.mul。-/
theorem ExpBound.mul (h : ExpBound y e a) (h' : ExpBound y e' b) : ExpBound y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).twoPowBound
/-- 用较大次数加一控制两个指数上界之和。 原名 w439130.D.w363232.w623612.add。-/
theorem ExpBound.add (h : ExpBound y e a) (h' : ExpBound y e' b) : ExpBound y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (ExpBound.mul (y := y) le_rfl le_rfl)
/-- 自然数截断减法保持被减数的指数上界。 原名 w439130.D.w363232.w623612.v121055。-/
theorem ExpBound.subLe (h : ExpBound y e a) : ExpBound y e (a - b) := (Nat.sub_le _ _).trans h
/-- 底数有指数界且幂次有多项式界时，合成的次数为二者之和。 原名 w439130.D.w363232.w623612.pow。-/
theorem ExpBound.pow (h : ExpBound y e a) (h' : Poly y e' b) : ExpBound y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').twoPowBound
end Arithmetic.D.ExplicitConstantsFormImpl
namespace Arithmetic.D
end Arithmetic.D
end

/- P.M59793 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.RidoutExplicit
   直接导入 P.M86714、P.M49544。-/
section
namespace Arithmetic.Roth
/-- 用次数 d 和精度参数 t 给出题面所定的显式常数。 原名 w439130.v447140.w121076。-/
def ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000
/-- 由系数范数至少为一推出其对数非负。 原名 w439130.v447140.w793198。-/
theorem logCoeffNonneg (f : Polynomial ℤ) : 0 ≤ Real.log (coefficientNorm f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [coefficientNorm, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi
/-- 增大次数至少为二时的常数保持 Ridout 结论。 原名 w439130.v447140.w363436。-/
theorem ridoutWithMono {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : RidoutWith C) :
    RidoutWith C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := logCoeffNonneg f
    have h₂ : 0 ≤ logSum S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY
/-- 将内部参数加一控制在 d+t 对应的三十次多项式界以内。 原名 w439130.v447140.w261784。-/
theorem parameterDegreeBound (d t : ℕ) : D.ExplicitConstantsFormImpl.Poly (d + t) 30 (baseDegree (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t) + 1) := by
  have logLtInput : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.ExplicitConstantsFormImpl.Poly (d + t) 1 d := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsFormImpl.Poly (d + t) 1 t := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsFormImpl.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta baseDegree binaryLogScale linearPrecision
  apply D.ExplicitConstantsFormImpl.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsFormImpl.Poly.add | apply D.ExplicitConstantsFormImpl.Poly.mul | apply D.ExplicitConstantsFormImpl.Poly.subLe
        | apply D.ExplicitConstantsFormImpl.Poly.pow | apply D.ExplicitConstantsFormImpl.ExpBound.add | apply D.ExplicitConstantsFormImpl.ExpBound.mul | apply D.ExplicitConstantsFormImpl.ExpBound.subLe
        | apply D.ExplicitConstantsFormImpl.ExpBound.pow | apply D.ExplicitConstantsFormImpl.Poly.toExpBound
        | exact D.ExplicitConstantsFormImpl.Poly.const 1 (by decide) | exact D.ExplicitConstantsFormImpl.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsFormImpl.Poly.const 5 (by decide)
  decide
/-- 用底数 2d+4 与次数 24(t+1)²+2 控制中间的二次幂。 原名 w439130.v447140.w460085。-/
theorem intermediatePowerBound (d t : ℕ) : 2 ^ (2 * (binaryLogScale (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  -- 先由整数对数的定义控制首个幂，再拆出指数中的常数二。
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (binaryLogScale (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : binaryLogScale (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold binaryLogScale; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)
/-- 在放大的自变量下给出迭代平方所得尺度的三十次多项式界。 原名 w439130.v447140.w748045。-/
theorem squaredScaleBound (d t : ℕ) : D.ExplicitConstantsFormImpl.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (squaredScale (2 * (binaryLogScale (d + 2) t - 1)) (baseDegree (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t))) := by
  -- 交换两层幂，把内层指数估计并入自变量，外层次数保持三十。
  rw [D.ExplicitConstantsFormImpl.Poly, squaredScale]
  exact (((Nat.pow_le_pow_left (parameterDegreeBound d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (intermediatePowerBound d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)
/-- 将统一规模预算导出的 Ridout 常数压到题面的显式上界以内。 原名 w439130.v447140.w757078。-/
theorem ridoutExplicitBound (d t : ℕ) : ridoutBound (binaryHeightBudget DepZMODTheory.vanishingBudget) d t ≤ ridoutExplicit d t := by
  have logLtInput : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  -- 放大的基数 z 同时控制 d、t 以及二进制对数项。
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have scaleBound := squaredScaleBound d t
  show D.ExplicitConstantsFormImpl.ExpBound ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz scaleBound ⊢
  have hd : D.ExplicitConstantsFormImpl.Poly z 1 d := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have ht : D.ExplicitConstantsFormImpl.Poly z 1 t := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  have hl : D.ExplicitConstantsFormImpl.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.ExplicitConstantsFormImpl.Poly, pow_one]; omega
  -- 展开阈值到各项预算，单独保留刚估计过的迭代平方项。
  delta ridoutBound binaryHeightBudget degreeBudget quadraticBudget DepZMODTheory.vanishingBudget integerBudget enlargedScale combinedScale
  generalize squaredScale (2 * (binaryLogScale (d + 2) t - 1)) (baseDegree (binaryLogScale (d + 2) t) (d + 2) (linearPrecision t)) = m at scaleBound ⊢
  delta degreeCorrection baseDegree groupingScale rothSize binaryLogScale linearPrecision
  -- 按加法、乘法和乘幂递归合成次数。最后只需比较自然数常量。
  apply D.ExplicitConstantsFormImpl.ExpBound.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ExplicitConstantsFormImpl.Poly.add | apply D.ExplicitConstantsFormImpl.Poly.mul | apply D.ExplicitConstantsFormImpl.Poly.subLe
        | apply D.ExplicitConstantsFormImpl.Poly.pow | apply D.ExplicitConstantsFormImpl.ExpBound.add | apply D.ExplicitConstantsFormImpl.ExpBound.mul | apply D.ExplicitConstantsFormImpl.ExpBound.subLe
        | apply D.ExplicitConstantsFormImpl.ExpBound.pow | apply D.ExplicitConstantsFormImpl.Poly.toExpBound
        | exact D.ExplicitConstantsFormImpl.Poly.const 1 (by decide) | exact D.ExplicitConstantsFormImpl.Poly.const 3 (by decide)
        | exact D.ExplicitConstantsFormImpl.Poly.const 5 (by decide)
  decide
/-- 联合估计的前三项是二元式界，取第四项的 Ridout 界，由常数单调性得到最终结论。 原名 w439130.v447140.w079463。-/
theorem effectiveRidout : RidoutWith ridoutExplicit :=
  ridoutWithMono (fun d t _ => ridoutExplicitBound d t) (ridoutAndAuxiliaryBounds DepZMODTheory.explicitUniformVanishing).2.2.2.1
end Arithmetic.Roth
end
