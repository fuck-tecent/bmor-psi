import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates
import Conjectures.Goldbach.AlreadSlopeTwo.IntegralShears

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 在各个素数处比较子模与其像的秩，用行列式和互素条件估计局部次数的损失。 用矩阵编码坐标间的相依关系，考察代换和偏导数对层级的影响。 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 -/

section -- P.M74246
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 将 var、leAddRightGood 等组织成一组数据。 -/ structure VarRepInlCondLiouvilleData : Prop where
  var : SubmodCondZSubmod
  leAddRightGood : MaxCondCardCondCond
  rep : InlH.HeightTransferSubmodCond
  arithmeticArithFilter : InlH.ArithInlCondCond_2
  fib : PminBigOperatorsTheory.SubmodCondCond
  arithmeticAux_71 : PminBigOperatorsTheory.ArithCond_74
  steps : BdH.LieSubringCond_2
  cardBd : UnivFilterH.SubmodCondCond_2
  exact : ValMvP.PostCarrier
  unifEqRoot : AtomRulesTh.ArithOrderReductionHypotheses_2
/-- 规定基数所需满足的全称条件。 -/ def ContainsSpecialLinearCardCond_10 : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), LogScale n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ insertRange_5 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (insertRange_5 J t Q).card ≤ t ^ 3
/-- 要求 (sm72 2000 n : ℝ) ≤ J 等条件。 -/ def AuxConstantSubmodCond : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
  (sm72 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ auxiliaryConstant m
/-- 要求满足 LamExpCond。 -/ def ArithAllDegreesFormCond_21 : Prop := VarRepInlCondLiouvilleData → LamExpCond
/-- 要求满足 SubmodCond_52。 -/ def SubmodCondArith_4 : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52
/-- 要求满足 SubmodCond_58。 -/ def SubmodCondArith : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52 → SubmodCond_58
/-- 要求满足 SubmodCond_57。 -/ def SubmodCondArith_2 : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52 → SubmodCond_57
/-- 要求满足 SubmodCond_59。 -/ def SubmodCondArith_3 : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52 → SubmodCond_59
/-- 要求满足 ArithCond_8。 -/ def HeightTransferDepCondCond_4 : Prop := VarRepInlCondLiouvilleData → ArithCond_8
/-- 要求满足 ArithCond_7。 -/ def HeightTransferDepCondCond_3 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → ArithCond_7
/-- 要求满足 SubgroupEquivCardCond_2。 -/ def DepCondCond_30 : Prop := VarRepInlCondLiouvilleData → SubgroupEquivCardCond_2
/-- 要求满足 FamDistCond。 -/ def ArithCondTypCond : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → FamDistCond
/-- 要求满足 TopBotCond_5。 -/ def DepCondCond_29 : Prop := VarRepInlCondLiouvilleData → TopBotCond_5
/-- 要求满足 TopBotCond_6。 -/ def DepCondCond_31 : Prop := VarRepInlCondLiouvilleData → TopBotCond_6
/-- 要求满足 DepCond_10。 -/ def DepCondCond_11 : Prop := VarRepInlCondLiouvilleData → TopBotCond_6 → DepCond_10
/-- 要求满足 PrimesLocCond。 -/ def HeightTransferCond_6 : Prop := VarRepInlCondLiouvilleData → PrimesLocCond
/-- 要求满足 StdLogCond。 -/ def HeightTransferDepCondCond_2 : Prop := VarRepInlCondLiouvilleData → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → StdLogCond
/-- 要求满足 PrimesSubCond_2。 -/ def DepCondHeightTransferCond : Prop := VarRepInlCondLiouvilleData → PrimesSubCond_2
/-- 要求满足 PrimesSubgroupEquivCond。 -/ def DepCondHeightTransferCond_7 : Prop := VarRepInlCondLiouvilleData → PrimesSubgroupEquivCond
/-- 要求满足 DepCond_3。 -/ def DepCondHeightTransferCond_3 : Prop := VarRepInlCondLiouvilleData → DepCond_3
/-- 要求满足 DepCond_4。 -/ def DepCondHeightTransferCond_6 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4
/-- 要求满足 DepCond_5。 -/ def DepCondHeightTransferCond_5 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5
/-- 要求满足 DepCond_8。 -/ def DepCondHeightTransferCond_4 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → DepCond_8
/-- 要求满足 DepStdCond_4。 -/ def DepCondHeightTransferCond_2 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → DepStdCond_4
/-- 要求满足 DepStdCond。 -/ def HeightTransferDepCondCond : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_8 → StdLogCond → DepStdCond
/-- 要求满足 DepPrimesCond。 -/ def DepCondCond_10 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → PrimesLocCond → DepPrimesCond
/-- 要求满足 DepPrimesCond_4。 -/
def DepCondCond_9 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → PrimesLocCond → DepPrimesCond → DepPrimesCond_4
/-- 要求满足 DepPrimesCond_2。 -/ def DepCondCond_6 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4 → SubgroupEquivCardCond_2 → DepPrimesCond_2
/-- 要求满足 DepPrimesCond_5。 -/ def DepCondCond_17 : Prop := VarRepInlCondLiouvilleData → DepPrimesCond_4 → DepPrimesCond_5
/-- 要求满足 DepPrimesCond_3。 -/
def DepCondCond_4 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → DepPrimesCond_4 → DepPrimesCond_2 → DepPrimesCond_5 → DepPrimesCond_3
/-- 要求满足 DepPrimesCond_7。 -/
def DepCondCond_7 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → DepCond_8 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepPrimesCond_7
/-- 要求满足 DepPrimesCond_9。 -/ def DepCondCond_2 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4 → TopBotCond_5 → DepPrimesCond_4 → DepPrimesCond_9
/-- 要求满足 DepPrimesCond_6。 -/
def DepCondCond_5 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepPrimesCond_6
/-- 要求满足 DepPrimesCond_8。 -/
def DepCondCond_8 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → TopBotCond_6 → DepPrimesCond_8
/-- 要求满足 DepPrimesCond_10。 -/ def DepCondCond_3 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4 → TopBotCond_5 → DepPrimesCond_10
/-- 要求满足 DepMatrixCond_6。 -/ def DepCondCond_32 : Prop := VarRepInlCondLiouvilleData → DepMatrixCond_6
/-- 要求满足 DepMatrixCond_2。 -/ def DepCondLiouvilleCond_5 : Prop := VarRepInlCondLiouvilleData → DepMatrixCond_2
/-- 要求满足 DepSpecialisesElimCond。 -/ def DepCondCond_14 : Prop := VarRepInlCondLiouvilleData → DepMatrixCond_2 → DepSpecialisesElimCond
/-- 要求满足 DepMatrixCond_3。 -/
def DepCondCond_13 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepMatrixCond_3
/-- 要求满足 DepMatrixCond_4。 -/ def DepCondCond_12 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → ArithCond_7 → DepMatrixCond_4
/-- 要求满足 DepStdCond_5。 -/
def DepCondCond_20 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → ArithCond_8 → DepMatrixCond_4 → DepStdCond_5
/-- 要求满足 DepCond_7。 -/ def DepCondCond_15 : Prop := VarRepInlCondLiouvilleData → DepCond_5 → ArithCond_8 → DepMatrixCond_2 → DepCond_7
/-- 要求满足 DepSubCond_2。 -/ def DepCondCond_19 : Prop := VarRepInlCondLiouvilleData → DepSubCond_2
/-- 要求满足 DepSubCond。 -/ def DepCondCond_26 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → SubgroupEquivCardCond_2 → DepSubCond_2 → DepSubCond
/-- 要求满足 DepSubgroupEquivCond。 -/
def DepCondCond_21 : Prop := VarRepInlCondLiouvilleData → ArithCond_7 → DepCond_10 → DepCond_7 → DepSubCond_2 → DepSubgroupEquivCond
/-- 要求满足 DepForAllDataCond。 -/
def DepCondCond_22 : Prop := VarRepInlCondLiouvilleData → DepSpecialisesElimCond → DepSubCond → DepSubgroupEquivCond → DepForAllDataCond
/-- 要求满足 DepIntegralEqCond。 -/
def DepCondCond_23 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → ArithCond_7 → DepForAllDataCond → PrimesSubCond_2 → DepIntegralEqCond
/-- 要求满足 DepDist。 -/ def DepCondCond_16 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepDist
/-- 要求满足 DepCond_9。 -/ def DepCondCond_18 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → DepMatrixCond_6 → DepForAllDataCond → DepCond_9
/-- 要求满足 DepDepCondCond。 -/ def DepCondLiouvilleCond_3 : Prop := VarRepInlCondLiouvilleData → DepSubCond → DepSubgroupEquivCond → DepDepCondCond
/-- 要求满足 ToBlocksCond。 -/
def DepCondLiouvilleCond_6 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → DepCond_10 → DepMatrixCond_3 → DepCond_7 → DepSubCond → DepSubgroupEquivCond → ToBlocksCond
/-- 要求满足 Liouville。 -/
def DepCondLiouvilleCond_4 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → DepCond_10 → SubgroupEquivCardCond_2 → FamDistCond → PrimesSubgroupEquivCond → DepForAllDataCond → DepIntegralEqCond → DepDist → Liouville
/-- 要求满足 NumRk。 -/ def DepLiouville : Prop := VarRepInlCondLiouvilleData → DepCond_3 → SubgroupEquivCardCond_2 → DepSubCond → DepSubgroupEquivCond → NumRk
/-- 要求满足 OrderReductionHypothesesDepCond。 -/ def DepCondLiouvilleCond_9 : Prop := VarRepInlCondLiouvilleData → OrderReductionHypothesesDepCond
/-- 要求满足 DepStdCond_2。 -/ def DepCondLiouvilleCond_2 : Prop := VarRepInlCondLiouvilleData → DepStdCond_2
/-- 要求满足 DepOrderReductionHypothesesCond。 -/
def DepCondLiouvilleCond_8 : Prop := VarRepInlCondLiouvilleData → OrderReductionHypothesesDepCond → DepStdCond_2 → DepOrderReductionHypothesesCond
/-- 要求满足 StdOrderReductionHypothesesCond。 -/
def DepCondLiouvilleCond_7 : Prop := VarRepInlCondLiouvilleData → OrderReductionHypothesesDepCond → DepStdCond_2 → DepMatrixCond_2 → DepStdCond_3 → DepStdCond_5 → DepCond_9 → DepDepCondCond → ToBlocksCond → Liouville → NumRk → DepOrderReductionHypothesesCond → StdOrderReductionHypothesesCond
/-- 要求满足 ContainsSpecialLinearCardCond_10。 -/ def ArithAllDegreesFormCond_19 : Prop := VarRepInlCondLiouvilleData → ContainsSpecialLinearCardCond_10
/-- 要求满足 AuxConstantSubmodCond。 -/ def ArithCond_508 : Prop := VarRepInlCondLiouvilleData → AuxConstantSubmodCond
/-- 将 liouvilleAux_30、liouvilleAux_74 等组织成一组数据。 -/ structure BirationalData : Prop where
  liouvilleAux_30 : ArithAllDegreesFormCond_21
  liouvilleAux_74 : SubmodCondArith_4
  liouvilleAux_77 : SubmodCondArith
  liouvilleAux_78 : SubmodCondArith_2
  liouvilleAux_76 : SubmodCondArith_3
  arithmeticCond : HeightTransferDepCondCond_4
  liouvilleAux_2 : HeightTransferDepCondCond_3
  liouvilleAux_44 : DepCondCond_30
  liouvilleAux_3 : ArithCondTypCond
  liouvilleAux_75 : DepCondCond_29
  liouvilleAux_73 : DepCondCond_31
  liouvilleAux_9 : DepCondCond_11
  liouvilleAux_13 : HeightTransferCond_6
  liouvilleAux_17 : HeightTransferDepCondCond_2
  upperBound : DepCondHeightTransferCond
  linearIndependentFintypeCardLe : DepCondHeightTransferCond_7
  liouvilleAux : DepCondHeightTransferCond_3
  liouvilleAux_38 : DepCondHeightTransferCond_6
  liouvilleAux_4 : DepCondHeightTransferCond_5
  liouvilleAux_12 : DepCondHeightTransferCond_4
  liouvilleAux_41 : DepCondHeightTransferCond_2
  pointRep : HeightTransferDepCondCond
  liouvilleAux_14 : DepCondCond_10
  liouvilleAux_15 : DepCondCond_9
  liouvilleAux_11 : DepCondCond_6
  liouvilleAux_16 : DepCondCond_17
  liouvilleAux_40 : DepCondCond_4
  liouvilleAux_42 : DepCondCond_7
  liouvilleAux_36 : DepCondCond_2
  liouvilleAux_34 : DepCondCond_5
  liouvilleAux_39 : DepCondCond_8
  liouvilleAux_37 : DepCondCond_3
  liouvilleAux_72 : DepCondCond_32
  liouvilleAux_25 : DepCondLiouvilleCond_5
  liouvilleAux_32 : DepCondCond_14
  liouvilleAux_19 : DepCondCond_13
  liouvilleAux_33 : DepCondCond_12
  liouvilleAux_22 : DepCondCond_20
  liouvilleAux_20 : DepCondCond_15
  liouvilleAux_35 : DepCondCond_19
  liouvilleAux_8 : DepCondCond_26
  liouvilleAux_7 : DepCondCond_21
  liouvilleAux_10 : DepCondCond_22
  liouvilleAux_21 : DepCondCond_23
  corner : DepCondCond_16
  liouvilleAux_23 : DepCondCond_18
  liouvilleAux_27 : DepCondLiouvilleCond_3
  congruence : DepCondLiouvilleCond_6
  liouville : DepCondLiouvilleCond_4
  reduction : DepLiouville
  liouvilleAux_28 : DepCondLiouvilleCond_9
  othersAux : DepCondLiouvilleCond_2
  liouvilleAux_24 : DepCondLiouvilleCond_8
  liouvilleAux_43 : DepCondLiouvilleCond_7
  liouvilleAux_18 : ArithAllDegreesFormCond_19
  auxiliaryConstantUnfold : ArithCond_508
end Arithmetic.E.UFRep
end
end

section -- P.M19687
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 用线性估计证明条件 DepStdCond_3。 -/
theorem depFinrankBound (depCond_8 : DepCond_3) (ref : DepStdCond_4) (good : DepStdCond) (weierstrassPE : DepPrimesCond_4) (top : DepPrimesCond_3)
    (mvP4 : DepPrimesCond_7) (small : DepPrimesCond_9) (mvPEqLam : DepPrimesCond_6) (mvPDvdEval : DepPrimesCond_8) (atTopAlgebraMap : DepPrimesCond_10) :
    DepStdCond_3 := by
  intro A d n ι _ _ K dep τ hK sh rkBd7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK sh R rkBd7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCond_8 K dep τ hK.num sh
  have completionE : ∀ β, (logLeRk2 K dep ∘ algMap K dep τ) (β, true) + K.realAux_2 ≤ (logLeRk2 K dep ∘ algMap K dep τ) (β, false) := fun β => by
    have e := r.hDepEqAdd β _ (r.ringHomMembership_2 (G.InrD.submatId β)).2.1
    have hJA : 0 ≤ K.J := le_trans (by positivity) hK.num.hJBound
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L := by unfold RealDep.L; positivity
    change K.realAux_2 + K.realAux_2 ≤ logLeRk2 K dep (zGtSub K dep β (rangeInc K τ (G.InrD.submatId β)))
    linarith [hK.num.logDetEqMax.2.2.2.1]
  refine ⟨⟨q, R.mvPEqEval q m, R.F, logLeRk2 K dep ∘ algMap K dep τ, fun l => m * rangeInc K τ l, mv, hq.mem,
    ((A.pl q).intgIdL _ 0).2.1, R.depFilter, fun α => r.size _, completionE, valuationBound, existsFull, fun z hz => (off z hz).2,
    (weierstrassPE K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, mvP4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ => ⟨R.sub19 q m ω, ((A.pl q).intgIdL _ 0).2.1,
    mvPEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      mvPDvdEval K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩
/-- 证明 AtomRulesTh.ArithPrimeCond T s m Q' J。 -/
theorem varArith_2 (varArith : VarRepInlCondLiouvilleData) (st : BirationalData) {A : AGG} {d : ArakDeg A} {T : FinRules} {S : PrimesPmin d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : PPM.UFRep} (pre : sm22 S b C J t (100 * m ^ 3)) (hyp : AtomRulesTh.OrderHypotheses T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : AtomRulesTh.ArithPrimeCond T s m Q' J := by
  have liouvilleAux_30 : LamExpCond := st.liouvilleAux_30 varArith
  have liouvilleAux_74 : SubmodCond_52 := st.liouvilleAux_74 varArith liouvilleAux_30
  have liouvilleAux_77 : SubmodCond_58 := st.liouvilleAux_77 varArith liouvilleAux_30 liouvilleAux_74
  have liouvilleAux_78 : SubmodCond_57 := st.liouvilleAux_78 varArith liouvilleAux_30 liouvilleAux_74
  have liouvilleAux_76 : SubmodCond_59 := st.liouvilleAux_76 varArith liouvilleAux_30 liouvilleAux_74
  have arithmeticCond : ArithCond_8 := st.arithmeticCond varArith
  have liouvilleAux_2 : ArithCond_7 := st.liouvilleAux_2 varArith arithmeticCond
  have liouvilleAux_44 : SubgroupEquivCardCond_2 := st.liouvilleAux_44 varArith
  have liouvilleAux_3 : FamDistCond := st.liouvilleAux_3 varArith arithmeticCond
  have liouvilleAux_75 : TopBotCond_5 := st.liouvilleAux_75 varArith
  have liouvilleAux_73 : TopBotCond_6 := st.liouvilleAux_73 varArith
  have liouvilleAux_9 : DepCond_10 := st.liouvilleAux_9 varArith liouvilleAux_73
  have liouvilleAux_13 : PrimesLocCond := st.liouvilleAux_13 varArith
  have liouvilleAux_17 : StdLogCond := st.liouvilleAux_17 varArith liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have upperBound : PrimesSubCond_2 := st.upperBound varArith
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCond := st.linearIndependentFintypeCardLe varArith
  have liouvilleAux : DepCond_3 := st.liouvilleAux varArith
  have liouvilleAux_38 : DepCond_4 := st.liouvilleAux_38 varArith liouvilleAux
  have liouvilleAux_4 : DepCond_5 := st.liouvilleAux_4 varArith liouvilleAux
  have liouvilleAux_12 : DepCond_8 := st.liouvilleAux_12 varArith liouvilleAux liouvilleAux_4
  have liouvilleAux_41 : DepStdCond_4 := st.liouvilleAux_41 varArith liouvilleAux liouvilleAux_2
  have pointRep : DepStdCond := st.pointRep varArith liouvilleAux arithmeticCond liouvilleAux_17
  have liouvilleAux_14 : DepPrimesCond := st.liouvilleAux_14 varArith liouvilleAux liouvilleAux_13
  have liouvilleAux_15 : DepPrimesCond_4 := st.liouvilleAux_15 varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14
  have liouvilleAux_11 : DepPrimesCond_2 := st.liouvilleAux_11 varArith liouvilleAux liouvilleAux_38 liouvilleAux_44
  have liouvilleAux_16 : DepPrimesCond_5 := st.liouvilleAux_16 varArith liouvilleAux_15
  have liouvilleAux_40 : DepPrimesCond_3 := st.liouvilleAux_40 varArith arithmeticCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16
  have liouvilleAux_42 : DepPrimesCond_7 := st.liouvilleAux_42 varArith liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_36 : DepPrimesCond_9 := st.liouvilleAux_36 varArith liouvilleAux liouvilleAux_38 liouvilleAux_75 liouvilleAux_15
  have liouvilleAux_34 : DepPrimesCond_6 := st.liouvilleAux_34 varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_39 : DepPrimesCond_8 := st.liouvilleAux_39 varArith liouvilleAux liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 liouvilleAux_73
  have liouvilleAux_37 : DepPrimesCond_10 := st.liouvilleAux_37 varArith liouvilleAux liouvilleAux_38 liouvilleAux_75
  have liouvilleAux_72 : DepMatrixCond_6 := st.liouvilleAux_72 varArith
  have liouvilleAux_25 : DepMatrixCond_2 := st.liouvilleAux_25 varArith
  have liouvilleAux_32 : DepSpecialisesElimCond := st.liouvilleAux_32 varArith liouvilleAux_25
  have liouvilleAux_19 : DepMatrixCond_3 := st.liouvilleAux_19 varArith liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_33 : DepMatrixCond_4 := st.liouvilleAux_33 varArith arithmeticCond liouvilleAux_2
  have liouvilleAux_22 : DepStdCond_5 := st.liouvilleAux_22 varArith liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_44 liouvilleAux_3 arithmeticCond liouvilleAux_33
  have liouvilleAux_20 : DepCond_7 := st.liouvilleAux_20 varArith liouvilleAux_4 arithmeticCond liouvilleAux_25
  have liouvilleAux_35 : DepSubCond_2 := st.liouvilleAux_35 varArith
  have liouvilleAux_8 : DepSubCond := st.liouvilleAux_8 varArith liouvilleAux liouvilleAux_44 liouvilleAux_35
  have liouvilleAux_7 : DepSubgroupEquivCond := st.liouvilleAux_7 varArith liouvilleAux_2 liouvilleAux_9 liouvilleAux_20 liouvilleAux_35
  have liouvilleAux_10 : DepForAllDataCond := st.liouvilleAux_10 varArith liouvilleAux_32 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_21 : DepIntegralEqCond := st.liouvilleAux_21 varArith arithmeticCond liouvilleAux_2 liouvilleAux_10 upperBound
  have corner : DepDist := st.corner varArith liouvilleAux liouvilleAux_2 liouvilleAux_44 liouvilleAux_3
  have liouvilleAux_23 : DepCond_9 := st.liouvilleAux_23 varArith arithmeticCond liouvilleAux_72 liouvilleAux_10
  have liouvilleAux_27 : DepDepCondCond := st.liouvilleAux_27 varArith liouvilleAux_8 liouvilleAux_7
  have congruence : ToBlocksCond := st.congruence varArith liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_9 liouvilleAux_19 liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  have liouville : Liouville := st.liouville varArith liouvilleAux liouvilleAux_2 liouvilleAux_9 liouvilleAux_44 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
  have reduction : NumRk := st.reduction varArith liouvilleAux liouvilleAux_44 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_28 : OrderReductionHypothesesDepCond := st.liouvilleAux_28 varArith
  have othersAux : DepStdCond_2 := st.othersAux varArith
  have liouvilleAux_24 : DepOrderReductionHypothesesCond := st.liouvilleAux_24 varArith liouvilleAux_28 othersAux
  have hPointRepEq : DepStdCond_3 := depFinrankBound liouvilleAux liouvilleAux_41 pointRep liouvilleAux_15 liouvilleAux_40 liouvilleAux_42
    liouvilleAux_36 liouvilleAux_34 liouvilleAux_39 liouvilleAux_37
  have liouvilleAux_43 : StdOrderReductionHypothesesCond := st.liouvilleAux_43 varArith liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22 liouvilleAux_23 liouvilleAux_27 congruence liouville reduction liouvilleAux_24
  exact liouvilleAux_43 T (insertRangeSubmod S b J t (100 * m ^ 3)) s m Q' ⟨liouvilleAux_74 _ _ _ _ _ _ pre, liouvilleAux_77 _ _ _ _ _ _ pre,
    liouvilleAux_78 _ _ _ _ _ _ pre, liouvilleAux_76 _ _ _ _ _ _ pre⟩ hyp rfl tol
/-- 逐步推得 T.n ≤ m 等条件。 -/ theorem powBoundAux_74 {T : FinRules} {s : PPM.UFRep} {m : ℕ} (hyp : AtomRulesTh.OrderHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩
/-- 证明关于ArithCond_266的断言。 -/
theorem arithmeticCondAux (model : HasBinModel) (varArith : VarRepInlCondLiouvilleData) (st : BirationalData) : AtomRulesTh.ArithCond_266 auxiliaryConstant := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := model
  obtain ⟨A⟩ := nonempbinModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempDeg A
  intro T s m wf tau hk hA he hN hmN J hJA
  have hyp : AtomRulesTh.OrderHypotheses T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, hMulLeQ⟩ := powBoundAux_74 hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.auxiliaryConstantUnfold varArith T.n m J nm hJA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, effectiveForm_2, subMemL, -⟩ := varArith.leAddRightGood
  obtain ⟨W, rfl, -⟩ := effectiveForm_2 d 2000 2000 (DoubleFactorialPiLeFourTheory.degLog_2 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.liouvilleAux_18 varArith T.n W.b W.C _ W.c₀ W.J W.t W.containsSpecialLinearLog hQ hMulLeQ t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := subMemL W _ s₁ s₂
  exact varArith_2 varArith st ⟨num, c₀ ▸ W.containsSpecialLinearLog, hQ, n0, hMulLeQ, t₂, sizes⟩ hyp t₃
end Arithmetic.E.UFRep
end
end

section -- P.M73564
noncomputable section
namespace Arithmetic.E.UFRep
open APF
/-- 证明 AtomRulesTh.ArithPrimeCond T s m Q' J。 -/
theorem modelPowBound_3 (model : HasBinModel) (varArith : VarRepInlCondLiouvilleData) (st : BirationalData) {T : FinRules} {s : PPM.UFRep} {m Q' : ℕ}
    {J t : ℝ} (hyp : AtomRulesTh.OrderHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (elimAux_170 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((max18 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ maxSubmod 2000 T.n ≤ J) (diffExp : Real.log J ≤ t) : AtomRulesTh.ArithPrimeCond T s m Q' J := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := model
  obtain ⟨A⟩ := nonempbinModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempDeg A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := powBoundAux_74 hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.liouvilleAux_18 varArith T.n _ _ _ _ J t (LeIffPrimes.cRkRange c hT hK diffExp).1 hQ hMulLeQ elimAux_170
  obtain ⟨S, num, facBd, sizes, -⟩ := LeIffPrimes.containsLin d (DoubleFactorialPiLeFourTheory.degLog_2 d) c hT hK diffExp _ s₁ s₂
  exact varArith_2 varArith st ⟨num, facBd, hQ, n0, hMulLeQ, elimAux_170, sizes⟩ hyp tol
/-- 用乘方定义 maxSubmod_2。 -/ def maxSubmod_2 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * maxSubmod 2000 n ^ 2)
/-- 逐步推得 x ^ k ≤ Real.exp x。 -/ theorem powLeExp_13 {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have tendstoGtAtTop : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos tendstoGtAtTop).trans (by linarith)
  have l2A : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, l2A]
  nlinarith [mul_le_mul_of_nonneg_left l1 mvPA, mul_le_mul_of_nonneg_right r1 tendstoGtAtTop.le]
/-- 利用单调性证明 AtomRulesTh.ArithPrimeCond T s m Q' J。 -/
theorem powBoundMaxSubmod (model : HasBinModel) (varArith : VarRepInlCondLiouvilleData) (st : BirationalData) {T : FinRules} {s : PPM.UFRep}
    {m Q' : ℕ} {J : ℝ} (hyp : AtomRulesTh.OrderHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hJA : (maxSubmod_2 T.n m : ℝ) ≤ J) :
    AtomRulesTh.ArithPrimeCond T s m Q' J := by
  obtain ⟨-, -, hQ, hMulLeQ⟩ := powBoundAux_74 hyp
  have k1A : 1 ≤ maxSubmod 2000 T.n := by unfold maxSubmod; omega
  have mQ : max18 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold max18; omega
  unfold maxSubmod_2 at hJA
  rw [Nat.cast_pow] at hJA
  have hPowEq_654 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have hMaxEq_65 : (max18 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have IsNoetherianRingIsAlgCond : (1 : ℝ) ≤ Q := by linarith
  have J0A : 0 < J := (pow_pos (by linarith) _).trans_le hJA
  have evConstLt : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (maxSubmod 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast k1A)
  have hLogLeT_5 : 200 * (maxSubmod 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) hJA
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine modelPowBound_3 model varArith st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((max18 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hPowEq_654 3)
          have h₂ : (max18 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ IsNoetherianRingIsAlgCond (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ IsNoetherianRingIsAlgCond (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans hJA
    · rw [max_eq_right h]
      exact (powLeExp_13 (by linarith) (by linarith)).trans_eq (Real.exp_log J0A)
end Arithmetic.E.UFRep
end
end

section -- P.M66878
noncomputable section
namespace Arithmetic.E.UFRep.RealDep.LamLowDepData
open APF
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {K : RealDep d n} (h : K.LamLowDepData)
include h
/-- 证明 (100 : ℝ) ≤ K.Q。 -/ theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
/-- 证明 (1 : ℝ) ≤ K.Q。 -/ theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
/-- 证明 (0 : ℝ) < K.Q。 -/ theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
/-- 证明 (n : ℝ) ≤ K.Q。 -/ theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
/-- 证明 (0 : ℝ) < (K.Q : ℝ) ^ i。 -/ theorem powBd2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
/-- 证明 (1 : ℝ) ≤ (K.Q : ℝ) ^ i。 -/ theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
/-- 证明 (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j。 -/ theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.leTransOnePosLe_2 hij
/-- 逐步推得 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j。 -/ theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powBd2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
/-- 证明 100 * K.Q ^ i ≤ K.Q ^ j。 -/ theorem powBoundAux_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.powLeF hij
/-- 证明 1 ≤ K.Q ^ i。 -/ theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
/-- 逐步推得 1 ≤ K.J。 -/ theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.hJBound
/-- 证明 K.J 为正。 -/ theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
/-- 逐步推得 1 ≤ K.lam。 -/ theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBd15
/-- 证明 K.lam 为正。 -/ theorem lamStrictBd : 0 < K.lam := one_pos.trans_le h.lamBound_3
/-- 给出 100 * (x / (K.Q : ℝ) ^ j) 的上界。 -/ theorem powBoundAux_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd2 j) (h.powBd2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
/-- 求出 (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) 的等价表达式。 -/
theorem powEq_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powBd2 a).ne'
  have h₂ := (h.powBd2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
/-- 由定义直接得到 K.erA i = K.lam / (K.Q : ℝ) ^ i。 -/ theorem lamEq_4 (i : ℕ) : K.erA i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
/-- 改写后证明 K.erA 0 = K.lam。 -/ theorem lamEq_3 : K.erA 0 = K.lam := by rw [lamEq_4, pow_zero, div_one]
/-- 证明 K.erA i 为正。 -/ theorem valPos4 (i : ℕ) : 0 < K.erA i := div_pos h.lamStrictBd (h.powBd2 i)
/-- 证明 K.erA j ≤ K.erA i。 -/ theorem powLeLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.erA j ≤ K.erA i :=
  div_le_div_of_nonneg_left h.lamStrictBd.le (h.powBd2 i) (h.relLe hij)
/-- 证明 100 * K.erA j ≤ K.erA i。 -/ theorem mulBoundAux_6 {i j : ℕ} (hij : i < j) : 100 * K.erA j ≤ K.erA i := h.powBoundAux_20 h.lamStrictBd.le hij
/-- 证明 (K.Q : ℝ) ^ a * K.erA j = K.erA i。 -/ theorem powEq_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.erA j = K.erA i := h.powEq_15 _ e
/-- 化简后得到 K.Q * K.erA (i + 1) = K.erA i。 -/ theorem addEq_58 (i : ℕ) : K.Q * K.erA (i + 1) = K.erA i := by simpa using h.powEq_4 (a := 1) (i := i) rfl
omit h in
/-- 化简后得到 K.erA i * K.erA j = K.erA (i + j) * K.lam。 -/ theorem mulEqLam (i j : ℕ) : K.erA i * K.erA j = K.erA (i + j) * K.lam := by
  simp only [lamEq_4, pow_add]
  ring
/-- 证明 1 ≤ K.erA i。 -/ theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.erA i :=
  le_trans ((one_le_div (h.powBd2 60)).2 h.powBd15) (h.powLeLeOneInvPosLe hi)
/-- 证明 K.L 为正。 -/ theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powBd2 13)
/-- 证明 (K.Q : ℝ) ^ 13 * K.L = K.J。 -/ theorem powEq_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powBd2 13).ne'
omit h in
/-- 化简后得到 K.L * K.erA i = K.erA (i + 13) * K.J。 -/ theorem mulEqAdd_2 (i : ℕ) : K.L * K.erA i = K.erA (i + 13) * K.J := by
  simp only [lamEq_4, RealDep.L, pow_add]
  ring
/-- 逐步推得 K.S.algIndepEqZero ≤ 1。 -/ theorem oneBound_26 : K.S.algIndepEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 逐步推得 K.S.η ≤ 1。 -/ theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 证明 K.D₀ 为正。 -/ theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
/-- 逐步推得 K.μ 非负。 -/ theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.lamBinEntropy_2.2.1
/-- 逐步推得 (K.Q : ℝ) ^ 20 * K.J ≤ K.μ。 -/ theorem powBoundAux_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd2 20).le).trans h.lamBinEntropy_2.2.2).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
/-- 逐步推得 1 ≤ K.μ。 -/ theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans h.powBoundAux_83
/-- 证明 x < K.S.W.card。 -/ theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.W.card := hx.trans_lt h.logBd
/-- 逐步推得 1 ≤ K.ρ。 -/ theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
/-- 逐步推得 K.sig ^ 2 = K.S.κ'。 -/ theorem sigEq_2 : K.sig ^ 2 = K.S.κ' := Real.sq_sqrt (K.S.hValueNonneg_3.trans h.zilberHeights.2.1)
/-- 用多项式估计证明 57 / 100 * K.lam ≤ K.sig 等条件。 -/ theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBd
  obtain ⟨h₁, h₂, h₃⟩ := h.zilberHeights
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
/-- 用线性估计证明 K.sig 为正。 -/ theorem sigPosAux : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBd]) h.lamLeSig.1
/-- 逐步推得 n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2。 -/ theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul h.addBoundPowPosLe (h.zilberHeights.2.1.trans h.zilberHeights.2.2) K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
/-- 逐步推得 K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) 等条件。 -/
theorem mulBoundAux_13 : K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) ∧ (⌈K.erA 4⌉₊ : ℝ) ≤ 2 * K.erA 4 ∧ 0 < ⌈K.erA 4⌉₊ ∧ ⌈K.erA 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valPos4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valPos4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLeLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamEq_3).trans h.low.2.2.2
end Arithmetic.E.UFRep.RealDep.LamLowDepData
end
end

section -- P.M15170
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}
/-- 给出 matrixDep_13 的逐点定义。 -/ def matrixDep_13 (u c : ι → ZMod N) : (mat2 dep → ZMod N) →+ (mat2 dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.InrD.submatId β) * v (β, true)
    | (β, true) => u (G.InrD.submatId β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring
/-- 逐点验证Function.Surjective的等式。 -/ theorem surjectiveMatrixDep (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (matrixDep_13 (dep := dep) u c) := by
  intro w
  let x : InrD dep → ZMod N := fun β => ((hu (G.InrD.submatId β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.InrD.submatId β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.InrD.submatId β) * x β + c (G.InrD.submatId β) * x β = w (β, false)
    ring
  · show u (G.InrD.submatId β) * (((hu (G.InrD.submatId β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.InrD.submatId β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h
/-- 逐点验证赋值的等式。 -/ theorem matrixDepEq_8 (q : ℕ) (PrimrecConstCond : ι → ℕ) (z : ι → ℤ) (E : mat2 dep → MSS → ZMod N) (ω : MSS) :
    (fun α => valuationEqAeval_2 q PrimrecConstCond z E α ω) =
      matrixDep_13 (fun l => (q : ZMod N) ^ PrimrecConstCond l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl
/-- 逐点验证条件 DepCondLiouvilleCond_5。 -/ theorem depZMod : DepCondLiouvilleCond_5 := by
  intro _ ι _ _ dep N q _ PrimrecConstCond z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := surjectiveMatrixDep (dep := dep) (fun l => (q : ZMod N) ^ PrimrecConstCond l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (ResGeo.cardEqSubtype _ hs)
    convert this using 1
    funext ω
    exact matrixDepEq_8 q PrimrecConstCond z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.InrD.submatId β) : ZMod N) * E (β, true) ω +
          y (G.InrD.submatId β) * ((q : ZMod N) ^ PrimrecConstCond (G.InrD.submatId β) * E (β, true) ω) =
        E (β, false) ω + (z (G.InrD.submatId β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl
end Frame
end Arithmetic.E.UFRep
end
end

section -- P.M20422
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 求出 moveVar (g * h * g⁻¹) (moveVar g X) 的等价表达式。 -/
theorem locEq_19 {Γ : Type} (g h : sgEquiv) (X : MSS → Γ) : moveVar (g * h * g⁻¹) (moveVar g X) = moveVar g (moveVar h X) := by
  funext ω
  show X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
/-- 逐点验证条件 DepCondCond_32。 -/ theorem varArithDep_10 : DepCondCond_32 := by
  intro varArith A d n ι _ _ S dep F z g y e p p' m hloc hoff hsh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, hVarArithVar_2, -⟩ := varArith.var
  obtain ⟨B, hB, hP⟩ := hsh
  refine ⟨B, hB, fun P hPW logHt8 E hE => ?_⟩
  have hgEImpl := resAux_22 _ (submodAux_21 g F) (G.rkE dep z F) _ p p' (hVarArithVar _ F E p hE hloc g) hoff
  let Φ := matrixDep_13 (dep := dep) (N := (P : ℕ) ^ n) (fun _ => 1) (fun l => ((-z l : ℤ) : ZMod ((P : ℕ) ^ n)))
  have hΦ : Function.Surjective Φ := surjectiveMatrixDep _ _ fun _ => isUnit_one
  have hcast : ∀ ω, Φ (fun α => ((G.rkE dep z F α ω : ℤ) : ZMod ((P : ℕ) ^ n))) = fun α => ((F α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    rcases α with ⟨β, _ | _⟩
    · show (((F (β, false) + z (G.InrD.submatId β) • F (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) +
          ((-z (G.InrD.submatId β) : ℤ) : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, false) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · show (1 : ZMod ((P : ℕ) ^ n)) * ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n)) = ((F (β, true) ω : ℤ) : ZMod ((P : ℕ) ^ n))
      exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hPW logHt8 _ (hVarArithVar_2 _ (G.rkE dep z F) (fun α => moveVar g (E α)) (p + p') F Φ hgEImpl hΦ hcast)
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := by
      refine hw _ fun β => ?_
      funext ω
      show Φ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β = Φ (fun α => moveVar g (E α) ω) β
      refine congrArg (fun v => Φ v β) (funext fun α => ?_)
      exact congrFun ((locEq_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rw [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from AGG.res5 P g⁻¹ y, dist_smul]
    exact hd
end Arithmetic.E.UFRep
end
end

section -- P.M89617
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 要求 (A.MvPBall k R H N z) 的非空性。 -/ def InjectiveSupportMonomCond : Prop :=
  ∀ (A : SmMask) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R) → Nonempty (A.MvPBall k R H N z)
/-- 规定和式所需满足的全称条件。 -/ def LogFinrankLogCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl), (∀ v, s ≠ N v) →
    A.FamInter (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * varLocalHeight s + 2 * (k * R) * logFinrank_2 A.F + logAux_6 2000 k R H) (C.rHBd s)
/-- 要求存在 f 使 A.BelowA f g。 -/ def PrimesBelowCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z), ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 2000 k R H)) ∧ ∀ (P : A.PrA) (s : A.psIdl), 2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.reduceFil P (C.rHBd s))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
/-- 限制 A.D (C.rHBd u) 的上界。 -/ def LogCond_7 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.rHBd u) ≤ ∑ v, A.D (z v) +
      Real.log u * (radius (C.rHBd u).negShift * (∑ v, radius (z v).negShift - radius (C.rHBd u).negShift)) + (k + 1) * log7 2000 k R H
/-- 用存在条件刻画与素数有关的性质。 -/ def PrimesLogCond_5 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCond g (∑ v, A.D (z v) + logAux_6 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd 0))
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd ((q : ℕ) ^ m))) ≤ 2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
/-- 要求存在 a 使 a₀ < a。 -/ def PrimesStepCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (q : Nat.Primes) (s u : A.psIdl)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepCondNorm q (u ^ G) ((C.rHBd 0).step a) ((C.rHBd s).step ((a : ℝ) - G * k)) ≤ ∑ v, A.D (z v) - A.D (C.rHBd 0) + logAux_6 2000 k R H
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M99754
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
/-- 要求 A.IsFinGenerated (C.rHBd s) 等条件。 -/ def SupportMonomCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl), (∀ v, s ≠ N v) →
    A.IsFinGenerated (C.rHBd s) ∧ BinFm.IntStep (C.rHBd s) (k * R)
/-- 规定 A.D (E.rHBd p) 的等价表达式。 -/ def RangeMatrixCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : A.F × A.F), E.saMvP p →
    A.D (E.rHBd p) = -∑ j ∈ Finset.range (2 * E.sumR), A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M45260
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace SupportMonomCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 改写后证明 C.E.saMvP ((s : A.F), 1)。 -/ theorem exMvPEval (C : A.MvPBall k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 改写后证明 A.IsFinGenerated (C.rHBd s)。 -/ theorem fin (C : A.MvPBall k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : A.IsFinGenerated (C.rHBd s) := by
  have hp := exMvPEval C hs
  rw [SmMask.MvPBall.rHBd, ← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1
/-- 改写后证明 BinFm.IntStep (C.rHBd s) (k * R)。 -/
theorem mulGeVal (C : A.MvPBall k R H N z) {s : A.psIdl} (hs : ∀ v, s ≠ N v) : BinFm.IntStep (C.rHBd s) (k * R) := by
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  rw [SmMask.MvPBall.rHBd, ← C.E.stepVarEq hp, ← hR]
  exact C.E.oneInfty hp.1
end SupportMonomCond_3
/-- 由 C 推出 SupportMonomCond_3。 -/
theorem finAux_10 : SupportMonomCond_3 := fun _ _ _ _ _ _ C _ hs => ⟨SupportMonomCond_3.fin C hs, SupportMonomCond_3.mulGeVal C hs⟩
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M27738
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace InjectiveSupportMonomCond
/-- 化简后得到 (PrimesMass.exMvIdeal N).det = 1。 -/ theorem detEqOne_9 (N : ℤ) : (PrimesMass.exMvIdeal N).det = 1 := by
  simp [PrimesMass.exMvIdeal, Matrix.det_fin_two_of]
/-- 改写后证明 maxAbs (PrimesMass.exMvIdeal N) ≤ H。 -/ theorem hBoundAux_2 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : maxAbs (PrimesMass.exMvIdeal N) ≤ H := by
  unfold maxAbs
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)
/-- 化简后得到积的不等关系。 -/ theorem pairwiseNeMul {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => matZ F (PrimesMass.exMvIdeal (N v)) 0 0 * matZ F (PrimesMass.exMvIdeal (N w)) 0 1 ≠
      matZ F (PrimesMass.exMvIdeal (N v)) 0 1 * matZ F (PrimesMass.exMvIdeal (N w)) 0 0 := by
  intro v w hvw h
  simp [PrimesMass.exMvIdeal, matZ] at h
  exact hvw (hN h).symm
end InjectiveSupportMonomCond
open InjectiveSupportMonomCond in
/-- 改写后证明条件 InjectiveSupportMonomCond。 -/ theorem detCastDet : InjectiveSupportMonomCond := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matZ A.F (PrimesMass.exMvIdeal (N v))
                  det := fun v => by rw [← Int.cast_det, detEqOne_9, Int.cast_one]; exact one_ne_zero
                  pairwise_point_ne := pairwiseNeMul hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  exIsFac := fun v => PrimesMass.exMvIdeal (N v)
                  cast := fun _ => rfl
                  one := fun v => detEqOne_9 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => hBoundAux_2 (hle v) hH }
           exIsFac := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           diteEqLeftConstEq := rfl
           inj := hN
           le := hle }⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M11784
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
namespace RangeMatrixCond
/-- 改写后证明差的等价条件。 -/ theorem iocIffSub {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl
/-- 求出 A.idlEqP ((E.rHBd p).step a) 的等价表达式。 -/ theorem stepEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) (a : ℝ) :
    A.idlEqP ((E.rHBd p).step a) = ∑ j ∈ Finset.range (2 * E.sumR), (Set.Ioc ((E.sumR : ℝ) - j - 1) (E.sumR - j)).indicator
        (fun _ => A.idlEqP ((E.sections (j + 1)).map (monomialRow p (j + 1)))) a := by
  rw [E.stepEqComapNe hp]
  simp only [Set.indicator_apply, iocIffSub]
  have hidx : E.sectionAt a = ((E.sumR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.sectionAt a = e at hidx ⊢
  by_cases h1 : (E.sumR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SMS.Sub.sId2 (E.sections 0) ⊥, SMS.Sub.subEqBot2, A.degEqZero]
  by_cases h2 : ⌈a⌉ ≤ -(E.sumR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.top12 hp (by omega), A.degEqZero2]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]
end RangeMatrixCond
open RangeMatrixCond in
/-- 逐点验证条件 RangeMatrixCond。 -/ theorem integralFinsetSumIntegrable : RangeMatrixCond := by
  intro A k E p hp
  rw [SmMask.D, funext (stepEqRange_2 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

section -- P.M38407
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 固定素数后，把各层的局部贡献转换为实数，在给定的有限范围内求和。 -/ def rangeToReal (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M06702
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 规定 A.D y 的等价表达式。 -/ def IocStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ), A.IsFinGenerated y → BinFm.IntStep y R → A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.idlEqP (y.step i)
/-- 要求以 A.dg.deg (E.sections e) 为上界。 -/ def LogDegCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
    ∑ v, -A.D (E.z v) - 300 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)
/-- 规定下确界所需满足的全称条件。 -/ def SubDegCond_4 : Prop :=
  ∀ (A : SmMask) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S → A.dg.deg S + A.B.rankLeMinpoly (PadicPure.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap (matZ A.F (PadicPure.ev 0 e))) + A.dg.deg (S.map (matZ A.F (PadicPure.ev 0 e))) + 2 * lamBinEnt (e + 1)
/-- 要求以 A.dg.deg S + 2 * lamBinEnt (2 * e + 1) 为上界。 -/ def SubDegCond_5 : Prop :=
  ∀ (A : SmMask) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGsGeo.StepGen S →
    A.dg.deg (S.map (matZ A.F (PadicPure.renameLeAdd e))) ≤ A.dg.deg S + 2 * lamBinEnt (2 * e + 1)
/-- 规定对数所需满足的全称条件。 -/ def PrimesToRealCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), E.saMvP (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.localReal ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1)) + A.idlEqP ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) + 4 * lamBinEnt (2 * e + 2)
/-- 规定对数所需满足的全称条件。 -/ def PrimesLogCond_4 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k), E.saMvP (0, 1) → ∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.rHBd (0, 1)) + 400 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M98263
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesSupportMonomCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.saMvP (0, 1) → u ≠ 0 →
    E.saMvP ((u : A.F), 1) → A.IsFinGenerated z → BinFm.IntStep z R → ∀ e : ℕ, padicValInt ℓ u * ((E.saturatedHull e).matUnder 1 z R - z.mom1 * E.matZMod e) -
        2 * R * (A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e)).toReal ≤
      A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (PadicPure.ev u e))) ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesSupportMonomCond_7 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.saMvP (0, 1) → u ≠ 0 →
    E.saMvP ((u : A.F), 1) → A.IsFinGenerated z → BinFm.IntStep z R →
    padicValInt ℓ u * ((E.h A.eNNRealLeMetric).matUnder 1 z R - z.mom1 * ∑ v, (E.z v).mom1) - 2 * R * rangeToReal A E ℓ ≤
      (A.natNeEval2 ℓ).b (E.rHBd ((u : A.F), 1)) ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M20079
open scoped NNReal ENNReal BigOperators
open Polynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesSupportMonomCond
open SMS SMS.Sub CSys BinFm PadicPure
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 给出 (A.B.grpOver ℓ S).map t 的上界。 -/ theorem toLinMap (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t)) := by
  have h := A.B.matrixSub_2 ℓ (matZ (𝓞 A.F) t) S
  rwa [A.B.matrixAux_101, show mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t by ext k i; simp [mvPolyFractionRing, matZ]] at h
/-- 求出 A.B.grpOver ℓ (⊤ : A.M.Sub ι) 的等价表达式。 -/ theorem subE2 : A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natNeEval2 ℓ).T.o.pow ι :=
  EvalNeZero.xEqY6 (A.B.isPurerank ℓ ⊤).1 EvalNeZero.card5 (A.B.isPurerank ℓ ⊤).1.2.1 (by
    rw [(A.B.isPurerank ℓ ⊤).2, EvalNeZero.card25, FMS.rankmass, A.eNNRealLeMetric, mul_one])
/-- 用归纳法证明下确界的等式。 -/ theorem grpEqInf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.B.grpOver ℓ (s.inf fun j => (S j).comap (matZ A.F (t j))) = (A.natNeEval2 ℓ).T.o.pow ι ⊓ s.inf fun j => (A.B.grpOver ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subE2 A ℓ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.B.grpOverE, ih, inf_assoc, inf_comm (s.inf _)]
open Classical in
/-- 改写后证明A.B.grpOver的等式。 -/ theorem grpEqUniv (U : ι → A.M.Sub Unit) : A.B.grpOver ℓ (BinFm.piSp U) =
    Finset.univ.inf fun j => (A.B.grpOver ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  have h := grpEqInf A ℓ Finset.univ (fun j : ι => mat76 ℤ fun _ : Unit => j) U
  simp only [show ∀ j : ι, matZ A.F (mat76 ℤ fun _ : Unit => j) = mat76 A.F fun _ : Unit => j from
    fun j => matE112 (Int.castRingHom A.F) _] at h
  rw [show BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 A.F fun _ : Unit => j) from
    (Finset.inf_univ_eq_iInf _).symm, h]
  refine inf_eq_right.2 fun x hx => evalSm3.2 fun j => ?_
  have := (A.B.isPurerank ℓ (U j)).1.2.1 (comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j)))
  rwa [nId] at this
/-- 改写后证明 A.B.localReal ℓ t S ≠ ∞。 -/ theorem matNe {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalReal t S ≠ ∞) : A.B.localReal ℓ t S ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 求出 matZ A.F (ev u e) 的等价表达式。 -/ theorem mat116 (u : ℤ) (e : ℕ) : matZ A.F (ev u e) = monomialRow ((u : A.F), 1) e := by
  ext k i
  simp [monomialRow]
/-- 利用外延性证明 matZ A.F (shift n) = polyMat X n n。 -/ theorem shift3 (n : ℕ) : matZ A.F (shift n) = polyMat X n n := by
  ext r i
  simp [add216]
/-- 利用外延性证明 matZ A.F (trunc ℤ n e) = trunc A.F n e。 -/ theorem trunc2 (n e : ℕ) : matZ A.F (trunc ℤ n e) = trunc A.F n e := by
  ext r i
  simp [trunc]
variable {A ℓ} {u : ℤ} (hu : u ≠ 0) {e n : ℕ}
include hu
/-- 以 n * A.B.localReal ℓ (ev 0 e) Γ 为上界。 -/ theorem relBd16 (Γ : A.M.Sub (Fin e))
    (hlg : FMS.rank (Γ.map (matZ A.F (ev u e))) = FMS.rank (Γ.map (matZ A.F (ev 0 e)))) (n : ℕ) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e)))) ((A.B.grpOver ℓ Γ).map (ev u e) ⊔
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e))))) ≤ n * A.B.localReal ℓ (ev 0 e) Γ := by
  have hΓ := (A.B.isPurerank ℓ Γ).1
  refine (relBd18 (A.B.isPurerank ℓ _).1.1 ((A.natNeEval2 ℓ).T.map_mem_C _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel28 (A.B.isPurerank ℓ _).1 (A.B.isPurerank ℓ (Γ.map (matZ A.F (ev 0 e)))).1
    (by rw [(A.B.isPurerank ℓ _).2, (A.B.isPurerank ℓ _).2, hlg]) (toLinMap A ℓ _ Γ) (toLinMap A ℓ _ Γ)
    (Nat.cast_nonneg _)
    (le_antisymm (sup_le (padicBd (A.B.normLeN ℓ) hu (uDvdSub u) hΓ.2.1) le_sup_right)
      (sup_le (padicBd (A.B.normLeN ℓ) hu (fun k i => dvd_sub_comm.1 (uDvdSub u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.natNeEval2 ℓ).T.relBd _ le_sup_left
/-- 给出 (A.B.grpOver ℓ Γ).map (ev u e) 的上界。 -/ theorem grpBd {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hJA : Γ.map (matZ A.F (trunc ℤ n e)) ≤ H) :
    (A.B.grpOver ℓ Γ).map (ev u e) ≤ (A.B.grpOver ℓ H).map (ev u n) ⊔ (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) := by
  rw [← padicInt2]
  refine (padicBd (A.B.normLeN ℓ) (pow_ne_zero n hu) (powDvdTrunc u n)
    (A.B.isPurerank ℓ Γ).1.2.1).trans (sup_le_sup_right ?_ _)
  rw [← Sub.hIdL]
  exact monoE _ ((toLinMap A ℓ _ Γ).trans ((A.B.grpOver ℓ).mono hJA))
variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.natNeEval2 ℓ).T.Sub Unit}
  (hRHId2 : ∀ i : ℕ, (A.natNeEval2 ℓ).T.scale (i * padicValInt ℓ u) (A.B.grpOver ℓ (U i)) ≤ 𝔫)
include mono top hRHId2
/-- 逐点验证素进赋值的比较关系。 -/ theorem relLeReal3 {H : A.M.Sub (Fin n)} (hN : H.map (matZ A.F (shift n)) ≤ H) :
    (A.natNeEval2 ℓ).T.rel ((A.B.grpOver ℓ H).map (ev u n)) 𝔫 + ENNReal.ofReal (padicValInt ℓ u * FMS.rank (M := A.M) (H ⊓ piSp fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ piSp fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, subEqTop, inf_top_eq]
  have low : (A.natNeEval2 ℓ).T.scale (padicValInt ℓ (u ^ n)) ((A.natNeEval2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicInt2, ← subE2 A ℓ, ← top]
    exact hRHId2 n
  have h := relLeReal4 (H := fun i => A.B.grpOver ℓ (F i)) (Z := 𝔫.comap (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.B.isPurerank ℓ _).1)
    (fun i => (A.B.grpOver ℓ).mono (inf_le_inf_left H (subTopUniqueLe fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.B.isPurerank ℓ _).2, (A.B.isPurerank ℓ _).2, last, ← MSys.rel6] at h
  · refine ((A.B.grpOver ℓ).mono inf_le_right).trans (comapSmIff.1 ?_)
    rw [grpEqUniv]
    refine univLeZ _ _ fun j => ?_
    rw [dep2, A.B.normLeN ℓ _ (A.B.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu), padicInt2]
    exact hRHId2 j
  · have pure := (A.B.isPurerank ℓ (F (i + 1))).1
    rw [← A.B.normLeN ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (addBd21 _ _ _).trans (sup_le_sup ((toLinMap A ℓ _ _).trans ((A.B.grpOver ℓ).mono ?_)) (comapSmIff.1 ?_))
    · refine (leInfInfLeLeftLe _ _ _).trans (inf_le_inf hN ?_)
      rw [shift3]
      exact addBd108 U n i
    · rw [Sub.hIdL]
      refine (padicBd (A.B.normLeN ℓ) (pow_ne_zero n hu) (powDvdMat u) pure.2.1).trans ?_
      rwa [matEqBot, bot_sup_eq]
/-- 逐步推得素进赋值的比较关系。 -/ theorem relOver7 {Γ : A.M.Sub (Fin e)}
    (hlg : FMS.rank (Γ.map (matZ A.F (ev u e))) = FMS.rank (Γ.map (matZ A.F (ev 0 e))))
    {H : A.M.Sub (Fin n)} (hJA : Γ.map (matZ A.F (trunc ℤ n e)) ≤ H) (hN : H.map (matZ A.F (shift n)) ≤ H) :
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e)))) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FMS.rank (M := A.M) (H ⊓ piSp fun j : Fin n => U j)) ≤
      n * A.B.localReal ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FMS.rank H) := by
  have low : (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← subE2 A ℓ, ← top]
    exact hRHId2 n
  have pure := (A.B.isPurerank ℓ (Γ.map (matZ A.F (ev u e)))).1
  have mid : (A.B.grpOver ℓ Γ).map (ev u e) ⊔ (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) (A.B.grpOver ℓ (Γ.map (matZ A.F (ev u e)))) ≤
      (A.natNeEval2 ℓ).T.scale (n * padicValInt ℓ u) ((A.natNeEval2 ℓ).T.o.pow Unit) ⊔ (A.B.grpOver ℓ H).map (ev u n) :=
    sup_le ((grpBd hu hJA).trans_eq (sup_comm _ _))
      (((monotoneA _ pure.1 hSSIdMem).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.natNeEval2 ℓ).T.relBd3 mid 𝔫
  rw [MSys.rel9 _ low] at h₂
  refine (add_le_add (((A.natNeEval2 ℓ).T.relBd2 _ _ 𝔫).trans
    (add_le_add (relBd16 hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (relLeReal3 hu mono top hRHId2 hN)
omit hu mono top hRHId2
variable {k : ℕ} (E : A.B.SuppDeg k)
/-- 证明 A.B.toGsGeo.StepGen (E.sections e)。 -/ theorem finA (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 以 (E.saturatedHull e).suppIdeal 1 n 为上界。 -/ theorem truncBd2 (e n : ℕ) : (E.sections e).map (matZ A.F (trunc ℤ n e)) ≤ (E.saturatedHull e).suppIdeal 1 n := by
  refine le_iSup_of_le e ?_
  rw [matEqOne3, comapIffVal4, trunc2]
  exact monoE _ (E.leMonotoneLe le_rfl)
/-- 改写后证明左端表达式等于 E.matZMod e。 -/ theorem matMod5 {u : ℤ} (h : E.saMvP ((u : A.F), 1)) (e : ℕ) :
    FMS.rank ((E.sections e).map (matZ A.F (ev u e))) = E.matZMod e := by
  rw [mat116]
  exact E.matMod5 h e
end PrimesSupportMonomCond
open PrimesSupportMonomCond PadicPure BinFm in
/-- 逐步推得条件 PrimesSupportMonomCond。 -/ theorem finDet : PrimesSupportMonomCond := by
  intro A k E ℓ u z R h₀ hu hoff fin hz e
  have det : (1 : Matrix (Fin 2) (Fin 2) A.F).det ≠ 0 := by simp
  have key := PrimesSupportMonomCond.relOver7 (ℓ := ℓ) hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.natNeEval2 ℓ).T.scale (R * (padicValInt ℓ u : ℝ≥0)) ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.B.realize_eq_pl]; exact grpLeMul (A.natNeEval2 ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sections e) (by rw [PrimesSupportMonomCond.matMod5 E hoff, PrimesSupportMonomCond.matMod5 E (by exact_mod_cast h₀)])
    (PrimesSupportMonomCond.truncBd2 E e _)
    (by rw [PrimesSupportMonomCond.shift3]; exact (E.saturatedHull e).chartMatLe det _ _)
  have hMatNe := PrimesSupportMonomCond.matNe A ℓ (A.dg.summable (ev 0 e) _ (PrimesSupportMonomCond.finA E e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FMS.rank S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 S)
  have gram3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hMatNe,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FMS.rank ((E.saturatedHull e).suppIdeal 1 (2 * R)))⟩
  have keyA := ENNReal.toReal_mono gram3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top gram3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 gram3).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, SatF.mul17 _ det, E.isSaturatedEqMod] at keyA
  have low := relBd21 (A.natNeEval2 ℓ) (A.B.isPurerank ℓ ((E.sections e).map (matZ A.F (ev u e)))).1 z (padicValInt ℓ u) R
  rw [(A.B.isPurerank ℓ _).2, PrimesSupportMonomCond.matMod5 E hoff] at low
  rw [SatF.matUnder, mulEqPr, E.isSaturatedEqMod, NumFieldPrimesPlaceDegData.grpPrimes]
  push_cast at keyA low
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M47030
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用和定义 toAffinePoint_18。 -/ def toAffinePoint_18 {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.exIsFac v 0 0 * p.1 + E.exIsFac v 0 1 * p.2
/-- 用下确界定义 addLeCard。 -/ def addLeCard (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SMS.Sub.comap (matZ A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matZ A.F t)) + A.B.rankLeMinpoly t S
/-- 规定秩所需满足的全称条件。 -/ def IsCoprimeSupportMonomCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 → E.saMvP ((p.1 : A.F), (p.2 : A.F)) → j < 2 * E.sumR →
    addLeCard A (E.sections (j + 1)) (BinFm.monomialRow p (j + 1)) ≤
      j * ht p * FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) + 3 * lamBinEnt (4 * E.sumR + 1)
/-- 规定秩所需满足的全称条件。 -/ def SubIsCoprimeCond : Prop :=
  ∀ (A : SmMask) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 → A.B.toGsGeo.StepGen S →
    A.dg.deg (S.map (matZ A.F (BinFm.linMat p.2 (-p.1) e))) ≤ A.dg.deg S - FMS.rank S * ht p + 2 * lamBinEnt (2 * e + 1)
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesPadicValIntCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ), E.saMvP ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).mom1) * padicValInt ℓ (toAffinePoint_18 E v p) * FMS.rank ((E.sections e).map (matZ A.F (BinFm.monomialRow p e))) -
      A.B.grpPrimes ℓ ((E.sections e).map (matZ A.F (BinFm.monomialRow p e)))
        ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.localReal ℓ (BinFm.monomialRow p e) (E.sections e)).toReal
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesIsCoprimeCond_3 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ), IsCoprime p.1 p.2 →
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j) + FMS.rank (E.sections j) * ht p - 2 * lamBinEnt (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
          FMS.rank ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpPrimes ℓ ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        addLeCard A (E.sections (j + 1)) (BinFm.monomialRow p (j + 1)) ≤ A.idlEqP ((E.rHBd ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesIsCoprimeCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.saMvP ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (2 * E.sumR)) + ht p * (radius (E.rHBd ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.sumR ^ 2) +
        (E.sumR + (E.rHBd ((p.1 : A.F), (p.2 : A.F))).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ -
        200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤ ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b (E.rHBd ((p.1 : A.F), (p.2 : A.F)))
          ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) - A.D (E.rHBd ((p.1 : A.F), (p.2 : A.F)))
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M59406
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesPadicValIntCond
open SMS SMS.Sub CSys BinFm APF.IsCoprimeInt
variable (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明 A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥。 -/ theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalNeZero.xEqY6 EvalNeZero.subEqZero3 (A.B.isPurerank ℓ ⊥).1 bot_le
    (by rw [(A.B.isPurerank ℓ ⊥).2, EvalNeZero.subEqZero10, FMS.rank_bot])).symm
/-- 求出 A.B.grpOver ℓ (S.map (matZ A.F t)) 的等价表达式。 -/ theorem grpOverEq_8 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.grpOver ℓ (S.map (matZ A.F t)) = (A.B.grpOver ℓ S).map t := by
  refine le_antisymm ?_ (PrimesSupportMonomCond.toLinMap A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      matZ A.F (a * b) = matZ A.F a * matZ A.F b := fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : matZ A.F s * matZ A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matZ A.F t * matZ A.F s = matZ A.F (1 - t * s) := by
    rw [← mul, ← show matZ A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [comapSm13 h', comapSm13 h, A.B.grpOverE, e, ← top_inf_eq (SMS.Sub.comap _ ⊥), A.B.grpOverE, subEqBot]
  exact inf_le_inf_right _ inf_le_right
/-- 改写后证明积的比较关系。 -/ theorem grpLeMul2 {z : A.M.F} (hz : A.IsFinGenerated z) (q : ℕ) (R j : ℝ) :
    (A.natNeEval2 ℓ).T.scale (j * q) (A.B.grpOver ℓ (z.step (R - j))) ≤
      (A.natNeEval2 ℓ).T.scale (R * q) ((A.natNeEval2 ℓ).realizeFiltration ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [L2F.stepEqBot]
    · rw [L2F.stepBd (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.grpOver ℓ S ∈ (A.natNeEval2 ℓ).T.C Unit := fun S => (A.B.isPurerank ℓ S).1.1
  have lub := ((A.natNeEval2 ℓ).isLUB_realizeFilt _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, singleEqMul _ _ (mem _),
    monotoneA _ ((A.natNeEval2 ℓ).T.scaleC _ _ (mem _)) ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2)]
  refine le_trans ((monotoneA _ (mem _) (mem _)).2 ((A.B.grpOver ℓ).mono step)) ?_
  rwa [A.B.realize_eq_pl]
/-- 改写后证明素进赋值的比较关系。 -/ theorem grpLeInt {z : A.M.F} (hz : A.IsFinGenerated z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.grpOver ℓ (piSp fun j : Fin e => z.step (R - j))).map (monomialRow (u, u') e) ≤
      (A.natNeEval2 ℓ).T.scale (R * padicValInt ℓ u) ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine arActMem (i := ()) fun j => mulMem7 (a := u ^ (j : ℕ)) (grpLeMul2 A ℓ hz _ R j ?_) _
  rw [PrimesSupportMonomCond.grpEqUniv] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.grpOver ℓ (z.step (R - j))).1 := comapSmIff4.1 (infIff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.normLeN ℓ _ (A.B.isPurerank ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matMem9 coord _
variable {A} {k : ℕ} (E : A.B.SuppDeg k) {p : ℤ × ℤ}
/-- 改写后证明 toAffinePoint_18 E v p 非零。 -/ theorem valueNeZero_141 (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) : toAffinePoint_18 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((toAffinePoint_18 E v p : ℤ) : A.F) = E.degNeEval v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [toAffinePoint_18, BinFm.Data.degNeEval, E.cast, matZ]
    rw [← cast, h, Int.cast_zero])
/-- 逐步推得素进赋值的比较关系。 -/ theorem grpLeInt2 (hp : E.saMvP ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.grpOver ℓ (E.sections e)).map (monomialRow p e) ≤ (A.natNeEval2 ℓ).T.scale (E.R v * padicValInt ℓ (toAffinePoint_18 E v p))
      ((A.natNeEval2 ℓ).realizeFiltration ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.sections e ≤ (piSp fun j : Fin e => (E.z v).step (E.R v - j)).map (matZ A.F (symMat (E.exIsFac v) e)) := by
    rw [show matZ A.F (symMat (E.exIsFac v) e) = symMat (matZ A.F (E.exIsFac v)) e from
      mat35 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (monoE _ ((A.B.grpOver ℓ).mono le)).trans ?_
  rw [grpOverEq_8 A ℓ (adjugateEqOne (E.one v) e), hIdL, mat38]
  exact grpLeInt A ℓ (E.fin v) (valueNeZero_141 E hp v) _ _ e
variable (A)
/-- 以 (A.B.localReal ℓ t S).toReal 为上界。 -/ theorem padicLeCols {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.grpOver ℓ S).map t ≤ (A.natNeEval2 ℓ).T.scale ϑ n.pt.1) :
    ϑ * FMS.rank (S.map (matZ A.F t)) - A.B.grpPrimes ℓ (S.map (matZ A.F t)) n ≤ (A.B.localReal ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.isPurerank ℓ (S.map (matZ A.F t))
  have low := comapNeBd (φ := 0) pure (hSTendstoMem ϑ n.pt.2) (h.trans_eq (SMS.Sub.nId _).symm)
    (by rw [neg_zero, sId pure.1]; exact PrimesSupportMonomCond.toLinMap A ℓ t S)
    (PrimesSupportMonomCond.matNe A ℓ (A.dg.summable t S hS))
  have shift := add30 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, comapNe, (A.natNeEval2 ℓ).T.rel_eq_zero_of_le (PrimesSupportMonomCond.toLinMap A ℓ t S), ENNReal.toReal_zero] at low
  rw [NumFieldPrimesPlaceDegData.grpPrimes, NumFieldPrimesPlaceDegData.localReal]
  linarith
end PrimesPadicValIntCond
open SMS SMS.Sub CSys PrimesPadicValIntCond in
/-- 改写后证明条件 PrimesPadicValIntCond。 -/ theorem finTransEq : PrimesPadicValIntCond := by
  intro A k E ℓ p v e hp
  refine padicLeCols A ℓ (PrimesSupportMonomCond.finA E e) ((grpLeInt2 ℓ E hp v e).trans_eq ?_)
  rw [GeoPlace.negNegStepEq, ← singleEqMul _ _ ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2), L2F.mul2, NNReal.coe_natCast]
  congr 1
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M09645
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesIsCoprimeCond_2
variable {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k)
/-- 证明 A.B.toGsGeo.StepGen (E.sections e)。 -/ theorem finAux_5 (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明 A.IsFinGenerated (E.rHBd q)。 -/ theorem imSubset {q : A.F × A.F} (hq : E.saMvP q) : A.IsFinGenerated (E.rHBd q) := by
  rw [← E.stepVarEq hq]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinFm.Data.stepE4, E.isSaturatedE _ hq.1]
  exact SMS.GeneratedBy.map _ (E.submSys2 (fun v => (E.fin v).2) _ _).1
/-- 证明 BinFm.IntStep (E.rHBd q) E.sumR。 -/ theorem oneInfty {q : A.F × A.F} (hq : E.saMvP q) : BinFm.IntStep (E.rHBd q) E.sumR :=
  E.stepVarEq hq ▸ E.oneInfty hq.1
/-- 改写后证明 A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0。 -/ theorem subEqZero5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0。 -/
theorem subEqZero4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) : A.B.grpPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 ℓ).realizeTop, top]
  exact mul_eq_zero_of_right _ hn
/-- 求出 (A.natNeEval2 ℓ).b y n 的等价表达式。 -/
theorem ioc3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) {n : A.X ℓ} (hn : (A.natNeEval2 ℓ).intE n = 0) :
    (A.natNeEval2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpPrimes ℓ (y.step i) n := by
  have hy' := suppMonomialIff.2 hy
  have integral : (A.natNeEval2 ℓ).b y n = ∫ c, A.B.grpPrimes ℓ (y.step c) n := by
    simp only [(A.natNeEval2 ℓ).grpOver2 y (hy'.finFldRange one_pos) n hn, NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
  rw [integral, hy'.stepEqIoc one_pos (fun S => A.B.grpPrimes ℓ S n) (subEqZero5 ℓ n) (subEqZero4 ℓ hn) (mul_one _).ge]
  simp
/-- 求出 ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i 的等价表达式。 -/ theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp
/-- 改写后证明左端表达式等于 R + y.mom1。 -/ theorem rangeEqAdd {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) :
    ∑ j ∈ Finset.range (2 * R), FMS.rank (y.step (R - j)) = R + y.mom1 := by
  rw [← hy.addEqRange, A.eNNRealLeMetric, mul_one, add_comm]
/-- 用归纳法证明左端表达式等于 ∑ i ∈ Finset.range n, (n - 1 - i) * a i。 -/ theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 改写后证明左端表达式等于 radius (E.rHBd q) ^ 2 - E.sumR ^ 2。 -/ theorem rangeEqPow {q : A.F × A.F} (hq : E.saMvP q) :
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E.sections j) - j * FMS.rank ((E.rHBd q).step (E.sumR - j))) = radius (E.rHBd q) ^ 2 - E.sumR ^ 2 := by
  simp only [E.range12 hq.1, E.stepVarEq hq]
  rw [(oneInfty E hq).powEqRk, A.eNNRealLeMetric, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, range26, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring
/-- 给出 (2 * R : ℕ) * (5 * lamBinEnt (4 * R + 1)) 的上界。 -/
theorem logBd9 (R : ℕ) : (2 * R : ℕ) * (5 * lamBinEnt (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : lamBinEnt (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [lamBinEnt, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith
end PrimesIsCoprimeCond_2
open PrimesIsCoprimeCond_2 in
/-- 逐步推得条件 PrimesIsCoprimeCond_2。 -/
theorem intFin (stepsA : PrimesIsCoprimeCond_3) (comonAux : IsCoprimeSupportMonomCond) (hclosedAux : IocStepCond) : PrimesIsCoprimeCond_2 := by
  intro A k E p 𝔓 hc hp hd
  have int := oneInfty E hp
  have fin := imSubset E hp
  have hSteps := rangeEqPow E hp
  have gam := A.dg.nonpos _ (finAux_5 E 0)
  set y := E.rHBd ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).mom1) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpPrimes ℓ (y.step ((E.sumR : ℝ) - j))
    ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.sumR), ((A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j)) +
      ht p * (FMS.rank (E.sections j) - j * FMS.rank (y.step ((E.sumR : ℝ) - j))) + FMS.rank (y.step ((E.sumR : ℝ) - j)) * L -
      5 * lamBinEnt (4 * E.sumR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.sumR), (b j + A.idlEqP (y.step ((E.sumR : ℝ) - j))) := Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [stepsA A E p 𝔓 j hc hp hd, comonAux A E p j hc hp hj, monotone4 (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  have expIdentityMemSubalgebra : ∑ j ∈ Finset.range (2 * E.sumR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y
      ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [ioc3 ℓ int ((A.natNeEval2 ℓ).intgIdL _ 0).2.1, ← Finset.mul_sum, iocEqRange2 _ fun a => A.B.grpPrimes ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.sumR), A.idlEqP (y.step ((E.sumR : ℝ) - j)) = -A.D y := by
    rw [hclosedAux A y E.sumR fin int, neg_neg, iocEqRange2 _ fun a => A.idlEqP (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * lamBinEnt _, ← Finset.mul_sum, ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.sections j), hSteps, rangeEqAdd int, expIdentityMemSubalgebra, height, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [logBd9 E.sumR]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M05414
open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace IocStepCond
/-- 改写后证明 a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i。 -/ theorem iocIff (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
/-- 改写后证明 A.idlEqP (y.step n) = 0。 -/ theorem stepEqZero_2 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.idlEqP (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SmMask.degEqZero2]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, SmMask.degEqZero]
/-- 求出 A.idlEqP (y.step a) 的等价表达式。 -/ theorem stepEqIoc_2 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (a : ℝ) :
    A.idlEqP (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.idlEqP (y.step i)) a := by
  simp only [Set.indicator_apply, iocIff, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact stepEqZero_2 hl h
/-- 改写后证明积分的等式。 -/ theorem iocEqC (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp
end IocStepCond
/-- 逐点验证条件 IocStepCond。 -/ theorem iocIntegrable : IocStepCond := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R, Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.idlEqP (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [SmMask.D, funext (IocStepCond.stepEqIoc_2 hl), integral_finsetSum _ hint]
  simp only [IocStepCond.iocEqC]
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M28140
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace IocSelfNegLeIffAddNonnegTheory
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 化简后得到左端表达式等于 u - N v。 -/ theorem subEq_131 (C : A.MvPBall k R H N z) (u : ℕ) (v : Fin k) :
    PadicValIntENNRealTheory.toAffinePoint_18 C.E v ((u : ℤ), 1) = u - N v := by
  simp [PadicValIntENNRealTheory.toAffinePoint_18, C.exIsFac v, PrimesMass.exMvIdeal, sub_eq_add_neg]
/-- 证明 radius y ≤ R。 -/ theorem filterLeB {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y ≤ R :=
  (suppMonomialIff.2 hy).exComputableCase.filterLeB R.cast_nonneg A.eNNRealLeMetric.le
/-- 逐步推得 radius y.negShift ≤ R。 -/ theorem rBd2 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : radius y.negShift ≤ R :=
  (L2F.rBd2 (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)
/-- 逐步推得 |y.mom1| ≤ R。 -/ theorem rBd5 {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R) : |y.mom1| ≤ R :=
  (L2F.sqEqNonnegLe (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)
/-- 逐步推得对数的比较关系。 -/ theorem logBound_410 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (radius x.negShift * radius y.negShift) := by
  have h := (A.natNeEval2 ℓ).distBd13 y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
  rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (radius y.negShift * (m * radius x.negShift)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (radius x.negShift * radius y.negShift) := by ring
/-- 用线性估计证明半径的比较关系。 -/ theorem sumBound_21 {E : A.B.SuppDeg k} {q : A.F × A.F} (hp : E.saMvP q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.rHBd q).negShift ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.rHBd q) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.rHBd q).mom1) * ∑ v, (E.R v - (E.z v).mom1) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, hR]
  have hlab : BinFm.IntStep (E.rHBd q) E.sumR := E.stepVarEq hp ▸ E.oneInfty hp.1
  have spanUniv_33 : (E.rHBd q).mom1 = ∑ v, (E.z v).mom1 := E.stepVarEq hp ▸ E.sum3 hp.1
  have inner : t * (E.sumR - (E.rHBd q).mom1) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mom1) * ln v := by
    rw [spanUniv_33, BinFm.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (rBd5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (rBd5 hlab)
  have dualNum2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2F.pow3 (show totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric)]
  rw [dEqAdd] at dualNum2 range ⊢
  linarith
/-- 用线性估计证明与素进赋值有关的存在性结论。 -/ theorem primesLeInt (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v, Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧ ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IsCoprimeInt.primesLeInt hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← IsCoprimeInt.logE5 all, Finset.sum_union disjointSpan]
  linarith
/-- 给出 Real.log |((u - n : ℤ) : ℝ)| 的上界。 -/ theorem logBd45 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (hHBound : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hHAux : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 hHBound).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith
/-- 给出 Real.log u 的上界。 -/ theorem logBound_327 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)
/-- 化简后得到 ht ((u : ℤ), 1) = Real.log u。 -/ theorem logEq_2 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]
end IocSelfNegLeIffAddNonnegTheory
open IocSelfNegLeIffAddNonnegTheory in
/-- 由双向不等式得到条件 LogCond_7。 -/
theorem mapNatCastMapIntCast (hEvalGtElim : PadicValIntENNRealTheory.PrimesIsCoprimeCond_2) (midAux_2 : PadicValIntENNRealTheory.LogDegCond_2) : LogCond_7 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.psIdl) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.psIdl => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have hptAux : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.psIdl) : A.F), 1) := by simp [p]
  have hp : E.saMvP ((p.1 : A.F), (p.2 : A.F)) := hptAux ▸ SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hs
  have hSLeUniv : C.rHBd u = E.rHBd ((p.1 : A.F), (p.2 : A.F)) := by rw [hptAux]; rfl
  have hCardLeR : (E.sumR : ℝ) = k * R := by simp [E, BinFm.Data.sumR, C.range]
  have hlab : BinFm.IntStep (E.rHBd ((p.1 : A.F), (p.2 : A.F))) E.sumR := E.stepVarEq hp ▸ E.oneInfty hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have hErrBd : 0 ≤ log7 2000 k R H := by unfold log7; positivity
  have hAddEqLeMulOfOneLeLeft : log7 2000 k R H ≤ (k + 1) * log7 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hErrBd]
  have hny := rBd2 hlab
  have hNyNonneg := valNN (E.rHBd ((p.1 : A.F), (p.2 : A.F))).negShift
  rw [hSLeUniv]
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR1
  · have hD := PadicValIntENNRealTheory.iocIntegrable A _ E.sumR (hSLeUniv ▸ SubBigOperatorsTheory.SupportMonomCond_3.fin C hs) hlab
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : radius (E.rHBd ((p.1 : A.F), (p.2 : A.F))).negShift = 0 := le_antisymm hny hNyNonneg
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.sumR = 0 := by simp [E, BinFm.Data.sumR, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← hCardLeR]; exact_mod_cast hR1
  have hnz : ∀ v, radius (E.z v).negShift ≤ R := fun v => (rBd2 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := primesLeInt (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have fldNorm : ∀ v, PadicValIntENNRealTheory.toAffinePoint_18 E v p = u - N v := subEq_131 C u
  have main := hEvalGtElim A E p 𝔓 isCoprime_one_right hp hd
  have sec := midAux_2 A E (2 * E.sumR) (by omega) hR1
  simp only [fldNorm] at main
  rw [logEq_2 hu] at main
  set y := E.rHBd ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := sumBound_21 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := logBound_327 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (radius y.negShift * ∑ v, radius (E.z v).negShift) + L * (radius y.negShift * ∑ v, radius (E.z v).negShift) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natNeEval2 ℓ).b y ((A.natNeEval2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (radius (E.z v).negShift * radius y.negShift) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => logBound_410 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (valNN _) hNyNonneg)
      exact (IsCoprimeInt.infLeC _ _).trans (logBd45 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, radius (E.z v).negShift ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => radius (E.z v).negShift) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, radius (E.z v).negShift := Finset.sum_nonneg fun v _ => valNN _
  have prod : L * (radius y.negShift * ∑ v, radius (E.z v).negShift) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq hCardLeR) hS hS0 (by positivity)) hL
  have hLogEqBy_162 : Real.log (2 * E.H * E.sumR) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.diteEqLeftConstEq, hCardLeR, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring, Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogEqLogLeLog_6 : Real.log (2 * (E.sumR : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [hCardLeR, mul_assoc]
  rw [hLogEqLogLeLog_6, hCardLeR] at main
  rw [hCardLeR] at mid sec hLogEqBy_162
  simp only [← hy] at mid
  have lab : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.lab]
  have hLabEq_2 : ∀ v, radius (E.z v).negShift = radius (z v).negShift := fun v => by rw [C.lab]
  simp only [Finset.sum_neg_distrib, lab] at sec
  simp only [hLabEq_2] at expIdentityMemSubalgebra prod hS0 ⊢
  have expE : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have hLogEq_108 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have hMulLeMulOfNonnegRightEq_38 := mul_le_mul_of_nonneg_right hLogEqBy_162 (sq_nonneg ((k : ℝ) * R))
  have hLogEq_88 : log7 2000 k R H = 2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold log7; ring
  have powEqZero_11 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M46407
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 限制 E.sections (j + 1) 的上界。 -/ def SupportMonomStepCond_2 : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (s : A.F) (j : ℕ), 2 ≤ k → E.saMvP (s, 1) → E.sections (j + 1) ≤ (BinFm.piSp fun i : Fin (j + 1) =>
      (E.rHBd (s, 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)).map (BinFm.symMat !![1, -s; 0, 1] (j + 1))
/-- 规定矩阵所需满足的全称条件。 -/ def PrimesRelCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (s u : A.psIdl) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s → E.saMvP (0, 1) → E.saMvP ((s : A.F), 1) →
    (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
      (A.B.grpOver ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o) ≤
      A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M65514
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace KposCeilNatCastTheory
/-- 求出 radius (E.rHBd p).negShift ^ 2 的等价表达式。 -/ theorem powEqRange_2 (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p : A.F × A.F} (hp : E.saMvP p) :
    radius (E.rHBd p).negShift ^ 2 = 2 * ∑ e ∈ Finset.range (2 * E.sumR), FMS.rank (E.sections (e + 1)) -
        (2 * E.sumR + 1) * ∑ v, (E.z v).mom1 - E.sumR * (E.sumR + 1) * A.M.mass - (∑ v, (E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum E.toData hp.1
  have b := BinFm.Data.sum3 E.toData hp.1
  rw [BinFm.Data.stepVarEq E.toData hp] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  rw [L2F.pow3 hm, b]
  linarith
/-- 求出 radius (E.rHBd p).negShift 的等价表达式。 -/
theorem sqrtSqValueNonnegEq (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) {p p' : A.F × A.F} (hp : E.saMvP p) (hp' : E.saMvP p') :
    radius (E.rHBd p).negShift = radius (E.rHBd p').negShift := by
  rw [← Real.sqrt_sq (valNN (E.rHBd p).negShift), ← Real.sqrt_sq (valNN (E.rHBd p').negShift), powEqRange_2 A E hp, powEqRange_2 A E hp']
end KposCeilNatCastTheory
open KposCeilNatCastTheory in
/-- 清除分母后证明条件 PrimesLogCond_5。 -/
theorem kposSupportMonom (hclosedAux : PadicValIntENNRealTheory.PrimesLogCond_4) (hOneEq_19 : PadicValIntENNRealTheory.PrimesSupportMonomCond_7) : PrimesLogCond_5 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hs0 : ∀ v, (0 : A.psIdl) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hAlgClosId2 : C.E.saMvP (0, 1) := by simpa using SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hs0
  have powMemSubmod_2 : A.IsFinGenerated (C.E.rHBd (0, 1)) := by simpa [SmMask.MvPBall.rHBd] using SubBigOperatorsTheory.SupportMonomCond_3.fin C hs0
  have isIntegralAux_15 : BinFm.IntStep (C.E.rHBd (0, 1)) (k * R) := by simpa [SmMask.MvPBall.rHBd] using SubBigOperatorsTheory.SupportMonomCond_3.mulGeVal C hs0
  refine ⟨PadicValIntENNRealTheory.rangeToReal A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩, fun q m => ?_⟩
  · refine (hclosedAux A C.E hAlgClosId2 s).trans ?_
    have hD := A.valNonneg4 powMemSubmod_2
    have diffExp : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logAux_6, C.lab, hCardLeR, C.diteEqLeftConstEq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) diffExp]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have vMemSubmodule_2 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsuAux : ∀ v, (((q : ℕ) ^ m : ℕ) : A.psIdl) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hKposAux : C.E.saMvP ((u : A.F), 1) := by simpa [hu] using SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hsuAux
  have e0 : C.rHBd 0 = C.E.rHBd (0, 1) := by simp [SmMask.MvPBall.rHBd]
  have e1 : C.rHBd ((q : ℕ) ^ m) = C.E.rHBd ((u : A.F), 1) := by simp [SmMask.MvPBall.rHBd, hu]
  obtain ⟨z', sr8, isIntegralAux, -, totalDegreeEqElim⟩ := A.suppLeDist powMemSubmod_2 (BinFm.IntStep.exComputableCase isIntegralAux_15) ((k : ℝ≥0)⁻¹)
  have hSupportMonomEqBy : BinFm.IntStep z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at isIntegralAux
  have G := hOneEq_19 A C.E q hAlgClosId2 vMemSubmodule_2.ne' hKposAux sr8 hSupportMonomEqBy
  rw [hvu] at G
  push_cast at G
  have addBd2 := BinFm.addBd2 A.eNNRealLeMetric C.E.toData hk 1 (by simp) (by simpa using hAlgClosId2) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hSupportMonomEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero, NNReal.coe_natCast] at addBd2
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have short := L2F.distBd2 hm z' ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1))
  rw [L2F.eqNeSimpEq] at short
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (C.E.rHBd (0, 1)).negShift := valNN _
  have hQ : radius (C.E.rHBd (0, 1)).negShift ^ 2 / k - 2 * radius (C.E.rHBd (0, 1)).negShift ≤
      (C.E.h A.eNNRealLeMetric).matUnder 1 z' (R + 1) - z'.mom1 * ∑ v, (C.E.z v).mom1 := by
    nlinarith [addBd2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) ContainsSpecialLinearPtsCondition]
  have hb : ((m : ℝ≥0) : ℝ) * ((radius (C.E.rHBd (0, 1)).negShift / k) ^ 2 - 2 * (radius (C.E.rHBd (0, 1)).negShift / k)) -
      2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k ≤
      (A.natNeEval2 q).b ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z')) := by
    have h := (A.natNeEval2 q).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (C.E.rHBd ((u : A.F), 1)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • z'))
    rw [L2F.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClBallMem : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd (0, 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • C.E.rHBd ((u : A.F), 1)).negShift = radius (C.E.rHBd (0, 1)).negShift / k := by
    rw [L2F.eqNeSimpEq, RMA.val3, sqrtSqValueNonnegEq A C.E hKposAux hAlgClosId2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX : radius (C.E.rHBd (0, 1)).negShift / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := CastSeparable.rBd7 hm (Nat.cast_nonneg _) (suppMonomialIff.2 isIntegralAux_15)
    push_cast at h
    linarith
  have step := Arithmetic.E.PminBigOperatorsTheory.ExpBd.SubmodPrimesCond.midMem (A.natNeEval2 q) _ _ z' (m : ℝ≥0) _ _ hClBallMem hX1 totalDegreeEqElim hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinAux : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) + 2 * m * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (radius (C.E.rHBd (0, 1)).negShift / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) =
        4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hinAux]
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M65154
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesRelCond
/-- 求出 (Matrix.of fun _ _ : Unit => a) * t 的等价表达式。 -/ theorem matrixEq_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R) (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]
/-- 利用外延性证明矩阵的等式。 -/ theorem matrixEq_387 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ : Unit => b := by
  ext x y
  simp [Matrix.mul_apply]
/-- 求出 BinFm.monomialRow (a, 1) e 的等价表达式。 -/ theorem supportMonomEqMatrix {R : Type} [CommRing R] (a : R) (e : ℕ) :
    BinFm.monomialRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • BinFm.coordA R e i := by
  ext x c
  simp [BinFm.monomialRow, BinFm.coordA, Matrix.sum_apply, Fin.val_inj]
/-- 给出 (BinFm.piSp V).map (BinFm.coordA K e i) 的上界。 -/
theorem supportMonomBound_2 {K : Type} [Field K] {M : FMS.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit) (i : Fin e) :
    (BinFm.piSp V).map (BinFm.coordA K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinFm.iffEquiv V x).1 hx i
  convert hx' using 1
  funext k
  simp [arEqSum, BinFm.coordA, Fin.val_inj]
variable (A : SmMask) (ℓ : Nat.Primes)
/-- 改写后证明 A.B.op ℓ t S ≤ A.B.op ℓ t S'。 -/
theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl) {S S' : (A.natNeEval2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left
/-- 给出 A.B.op ℓ t (A.B.grpOver ℓ S) 的上界。 -/ theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.psIdl) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natNeEval2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natNeEval2 ℓ).realizeTop, ← A.B.realize_eq_pl]
  exact (A.B.grpOver ℓ).mono le_top
/-- 以 V 为上界。 -/ theorem matrixLeV (a : A.psIdl) (V : A.M.Sub Unit) : V.map (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arAct A.M.W (mvPolyFractionRing (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arEqSum]
  rw [e]
  exact V.1.smul_mem _ hx
end PrimesRelCond
open PrimesRelCond in
/-- 在给定条件下推出 PrimesRelCond。 -/ theorem hsSub : ∀ (h : SupportMonomStepCond_2), PrimesRelCond := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i => (E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.grpOver ℓ ((E.rHBd ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natNeEval2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.psIdl := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.psIdl := fun i => BinFm.coordA A.psIdl (j + 1) i * BinFm.symMat g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.grpOver ℓ (E.sections (j + 1))) ≤ A.B.grpOver ℓ (V i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SMS.Sub.monoE _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map (algebraMap A.psIdl A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinFm.coordA A.psIdl (j + 1) i).map (algebraMap A.psIdl A.F) = BinFm.coordA A.F (j + 1) i := by
      ext x c
      simp [BinFm.coordA, apply_ite (algebraMap A.psIdl A.F)]
    have ht : mvPolyFractionRing (C i) * BinFm.symMat !![1, -(s : A.F); 0, 1] (j + 1) = BinFm.coordA A.F (j + 1) i := by
      rw [mvPolyFractionRing, Matrix.map_mul, hc, BinFm.mat35, Matrix.mul_assoc, ← BinFm.matE16, hg, BinFm.matEqOne3, Matrix.mul_one]
    rw [SMS.Sub.hIdL, ht]
    exact supportMonomBound_2 _ i
  have htRank : matZ A.psIdl (PadicPure.ev 0 (j + 1)) = ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g (j + 1) = 1 := by
      rw [← BinFm.matE16]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinFm.matEqOne3]
    have h0 : matZ A.psIdl (PadicPure.ev 0 (j + 1)) = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) := by
      simpa [matZ] using BinFm.mat69 (Int.castRingHom A.psIdl) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc matZ A.psIdl (PadicPure.ev 0 (j + 1))
        = BinFm.monomialRow ((0 : A.psIdl), 1) (j + 1) * BinFm.symMat !![1, -s; 0, 1] (j + 1) * BinFm.symMat g (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = BinFm.monomialRow (-s, 1) (j + 1) * BinFm.symMat g (j + 1) := by
          rw [BinFm.mat38]
          simp
      _ = _ := by
          rw [supportMonomEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixEq_324]
  have key : (A.B.grpOver ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrixAux_101, htRank]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (E.sections (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.psIdl)) (o := Fin (j + 1)), A.B.op_mul]
      exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (coef i)).trans ((A.B.matrixSub_2 ℓ _ _).trans
        ((A.B.grpOver ℓ).mono ((matrixLeV A _ _).trans (L2F.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrixEq_387, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (opSupSupEqRightLe A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact grpOverBound_7 A ℓ _ _
  have e0 : (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) = (E.sections (j + 1)).map (matZ A.F (PadicPure.ev 0 (j + 1))) := by
    rw [RedEmptyLeft.stepEqAdd E.toData h₀ j]
    congr 1
    simpa [matZ] using (BinFm.mat69 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Y
      ≤ (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
          ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        (A.natNeEval2 ℓ).T.rel ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Y := MSys.relBd2 _ _ _ _
    _ = A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end
end

section -- P.M23823
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace NeTopOfTsumNeTopCardIocTheory
variable {A : SmMask} {k : ℕ}
/-- 改写后证明A.B.localReal的不等关系。 -/ theorem topDistinct_3 (E : A.B.SuppDeg k) (ℓ : Nat.Primes) (e : ℕ) :
    A.B.localReal ℓ (PadicPure.ev 0 e) (E.sections e) ≠ ⊤ := by
  have sum := A.dg.summable (PadicPure.ev 0 e) (E.sections e) (E.submSys2 (fun v => (E.fin v).2) e e).2
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top sum ℓ (by rw [htop, ENNReal.mul_top hℓ])
/-- 以 PadicValIntENNRealTheory.rangeToReal A E ℓ 为上界。 -/
theorem stepBoundAux_39 (frobFiber : PadicValIntENNRealTheory.PrimesRelCond) (E : A.B.SuppDeg k) {s u : A.psIdl} {G : ℕ} (hk : 2 ≤ k)
    (hs : s ≠ 0) (hu : u ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : A.F), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a) ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) ≤ PadicValIntENNRealTheory.rangeToReal A E ℓ := by
  set f : ℤ → ℝ := fun a => A.B.relReal2 ℓ (u ^ G) ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := E.stepVarEq h0 ▸ E.oneInfty h0.1
  have hI1 : BinFm.IntStep (E.rHBd ((s : A.F), 1)) E.sumR := E.stepVarEq h1 ▸ E.oneInfty h1.1
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : A.F), 1)).anti (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, NumFieldPrimesPlaceDegData.relReal2, e0, e1]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        rw [not_lt] at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, NumFieldPrimesPlaceDegData.relReal2, e0]
      rw [(A.natNeEval2 ℓ).T.rel_eq_zero_of_le (((A.B.grpOver ℓ).mono bot_le).trans le_sup_left), ENNReal.toReal_zero]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) ≤ (A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))).toReal := by
    intro j _
    have hstepA := frobFiber A E ℓ s u j G hk hs hu h0 h1
    simp only [hf, NumFieldPrimesPlaceDegData.relReal2]
    push_cast
    exact ENNReal.toReal_mono (topDistinct_3 E ℓ (j + 1)) hstepA
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a := (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ => ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) := Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), (A.B.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))).toReal := Finset.sum_le_sum hinAux
    _ = PadicValIntENNRealTheory.rangeToReal A E ℓ := rfl
/-- 以 logAux_6 2000 k R H 为上界。 -/ theorem logBd9 (k R H : ℕ) :
    400 * ((k * R : ℕ) : ℝ) ^ 2 * Real.log (2 * (H : ℝ) * (k * R : ℕ)) ≤ logAux_6 2000 k R H := by
  have diffExp : 0 ≤ Real.log (2 * (H : ℝ) * (k * R : ℕ)) := by
    have h := Real.log_natCast_nonneg (2 * H * (k * R))
    push_cast at h ⊢
    exact h
  have hsq : (0 : ℝ) ≤ ((k * R : ℕ) : ℝ) ^ 2 := by positivity
  unfold logAux_6
  push_cast at diffExp hsq ⊢
  nlinarith [mul_nonneg hsq diffExp]
end NeTopOfTsumNeTopCardIocTheory
open NeTopOfTsumNeTopCardIocTheory in
/-- 逐步推得条件 PrimesStepCond。 -/
theorem toRealZero (hclosedAux : PadicValIntENNRealTheory.PrimesLogCond_4) (frobFiber : PadicValIntENNRealTheory.PrimesRelCond) : PrimesStepCond := by
  intro A k R H N z C q s u G L a₀ hk hs hu hN hsN hL
  have h0 : C.E.saMvP (0, 1) := by
    have h := SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C (s := 0) fun v e => hN v (by exact_mod_cast e.symm)
    simpa using h
  have h1 : C.E.saMvP ((s : A.F), 1) := SubBigOperatorsTheory.SupportMonomCond_3.exMvPEval C hsN
  have hSummableEqBy : C.rHBd 0 = C.E.rHBd (0, 1) := by simp [SmMask.MvPBall.rHBd]
  have hCardLeR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  set inrEqSubmod : ℝ := ∑ v, A.D (z v) - A.D (C.rHBd 0) + logAux_6 2000 k R H with hBelowMemRange
  set f : ℤ → ℝ := fun a => A.B.indepCondNorm q (u ^ G) ((C.rHBd 0).step a) ((C.rHBd s).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubmod := by
    classical
    set S := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ (u ^ G)).natAbs).erase q with hS
    have hT := hclosedAux A C.E h0 S
    rw [hCardLeR, C.diteEqLeftConstEq] at hT
    simp only [C.lab] at hT
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ S, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L), A.B.relReal2 ℓ (u ^ G) ((C.E.rHBd (0, 1)).step a)
            ((C.E.rHBd ((s : A.F), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, NumFieldPrimesPlaceDegData.indepCondNorm, Finset.mul_sum, SmMask.MvPBall.rHBd, hS]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ S, Real.log ℓ * PadicValIntENNRealTheory.rangeToReal A C.E ℓ := Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (stepBoundAux_39 frobFiber C.E hk hs hu h0 h1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ S, PadicValIntENNRealTheory.rangeToReal A C.E ℓ * Real.log ℓ := Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubmod := by
          rw [hBelowMemRange, hSummableEqBy]
          linarith [logBd9 k R H]
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubmod) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M96569
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
/-- 以 !![1, s; 0, 1] 定义此量。 -/ def matrixAux_261 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]
/-- 用E.sections定义 subAux_80。 -/ def subAux_80 {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k) (s : A.psIdl) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.sections e).map (mvPolyFractionRing (symMat (matrixAux_261 s) e))
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end
