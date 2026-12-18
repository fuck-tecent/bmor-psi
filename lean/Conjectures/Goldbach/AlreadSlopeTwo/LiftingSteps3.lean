import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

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

/-! 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 -/

section -- P.M15581
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 逐步推得条件 DepStdCond_3。 -/
theorem depFinrankBound (depCond_8 : DepCond_3) (ref : DepStdCond_4) (good : DepStdCond) (weierstrassPE : DepPrimesCond_4) (top : DepPrimesCond_3)
    (mvP4 : DepPrimesCond_7) (small : DepPrimesCond_9) (mvPEqLam : DepPrimesCond_6) (mvPDvdEval : DepPrimesCond_8) (atTopAlgebraMap : DepPrimesCond_10) :
    DepStdCond_3 := by
  intro A n ι _ _ K dep τ hK sh rkBd7 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, oneDivisibility, clean⟩ := good K dep τ hK.num sh R rkBd7 M hc hM hM'
  obtain ⟨valuationBound, mv, existsFull, off⟩ := atTopAlgebraMap K dep τ hK.num sh R q m hq
  have r := depCond_8 K dep τ hK.num sh
  refine ⟨⟨q, R.mvPEqEval q m, R.F, logLeRk2 K dep τ ∘ algMap K dep τ, fun l => m * rangeInc K τ l, mv, hq.le,
    ((A.natNeEval2 q).intgIdL _ 0).2.1, R.depFilter, fun α => ⟨(r.kind.2 α ▸ (r.size (algMap K dep τ α)).1 :), (r.size _).2⟩, valuationBound, existsFull,
    fun z hz => (off z hz).2.2, (weierstrassPE K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, mvP4 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, oneDivisibility, fun ω hω hτ => ⟨R.sub19 q m ω, ((A.natNeEval2 q).intgIdL _ 0).2.1,
    mvPEqLam K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp => ?_⟩⟩
  have two := off z fun l I => (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact mvPDvdEval K dep τ hK.num sh R q m hq ω z _ (fun l h => h.elim (supp l) (two.1 l)) two.2.1
/-- 将 finishAux、arithmeticAllDegreesForm_7 等组织成一组数据。 -/ structure SchemeBranchSmoothCurveIntegralData : Prop where
  finishAux : HeightTransferCond_16
  arithmeticAllDegreesForm_7 : HeightTransferCond_22
  transfer : HeightTransferCond
  finishAux_9 : HeightTransferCond_23
  finishAux_4 : HeightTransferCond_8
  finishAux_3 : HeightTransferCond_11
  finishAux_6 : HeightTransferCond_14
  finishAux_10 : HeightTransferCond_15
  finishAux_12 : HeightTransferCond_26
  finishAux_15 : HeightTransferCond_9
  finishAux_8 : HeightTransferCond_12
  finishAux_11 : HeightTransferCond_13
  finishAux_2 : HeightTransferCond_10
  midpoint : HeightTransferCond_18
  finishAux_5 : HeightTransferCond_17
  finishAux_13 : TypCondCardCondCond_2
  finishAux_14 : HeightTransferDepCondCond_5
  finishAux_16 : ArithAllDegreesFormCond_35
/-- 逐步推得条件 SlopeEstimate。 -/
theorem transferHeightTransfer (arith : ∃ A : AGG, IsFrobeniusRankInvariant A) (extend : NumFieldCond_14) (bGt : ModelCondCond_3) (finishAux_18 : NumFieldPrimesCond)
    (aevalCEqIntCast : ArithAllDegreesFormCond_7) (finishAux_20 : NumFieldDifferentIdealCond) (finrankFinrankPos_18 : NumFieldFinrankCond_75) (lamDiscrHbHlift : NormedAddCommGroupInnerProduct_5)
    (finishAux_19 : NumFieldIndicatorEq) (level : MaxLogCond_3) (evalEqPow : SchemeBranchSmoothCurveIntegralData)
    (st : BirationalData) : SlopeEstimate := by
  have finishAux : NumFieldCond_3 := evalEqPow.finishAux finishAux_18
  have arithmeticAllDegreesForm_7 : NumFieldExpCond_2 := evalEqPow.arithmeticAllDegreesForm_7
  have transfer : HtTransferA := evalEqPow.transfer finishAux
  have finishAux_9 : ArithAllDegreesFormCond_12 := evalEqPow.finishAux_9
  have finishAux_4 : TypCond_2 := evalEqPow.finishAux_4
  have finishAux_3 : SubmodDecCond := evalEqPow.finishAux_3
  have finishAux_6 : SubmodFamCond := evalEqPow.finishAux_6
  have finishAux_10 : SubmodElimCond := evalEqPow.finishAux_10
  have finishAux_12 : SubmodFamCond_2 := evalEqPow.finishAux_12 finishAux transfer finishAux_4
  have finishAux_15 : SubmodCardCond_7 := evalEqPow.finishAux_15 finishAux transfer finishAux_4 finishAux_3
  have finishAux_8 : PminInjectiveCond := evalEqPow.finishAux_8 finishAux arithmeticAllDegreesForm_7
  have finishAux_11 : SubmodTopCond := evalEqPow.finishAux_11 finishAux finishAux_4 finishAux_8
  have finishAux_2 : SubmodLocCond_2 := evalEqPow.finishAux_2 finishAux transfer finishAux_4
  have finishAux_7 : SubgroupEquivCond_2 := st.liouvilleAux_83 transfer (st.liouvilleAux_80 finishAux transfer st.depInd (st.liouvilleAux_82 st.depInd))
  have midpoint : PlaceMatrixCond := evalEqPow.midpoint
  have finishAux_5 : SubmodCond_15 := evalEqPow.finishAux_5 finishAux_4 finishAux_3
  have finishAux_13 : MetricSpaceDistCond := evalEqPow.finishAux_13
  have finishAux_14 : CardMembershipCardCond := evalEqPow.finishAux_14
  have finishAux_16 : PrimesResCond := evalEqPow.finishAux_16 finishAux_18
  have finish : SubmodSubgroupEquivCond := st.finish finishAux finishAux_9 finishAux_4 finishAux_3
  have liouvilleAux_54 : BaseLiftCond := st.liouvilleAux_54 finishAux finishAux_4 finishAux_3 finishAux_6 finish
  have liouvilleAux_50 : BddDeg := st.liouvilleAux_50 finishAux transfer finishAux_6 finishAux_5 finish
  have liouvilleAux_65 : ElimLogCond := st.liouvilleAux_65 finishAux arithmeticAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6 finishAux_8 finishAux_13 finish
  have liouvilleAux_70 : CardCond_9 := st.liouvilleAux_70 finishAux finishAux_9 finishAux_4 finishAux_3 finishAux_6 finishAux_15 finish
  have liouvilleAux_47 : ElimLogCond_2 := st.liouvilleAux_47 finishAux finishAux_3 finishAux_6 finishAux_10 finish
  have liouvilleAux_53 : NumFieldCond_7 := st.liouvilleAux_53 aevalCEqIntCast finishAux_20 finrankFinrankPos_18 lamDiscrHbHlift
  have codeEquivFin : RankInjOnCond := st.codeEquivFin
  have liouvilleAux_68 : MatrixMatrixCondCond := st.liouvilleAux_68 codeEquivFin
  have swapAt : SubmodIsUnitCond := st.swapAt finishAux_4 codeEquivFin
  have liouvilleAux_58 : TopBotCond_4 := st.liouvilleAux_58 finishAux_4 codeEquivFin
  have hflatCharZero : TopBotCond_3 := st.hflatCharZero finishAux_6
  have liouvilleAux_66 : SubmodTopCond_3 := st.liouvilleAux_66 finishAux finishAux_11 codeEquivFin
  have liouvilleAux_69 : SubmodTopCond_2 := st.liouvilleAux_69 finishAux arithmeticAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12 finishAux_9 swapAt liouvilleAux_66
  have liouvilleAux_31 : PrimesSubgroupEquivCond_2 := st.liouvilleAux_31
  have hMap_30 : TopBotCond_2 := st.hMap_30 finishAux arithmeticAllDegreesForm_7 finishAux_4 finishAux_3 finishAux_6 finishAux_12
    finishAux_9 finishAux_13 finish codeEquivFin liouvilleAux_58 liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_64 : BddDegreeCond_5 := st.liouvilleAux_64 finishAux arithmeticAllDegreesForm_7 finishAux_3 finishAux_6 finishAux_12 finishAux_9 finish
    codeEquivFin swapAt liouvilleAux_66 liouvilleAux_69 liouvilleAux_31
  have liouvilleAux_51 : MatrixCondCond_2 := st.liouvilleAux_51 finishAux finishAux_3 finishAux_6 finish liouvilleAux_54 liouvilleAux_50 codeEquivFin liouvilleAux_68
  have liouvilleAux_55 : BaseCardCond := st.liouvilleAux_55 arithmeticAllDegreesForm_7 liouvilleAux_54 liouvilleAux_70 codeEquivFin hflatCharZero liouvilleAux_64 liouvilleAux_51
  have liouvilleAux_61 : LiftSingleCond := st.liouvilleAux_61 liouvilleAux_54 liouvilleAux_50 liouvilleAux_65 liouvilleAux_70 liouvilleAux_47
  have liouvilleAux_46 : CardMembershipBaseCond := st.liouvilleAux_46 liouvilleAux_54 liouvilleAux_61
  have liouvilleAux_62 : CardSubmodEqCond := st.liouvilleAux_62 liouvilleAux_54 codeEquivFin hflatCharZero hMap_30 liouvilleAux_51
  have liouvilleAux_60 : SubmodEqPhaseCond := st.liouvilleAux_60 liouvilleAux_62 liouvilleAux_55 liouvilleAux_51
  have liouvilleAux_56 : CardCond_17 := st.liouvilleAux_56 aevalCEqIntCast arithmeticAllDegreesForm_7 codeEquivFin hflatCharZero liouvilleAux_64 liouvilleAux_55 liouvilleAux_60
    (st.liouvilleAux_79 liouvilleAux_55 liouvilleAux_51)
    liouvilleAux_51
  have arithmeticCond : ArithCond_8 := st.arithmeticCond transfer
  have liouvilleAux_2 : ArithCond_7 := st.liouvilleAux_2 finishAux transfer finishAux_4 finishAux_3 finishAux_2 arithmeticCond
  have liouvilleAux_6 : DepMatrixDepCond := st.liouvilleAux_6
  have liouvilleAux_26 : SubmodLocCond := st.liouvilleAux_26 finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_9 : DepCond_10 := st.liouvilleAux_9 liouvilleAux_2 liouvilleAux_6
  have liouvilleAux_5 : SubmodCardCond_5 := st.liouvilleAux_5 finishAux_6
  have liouvilleAux_3 : FamDistCond := st.liouvilleAux_3 finishAux finishAux_9 finishAux_3 finishAux_12 arithmeticCond
  have liouvilleAux_13 : PrimesLocCond := st.liouvilleAux_13
  have liouvilleAux_45 : StdSubmodCond := st.liouvilleAux_45 finishAux finishAux_4 finishAux_3 finishAux_15 liouvilleAux_6
  have liouvilleAux_29 : SubmodSubgroupEquivCond_3 := st.liouvilleAux_29 finishAux arithmeticAllDegreesForm_7 finishAux_3 finishAux_11
  have liouvilleAux_17 : StdLogCond := st.liouvilleAux_17 finishAux arithmeticAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29
  have liouvilleAux_67 : SubmodSubgroupEquivCond_2 := st.liouvilleAux_67 finishAux transfer finishAux_4 finishAux_3 arithmeticCond
  have exMatDiagonal : BlockCopies := st.exMatDiagonal arithmeticCond liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_67
  have upperBound : PrimesSubCond_2 := st.upperBound
  have linearIndependentFintypeCardLe : PrimesSubgroupEquivCond := st.linearIndependentFintypeCardLe
  have liouvilleAux : DepCond_3 := st.liouvilleAux
  have liouvilleAux_38 : DepCond_4 := st.liouvilleAux_38 liouvilleAux
  have liouvilleAux_4 : DepCond_5 := st.liouvilleAux_4 finishAux_9 liouvilleAux
  have liouvilleAux_12 : DepCond_8 := st.liouvilleAux_12 finishAux_9 liouvilleAux liouvilleAux_4
  have liouvilleAux_41 : DepStdCond_4 := st.liouvilleAux_41 liouvilleAux liouvilleAux_45 liouvilleAux_26 exMatDiagonal
  have pointRep : DepStdCond := st.pointRep finishAux transfer liouvilleAux arithmeticCond liouvilleAux_17
  have liouvilleAux_14 : DepPrimesCond := st.liouvilleAux_14 liouvilleAux liouvilleAux_13
  have liouvilleAux_15 : DepPrimesCond_4 := st.liouvilleAux_15 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14
  have liouvilleAux_11 : DepPrimesCond_2 := st.liouvilleAux_11 finishAux st.existsDisjointRenaming liouvilleAux liouvilleAux_38 liouvilleAux_5
  have denDom : ExplicitInequalitiesCond := st.denDom midpoint liouvilleAux_4
  have liouvilleAux_16 : DepPrimesCond_5 := st.liouvilleAux_16 liouvilleAux_15 denDom
  have liouvilleAux_40 : DepPrimesCond_3 := st.liouvilleAux_40 (st.liouvilleAux_81 finishAux) finishAux_7 arithmeticCond liouvilleAux_15 liouvilleAux_11 liouvilleAux_16
  have liouvilleAux_42 : DepPrimesCond_7 := st.liouvilleAux_42 liouvilleAux liouvilleAux_4 liouvilleAux_12 liouvilleAux_26 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_36 : DepPrimesCond_9 := st.liouvilleAux_36 liouvilleAux liouvilleAux_38 liouvilleAux_5 liouvilleAux_15
  have liouvilleAux_34 : DepPrimesCond_6 := st.liouvilleAux_34 liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_39 : DepPrimesCond_8 := st.liouvilleAux_39 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_37 : DepPrimesCond_10 := st.liouvilleAux_37 liouvilleAux liouvilleAux_38 liouvilleAux_5
  have liouvilleAux_32 : DepSpecialisesElimCond := st.liouvilleAux_32 finishAux_4 liouvilleAux_6
  have liouvilleAux_19 : DepMatrixCond_3 := st.liouvilleAux_19 finishAux_2 liouvilleAux liouvilleAux_4 arithmeticCond liouvilleAux_2 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_33 : DepMatrixCond_4 := st.liouvilleAux_33 finishAux_2 arithmeticCond liouvilleAux_2
  have liouvilleAux_22 : DepStdCond_5 := st.liouvilleAux_22 liouvilleAux liouvilleAux_4 liouvilleAux_45 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 arithmeticCond liouvilleAux_33
  have liouvilleAux_20 : DepCond_7 := st.liouvilleAux_20 finishAux finishAux_4 finishAux_3 arithmeticCond
  have liouvilleAux_35 : DepSubCond_2 := st.liouvilleAux_35 finishAux
  have liouvilleAux_8 : DepSubCond := st.liouvilleAux_8 finishAux liouvilleAux liouvilleAux_5 liouvilleAux_35
  have liouvilleAux_7 : DepSubgroupEquivCond := st.liouvilleAux_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_20 liouvilleAux_35
  have liouvilleAux_10 : DepForAllDataCond := st.liouvilleAux_10 finishAux liouvilleAux_32 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_21 : DepIntegralEqCond := st.liouvilleAux_21 finishAux_2 arithmeticCond liouvilleAux_2 liouvilleAux_10 upperBound
  have corner : DepDist := st.corner finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3
  have liouvilleAux_23 : DepCond_9 := st.liouvilleAux_23 finishAux_2 arithmeticCond liouvilleAux_6 liouvilleAux_10
  have liouvilleAux_27 : DepDepCondCond := st.liouvilleAux_27 liouvilleAux_6 liouvilleAux_8 liouvilleAux_7
  have congruence : ToBlocksCond := st.congruence arithmeticAllDegreesForm_7 arithmeticCond liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_29 liouvilleAux_19
    liouvilleAux_20 liouvilleAux_8 liouvilleAux_7
  have liouville : Liouville := st.liouville liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3 linearIndependentFintypeCardLe
    liouvilleAux_10 liouvilleAux_21 corner
  have reduction : NumRk := st.reduction finishAux arithmeticAllDegreesForm_7 liouvilleAux liouvilleAux_5 liouvilleAux_8 liouvilleAux_7
  have liouvilleAux_28 : OrderReductionHypothesesDepCond := st.liouvilleAux_28
  have othersAux : DepStdCond_2 := st.othersAux aevalCEqIntCast arithmeticAllDegreesForm_7
  have liouvilleAux_24 : DepOrderReductionHypothesesCond := st.liouvilleAux_24 arithmeticAllDegreesForm_7 liouvilleAux_28
  have liouvilleAux_25 : DepMatrixCond_2 := st.liouvilleAux_25 liouvilleAux_6
  have hPointRepEq : DepStdCond_3 := depFinrankBound liouvilleAux liouvilleAux_41 pointRep liouvilleAux_15 liouvilleAux_40 liouvilleAux_42
    liouvilleAux_36 liouvilleAux_34 liouvilleAux_39 liouvilleAux_37
  have liouvilleAux_43 : StdOrderReductionHypothesesCond := st.liouvilleAux_43 liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22
    liouvilleAux_23 liouvilleAux_27 congruence liouville reduction liouvilleAux_24
  have liouvilleAux_52 : NumFieldLogFinrankCond_2 := st.liouvilleAux_52
  have liouvilleAux_18 : ContainsSpecialLinearCardCond_10 := st.liouvilleAux_18 finishAux_14
  have liouvilleAux_30 : LamExpCond := st.liouvilleAux_30
  have liouvilleAux_57 : SubmodCond_19 := st.liouvilleAux_57 liouvilleAux_30
  have liouvilleAux_63 : SubmodInsertRangeCond := st.liouvilleAux_63 finishAux_18 liouvilleAux_18 liouvilleAux_30
  have liouvilleAux_49 : SubmodCond_21 := st.liouvilleAux_49 liouvilleAux_30 liouvilleAux_57 liouvilleAux_63 liouvilleAux_46
  have liouvilleAux_48 : LogFinrankSubmodCond := st.liouvilleAux_48 arithmeticAllDegreesForm_7 liouvilleAux_30
  have liouvilleAux_59 : LogFinrankSubmodCond_2 := st.liouvilleAux_59 finishAux arithmeticAllDegreesForm_7 finishAux_3 liouvilleAux_56 liouvilleAux_30 liouvilleAux_57 liouvilleAux_49
  intro F _ _ T s m J hyp one hJA
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := nonempDeg A₀
  obtain ⟨B, dg, elimA3⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.UFRep.powBoundAux_74 hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := liouvilleAux_52 F T.n m J n0 nm hJA
  obtain ⟨G⟩ := finishAux_19 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := liouvilleAux_53 F T.n n0
  obtain ⟨s₁, s₂⟩ := liouvilleAux_18 F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, facBd, sizes, -, ξ, cont⟩ := level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : SmMask := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, pMemIdeal⟩ := finishAux_16 (A := A) S₀ ξ (bGt A) (S₀.hValueNonneg_3.trans num.zilberHeights.2.1) cont
  have pre : sm22 (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω := ⟨par, num, facBd, pMemIdeal, sizes, elimA3⟩
  exact liouvilleAux_43 (A := A) T (insertRangeSubmod S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨liouvilleAux_48 pre, (liouvilleAux_59 pre).1, (liouvilleAux_59 pre).2⟩ hyp one rfl tol
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M72536
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
/-- 求出 (APF.RMA.box u.negShift w.negShift) 的等价表达式。 -/
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u.negShift w.negShift) = (APF.RMA.box u w).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 用多项式估计证明 √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12)。 -/ private theorem mulLePow_29 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) : √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0Aux : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]
/-- 清除分母后证明条件 DepCondCond_5。 -/ theorem varArithDep_3 : DepCondCond_5 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ hK hS R q m hg ω hω hclAux x hx
  have hR := liouvilleAux K dep τ hK hS
  have hG := liouvilleAux_4 K dep τ hK hS
  have L := liouvilleAux_2 K hK R.F (K.mvPIffEval (mat2 dep))
  have evalEqZero_3 : K.S.FamA R.F ((10 : ℕ) * K.π) := ((liouvilleAux_5 K hK).2 R.F (logLeRk2 K dep τ ∘ algMap K dep τ) R.depFilter hR.card.2.2).1
      (fun α => (hR.size (algMap K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.ssrMvP R.F (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (R.Θ ω) (K.erA 60) 100 1 := R.depMatrix ω
  have hxNAux := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hLtOfLeOfLtEq_3 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.powBoundAux_13 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.oneLePow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hMulEqZeroE : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have hLiouvilleEq := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ evalEqZero_3 hΘ hxNAux (by norm_num) (by norm_num) hLtOfLeOfLtEq_3
  have derivationRatFunc_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ evalEqZero_3 hx hx (by norm_num) (by norm_num) hMulEqZeroE
  have hTotalDegreeEqBy_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ evalEqZero_3 hΘ hΘ (by norm_num) (by norm_num) q0
  have hOneDistinct_2 : ∀ β : InrD dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.InrD.submatId β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.InrD.submatId β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have subA6 := (hG.depAux_13 1 0 (fun β => ω (G.InrD.submatId β)) hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at subA6
  have hRealEq_3 := hG.realAux_19 ω hω
  have hLam_6 := hG.hDepLeLam ω
  have hQ := hK.leTransOnePosLe
  have hlam := hK.lamBound_3
  have hJA := hK.valuePos_3
  have hL0Aux := hK.valuePos_8
  have hZeroLeEq := (hK.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_3 := (hK.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_4 := (hK.powLeLeOneInvPosLe (Nat.zero_le 37)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamNonneg_2 : 0 ≤ K.lam := hK.lamStrictBd.le
  have hLamEqBy_10 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.powLeF (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have hLamEqBy_8 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.powLeF (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have ctbleAlgNums : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg_2
  have mat52 : ((K.Q ^ 13 : ℕ) : ℝ) * K.erA 50 = K.erA 37 := by
    rw [Nat.cast_pow]; exact hK.powEq_4 rfl
  have hnx : radius x.negShift ≤ K.Q * K.lam := by
    have := (abs_le.1 derivationRatFunc_2.2.2.1).2
    linarith
  have hnt : radius (R.Θ ω).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hTotalDegreeEqBy_2.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hLiouvilleEq.1).2
    linarith
  have hdc : dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric) _ _).trans hD
  have isInt183 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift := L2F.eqNeSimpEq _ _
  rw [isInt183] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have diffExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableEq : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.logDetEqMax.1))
  have hValueNonneg_33 := hg.lo
  have real67 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erA 11 * K.J := by
    simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
  have hAddEqFromBlocks : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.powEq_14
  have hLam_3 : K.erA 11 ≤ K.erA 10 := hK.powLeLeOneInvPosLe (by norm_num)
  have hValuePosEq_2 := hK.valPos4 10
  have hValuePosEq := hK.valPos4 11
  have triA : radius (R.Θ ω).negShift ≤ (K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : radius (R.Θ ω).negShift ≤ dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) := dist_triangle _ _ _
    rw [RMA.val3, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.sub19 q m ω) (R.mvPEqEval q m) ≤ m * radius (R.Θ ω).negShift := by
      unfold DepSmDep.sub19 DepSmDep.mvPEqEval
      rw [RMA.boxE]
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans_eq ?_
      rw [← negAddRevEq_2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3, NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd diffExp.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * radius (R.Θ ω).negShift ≤ K.L * radius (R.Θ ω).negShift := mul_le_mul_of_nonneg_right hIntegrableEq (valNN _)
    have h₃ := mul_le_mul_of_nonneg_left triA hL0Aux.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) = K.J * radius x.negShift + 8 / 10 * (K.erA 11 * K.J) := by
      rw [← real67, ← hAddEqFromBlocks]; ring
    have h₅ : K.erA 11 * K.J ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right hLam_3 hJA.le
    have h₆ : 0 ≤ K.erA 11 * K.J := by positivity
    linarith
  ·
    unfold DepSmDep.sub19 DepSmDep.mvPEqEval
    rw [RMA.boxE]
    have g1 := K.S.bGt.twist.mvPEqLam q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have my : K.SubmodCond_8 1 R.y₀ := R.inlDep.1
    have mΘ : K.SubmodCond_8 1 (R.Θ ω) := (R.depMatrix ω).1
    have g2 := K.S.bGt.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hLe_4]) _)
    rw [NNReal.coe_natCast] at g2
    have hLogEqBy_32 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 := hclAux.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.matrixSupportMonom q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hLogEqBy_32] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * radius (R.Θ ω).negShift ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := mulLePow_29 hK.starPos hm1 (valNN _) hcd
    have powEqMul : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [RealDep.L]; field_simp
    have powEqMul2 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) = 8 / 10 * (K.erA 11 * K.J) := by
      simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
    have hPowEqBy_48 : K.J / (K.Q : ℝ) ^ 43 ≤ K.erA 11 * K.J := by
      have h₁ : K.erA 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [RealDep.LamLowDepData.lamEq_4]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) := mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.erA 43 * K.J ≤ K.erA 11 * K.J := mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 := by
      have := valNN (R.Θ ω).negShift
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.erA 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hIntegrableEq hS1
      have h₂ : radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0Aux.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hValLeOne := valNN v.negShift
    set cd := A.B.matrixSupportMonom q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hCEqAdd
    have hSquarefreeEq_2 : Real.log (q : ℕ) * (radius v.negShift * √(2 * cd)) ≤ radius v.negShift * (28 / 10 * (K.erA 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hValLeOne)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hValLeOne
      calc Real.log (q : ℕ) * (radius v.negShift * √(2 * cd))
          = Real.log (q : ℕ) * radius v.negShift * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * radius v.negShift * (m * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := h₁
        _ = radius v.negShift * ((m : ℝ) * Real.log (q : ℕ) * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := RMA.matLeDist v.negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift (R.Θ ω).negShift
    rw [isInt183, RMA.matE2, cN] at hip
    have hDistEqBy_5 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) * (radius v.negShift * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift) ≤
        radius v.negShift * (8 / 10 * (K.erA 11 * K.J)) := by
      have h₁ := mul_le_mul hIntegrableEq (mul_le_mul_of_nonneg_left hDistEqBy_5 hValLeOne) (mul_nonneg hValLeOne dist_nonneg)
        hL0Aux.le
      calc _ ≤ K.L * (radius v.negShift * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = radius v.negShift * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [real67]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hAddEqFromBlocks]; exact mul_le_mul_of_nonneg_right hIntegrableEq (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hValueNonneg_33 (pow_pos hK.starPos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [RealDep.L]; field_simp
      linarith
    have hPowEqDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJA (pow_pos hK.starPos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 := abs_le.2 ⟨by linarith, by linarith⟩
    have hMatrixEq_19 := RMA.matLeMul v.negShift x.negShift
    have powEq_9 : -(radius v.negShift * (K.erA 46 * K.J)) ≤ ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift| ≤
          K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hMatrixEq_19.trans (mul_le_mul_of_nonneg_left hnx hValLeOne)) (abs_nonneg _)
          hPowEqDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) = radius v.negShift * (K.erA 46 * K.J) := by
        rw [RealDep.LamLowDepData.lamEq_4]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift)
      linarith
    have hE : K.erA 46 * K.J + 36 / 10 * (K.erA 11 * K.J) ≤ K.erA 10 * K.J := by
      have h₁ : K.erA 46 * K.J ≤ K.erA 11 * K.J := mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      have h₂ : 100 * K.erA 11 * K.J ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right (hK.mulBoundAux_6 (by norm_num)) hJA.le
      have h₃ : 0 ≤ K.erA 11 * K.J := by positivity
      linarith
    have hEImpl := mul_le_mul_of_nonneg_left hE hValLeOne
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hIsIntegralEqBy_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M72520
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace BlockCopies
/-- 将 V、R 等组织成一组数据。 -/ structure MetDep (A : SmMask) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  gramA : Fintype V
  gram2 : DecidableEq V
  gram3 : Fintype R
  gramAux_5 : DecidableEq R
  Z : V → sm16
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.psIdl
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset MAI
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType72520 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType72520 实例。 -/ local instance fieldProjection72520Aux1Part0 : fieldProjectionType72520 @MetDep.gramA := @MetDep.gramA
/-- 为类型推断提供 fieldProjectionType72520 实例。 -/ local instance fieldProjection72520Aux1Part1 : fieldProjectionType72520 @MetDep.gram2 := @MetDep.gram2
/-- 为类型推断提供 fieldProjectionType72520 实例。 -/ local instance fieldProjection72520Aux1Part2 : fieldProjectionType72520 @MetDep.gram3 := @MetDep.gram3
/-- 为类型推断提供 fieldProjectionType72520 实例。 -/ local instance fieldProjection72520Aux1Part3 : fieldProjectionType72520 @MetDep.gramAux_5 := @MetDep.gramAux_5
variable {A : SmMask} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]
/-- 要求 DifferentiableIcc I₀ p.1 等条件。 -/ def ElimInlInrCond (K : RealDep A n) (Z₀ : 𝒮 → sm16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MAI) (s : MetDep A n 𝒮)
    (p : sgEquiv × (s.V → sm16) × Finset MAI) : Prop := DifferentiableIcc I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set MAI)) ∧
    (∀ P, MatrixCond_2 P fun α => inlElim s.w α ∘ Sum.inr) ∧ LocMes (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.ssrMvP (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (inlElim s.w) (inlInr_5 s.a s.a) (APF.RMA.box s.y (p.1 • s.y))
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧ valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 * valLtOne K.S s.a 0
open Classical in
/-- 根据条件分段定义 comapEqVal。 -/ def comapEqVal (K : RealDep A n) (Z₀ : 𝒮 → sm16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MAI) (s : MetDep A n 𝒮) :
    sgEquiv × (s.V → sm16) × Finset MAI := if h : ∃ p, ElimInlInrCond K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)
/-- 证明关于ElimInlInrCond的断言。 -/ theorem unfoldAux_11 {K : RealDep A n} {Z₀ : 𝒮 → sm16} {z₀ : 𝒮 → ℝ} {I₀ : Finset MAI}
    {s : MetDep A n 𝒮} (h : ∃ p, ElimInlInrCond K Z₀ z₀ I₀ s p) : ElimInlInrCond K Z₀ z₀ I₀ s (comapEqVal K Z₀ z₀ I₀ s) := by
  unfold comapEqVal
  split
  · next h' => exact h'.choose_spec
  · contradiction
/-- 证明 DifferentiableIcc I₀ 1。 -/ theorem baseAux_10 (I₀ : Finset MAI) : DifferentiableIcc I₀ 1 := by
  unfold DifferentiableIcc
  exact ResGeo.setoidIff2.mpr (one_mem _)
/-- 证明关于DifferentiableIcc的断言。 -/ theorem unfoldBase (K : RealDep A n) (Z₀ : 𝒮 → sm16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MAI)
    (s : MetDep A n 𝒮) : DifferentiableIcc I₀ (comapEqVal K Z₀ z₀ I₀ s).1 := by
  unfold comapEqVal
  split
  · next h => exact h.choose_spec.1
  · exact baseAux_10 I₀
/-- 用和定义 next。 -/ def next (K : RealDep A n) (Z₀ : 𝒮 → sm16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MAI) (s : MetDep A n 𝒮) :
    MetDep A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  gramA := inferInstance
  gram2 := inferInstance
  gram3 := inferInstance
  gramAux_5 := inferInstance
  Z := Sum.elim s.Z (comapEqVal K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := inlElim s.w
  a := inlInr_5 s.a s.a
  y := (APF.RMA.box s.y ((comapEqVal K Z₀ z₀ I₀ s).1 • s.y))
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (comapEqVal K Z₀ z₀ I₀ s).2.2
/-- 用ℕ定义 dAt。 -/ def dAt (K : RealDep A n) (Z₀ : 𝒮 → sm16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MAI) (s₀ : MetDep A n 𝒮) :
    ℕ → MetDep A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (dAt K Z₀ z₀ I₀ s₀ l)
/-- 将 hElimGt、size 等组织成一组数据。 -/ structure SizeCardRepGramData (K : RealDep A n) (Z₀ : 𝒮 → sm16) (z₀ : 𝒮 → ℝ) (I₀ : Finset MAI) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : MetDep A n 𝒮) : Prop where
  hElimGt : LocMes (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.realAux_2 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  disjointSpan : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set MAI)
  frame : ∀ P, MatrixCond_2 P fun α => s.w α ∘ Sum.inr
  rep : K.ssrMvP (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.erA 60 + 1)
  logLeRk : s.c + 1 = 2 ^ (l + 1)
  gram : valLtOne K.S s.a 0 = √2 ^ l * g
/-- 用线性估计证明 2 ^ (l + 1) ≤ 4 * K.Q ^ 42。 -/ theorem powLeExp {K : RealDep A n} (hK : K.LamLowDepData) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]
/-- 用线性估计证明关于和的断言。 -/ theorem powBoundPowSucc {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmodSubgroupEquivCond_2) {Z₀ : 𝒮 → sm16} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset MAI} (dependsOnAux_13 : ∀ s, DependsOn (Z₀ s) (I₀ : Set MAI)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MetDep A n 𝒮} (hl : l < K.j₀) (I : SizeCardRepGramData K Z₀ z₀ I₀ N g l s) : SizeCardRepGramData K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := powLeExp hK hl
    have h₂ := hK.powBoundAux_13 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.logLeRk]
  obtain ⟨g', Z', I', hk, hdisj, hDepPos_3, hframe, elimAux_171, hrep, transvectionAux_6⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.hElimGt I.disjointSpan dependsOnAux_13 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    unfoldAux_11 ⟨(g', Z', I'), hk, hdisj, hDepPos_3, hframe, elimAux_171, hrep, transvectionAux_6⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.erA 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.logLeRk]
  · change valLtOne K.S (inlInr_5 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [g₁, I.gram, pow_succ]
    ring
/-- 证明和的比较关系。 -/ theorem dataAt_3 {K : RealDep A n} (hK : K.LamLowDepData) (hD : SubmodSubgroupEquivCond_2) {Z₀ : 𝒮 → sm16} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset MAI} (dependsOnAux_13 : ∀ s, DependsOn (Z₀ s) (I₀ : Set MAI)) {N : ℕ} {g : ℝ}
    {s₀ : MetDep A n 𝒮} (h₀ : SizeCardRepGramData K Z₀ z₀ I₀ N g 0 s₀) : ∀ l ≤ K.j₀, SizeCardRepGramData K Z₀ z₀ I₀ N g l (dAt K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => powBoundPowSucc hK hD dependsOnAux_13 hl (dataAt_3 hK hD dependsOnAux_13 h₀ l (Nat.le_of_succ_le hl))
/-- 逐步推得 K.SubmodCond_8 (K.Q ^ 43) s.y 等条件。 -/
theorem submodCondLePow {K : RealDep A n} (hK : K.LamLowDepData) (hM : ArithCond_8) (hB : SubmodCardCond_5) (hR : FamDistCond)
    {Z₀ : 𝒮 → sm16} {z₀ : 𝒮 → ℝ} {I₀ : Finset MAI} (hz₀ : ∀ s, K.realAux_2 ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : MetDep A n 𝒮} (hl : l ≤ K.j₀) (I : SizeCardRepGramData K Z₀ z₀ I₀ N g l s) :
    K.SubmodCond_8 (K.Q ^ 43) s.y ∧ radius s.y.negShift ≤ √2 ^ l * g + 2 ^ l * (2 * K.erA 60) := by
  have h₄ := powLeExp hK hl
  have indepAux_50 := hK.powBoundAux_13 (i := 42) (j := 43) (by norm_num)
  have hPowBoundEq_6 := hK.powBoundAux_13 (i := 42) (j := 59) (by norm_num)
  have hPowBoundEq_4 := hK.powBoundAux_13 (i := 57) (j := 60) (by norm_num)
  have hcnt := I.logLeRk
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have hValEqOne_4 : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) := I.card.trans (Nat.mul_le_mul_left _ hN)
    have honeA : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) := Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.realAux_2 ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have hfam := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.hElimGt hsize hcard
    (by norm_num)).1
  have sqrtLog_7 := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hfam I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have torsionPoints_2 := hK.oneBound_7 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left torsionPoints_2 h2
  have hErrBd := I.err
  rw [I.gram] at sqrtLog_7
  linarith [(abs_sub_le_iff.1 sqrtLog_7).1]
section Split
variable {K : RealDep A n} {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
/-- 给出 split 的逐点定义。 -/ def split (K : RealDep A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C := Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅
/-- 给出 Fintype.card {l // p l} 的上界。 -/ theorem cardBound_284 (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]
/-- 分情况证明矩阵的不等关系。 -/ theorem matrixCondGt_7 (P : A.PrA) :
    MatrixCond_2 P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.mvPIffEval σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.mvPIffEval σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [RealDep.mvPIffEval, RealDep.row]
    split_ifs <;> simp_all [K.hMonEqOne]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h
/-- 化简后得到积的等式。 -/ theorem submodGtMul_3 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → sm16) :
    saMvP (submodAux_21 1 Z) (eNNRealId (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, submodAux_21 1 Z x ω ≠ eNNRealId (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submodAux_21, eNNRealId, ResGeo.setoidIff2.mpr (one_mem _), Function.comp_apply, Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [saMvP, Nat.cast_zero, zero_mul]
  exact (ResGeo.ExpDep.valEqZero26 h).le
/-- 逐点验证TopBotCond的等式。 -/ theorem equivSumCompGt {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    TopBotCond (fun v => v ∘ e.symm) (K.mvPIffEval σ) (fun α => K.mvPIffEval σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [natDeg]
  rw [← Equiv.sum_comp e]
  simp
end Split
end BlockCopies
open BlockCopies in
/-- 逐点验证条件 DepH。 -/ theorem hsizeHcard : DepH := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y elimAux_171 hcard hdisj hcardHdisj_2 hDepPos_3 hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → sm16 := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.filterAux_4 z s.1
  let s₀ : MetDep A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.filterAux_4 z x.1, fun α => K.mvPIffEval σ α ∘ e, a, y, K.erA 60, 1, I⟩
  have hZe : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have hSubringMemDep : Sum.elim z₀ s₀.z = K.filterAux_4 z ∘ e := by
    funext x
    cases x <;> rfl
  have hOneBound_23 : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have dependsOnAux_13 : ∀ s, DependsOn (Z₀ s) (I₀ : Set MAI) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact hcardHdisj_2 α c hc
  have hDepEq_8 : LocMes (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [hZe, hSubringMemDep]
    exact Arithmetic.E.inrE.unfoldMeasure Z (K.filterAux_4 z) 0 elimAux_171 e.toEmbedding
  have hCastZeroEq : K.ssrMvP (Sum.elim Z₀ s₀.Z) s₀.w a y (K.erA 60) 100 1 := by
    rw [hZe]
    have h := (hRK K hK Z (K.mvPIffEval σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.mvPIffEval σ α ∘ e) 1 a y (K.erA 60) 100 0 1 elimAux_171.1 (submodGtMul_3 e Z) (equivSumCompGt e)
      (by simpa using hrep)
    simpa using h
  have h₀ : SizeCardRepGramData K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (valLtOne K.S a 0) 0 s₀ :=
    { hElimGt := hDepEq_8
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [pow_zero, one_mul]
        exact (cardBound_284 (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans hOneBound_23
      disjointSpan := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact hDepPos_3 α
      frame := matrixCondGt_7
      rep := hCastZeroEq
      err := by simp [s₀]
      logLeRk := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (dAt K Z₀ z₀ I₀ s₀ l).y, fun l => (comapEqVal K Z₀ z₀ I₀ (dAt K Z₀ z₀ I₀ s₀ l)).1, fun l => unfoldBase K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact submodCondLePow hK hM hB hR (fun _ => le_max_left _ _)
    ((cardBound_284 (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans hOneBound_23) le_rfl hl
    (dataAt_3 hK hD dependsOnAux_13 h₀ l hl)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M48877
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open Function
namespace MapFstMapSndTheory
section Extend
variable {A : SmMask} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
/-- 改写后证明左端表达式等于 ∑ p, (g p : ℝ) * F (f p)。 -/ theorem extendEqSum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]
/-- 化简后得到左端表达式等于 cardEqT σ n κ p q。 -/ theorem mapFstMapSndEq {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    cardEqT σ' n κ (Prod.map f id p) (Prod.map f id q) = cardEqT σ n κ p q := by
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
/-- 改写后证明和式的比较关系。 -/ theorem extendEqSum_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    singleLe S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b = ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold singleLe
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact extendEqSum hF w _
/-- 改写后证明左端表达式等于 valLtOne S w 0。 -/ theorem extendEq_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    valLtOne S (Function.extend (Prod.map f id) w 0) 0 = valLtOne S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extendEqSum_2 S hf]
  unfold singleLe
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := extendEqSum hF w fun y => cardEqT σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (cardEqT σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mapFstMapSndEq hf]
  ring
end Extend
section ComputableFactorialCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 求出 K.affHt z a 的等价表达式。 -/ theorem affineHeightEqSum (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold RealDep.affHt Ultralimits.eNNRealLeMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring
/-- 给出 m * K.S.κ * z 的上界。 -/ theorem mulLeLam_5 {K : RealDep A n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (hz0Aux : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) : m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberHeights.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Aux (mul_nonneg hK.starPos.le (by positivity))
set_option maxRecDepth 8192 in
/-- 用反证法证明和式的比较关系。 -/ theorem depBd2 {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData) (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : InrD dep → ℝ≥0) (p : mat2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep τ (algMap K dep τ p.1)) ≤ ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.hValueNonneg_3
  have hJA := hK.valuePos_3.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA (hK.powBd2 12).le
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left hJA (hK.powBd2 12) (hK.relLe (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L := div_le_div_of_nonneg_left hJA (hK.powBd2 13) (hK.relLe (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
    unfold cardEqT
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  -- 按条件 hW 是否成立分支。
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.InrD.matDep β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hPolyGtMap : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.addBoundPowPosLe
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep τ (algMap K dep τ (β, b)) ≤
      ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ
            (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc hPolyGtMap
      _ = _ := by ring
  cases b with
  | true =>
    have maxNonneg_9 : logLeRk2 K dep τ (algMap K dep τ (β, true)) = K.realAux_2 := rfl
    rw [maxNonneg_9]
    have hz : K.realAux_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.logDetEqMax.2.2.1
      have := hK.logDetEqMax.2.1
      linarith
    have := mulLeLam_5 hK hm0 hm (zero_le_one.trans hK.logDetEqMax.1) hz
    have := mul_nonneg hValueNonneg_25 hDepEqBy
    linarith
  | false =>
    have hrrAux := (R.top_mem (G.InrD.submatId β)).2
    have htLeRk : logLeRk2 K dep τ (algMap K dep τ (β, false)) = K.realAux_5 + (top K τ (G.InrD.submatId β) : ℝ) * K.L := R.hDepEqAdd β _ le_rfl
    rw [htLeRk]
    set r : ℝ := (top K τ (G.InrD.submatId β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermA : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => cardEqT (toLexA K dep) n K.S.κ
        (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
          unfold cardEqT
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (algMap K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hDepEqTop, cardEqT, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, dep3, hj, hr]
      push_cast
      ring
    have hMulEqMulLeMulOfNonnegLeft_2 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermA (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Aux : 0 ≤ K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.logDetEqMax.1
      have := mul_nonneg hr0 (div_nonneg hJA (hK.powBd2 60).le)
      linarith
    have hz : K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.logDetEqMax.2.2.2.2.1
      have hr2Aux : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (top K τ (G.InrD.submatId β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrrAux.2.1
        have := hK.oneLeLam 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_right hr2Aux (div_nonneg hJA (hK.powBd2 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.powEq_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.powBoundAux_20 hJA (by norm_num)
      linarith
    have hc := mulLeLam_5 hK hm0 hm hz0Aux hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * K.L) = (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith
end ComputableFactorialCond
end MapFstMapSndTheory
open MapFstMapSndTheory in
/-- 逐步推得条件 DepCondHeightTransferCond_4。 -/ theorem depInjective : DepCondHeightTransferCond_4 := by
  intro _ injectiveAlgebraMap_26 err15 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := injectiveAlgebraMap_26 K dep τ hK hS
  have hG := (err15 K dep τ hK hS).depAux_13 N s t hst
  have hF : Injective (Prod.map (algMap K dep τ) (id : Fin n → Fin n)) := R.injectiveAux_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algMap K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extendEq_2 K.S R.injectiveAux_2]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.starPos hK.lamStrictBd
    nlinarith
  · rw [extendEqSum_2 K.S R.injectiveAux_2]
    have hκ := K.S.hValueNonneg_3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.starPos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.valuePos_3.le (hK.powBd2 12).le))
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affHt (logLeRk2 K dep τ ∘ algMap K dep τ) (G.wt dep s t) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep τ (algMap K dep τ p.1))) := by
      rw [affineHeightEqSum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : mat2 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (depBd2 hK R hℓ s t p) inlInr
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.erA 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * ∑ p : mat2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) := mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.erA 10 * K.lam * K.J) := by
            rw [hK.powEq_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDep.LamLowDepData.lamEq_4]
            ring
    rw [mul_sub, h1, h2]
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M57804
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)
/-- 改写后证明 S ≤ (c • x).step 0。 -/ private theorem sLeStep_4 {L : Type*} [CRL L] (c : ℝ≥0) (x : L2F L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RMA.valEqZero3, L2F.stepEqBot]
    simp
  · rw [L2F.stepBd hc, zero_div]
    exact h
/-- 逐步推得 S ≤ (APF.RMA.box x y).step 0。 -/ private theorem sLeStep_3 {L : Type*} [CRL L] (x y : L2F L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (APF.RMA.box x y).step 0 := by
  have h := L2F.stepBd6 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h
/-- 以 1 为上界。 -/ private theorem sumLeOne_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h
/-- 分情况证明和的归属条件。 -/ private theorem depInsert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : InrD dep → ℝ≥0) (c : InrD dep) (s : Finset (InrD dep)) (hc : c ∉ s) : G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) + G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, optionLeft2⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp
/-- 构造满足基数条件的 y。 -/ private theorem sLeStep_5 {A : SmMask} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → sm16}
    {w : mat2 dep → 𝒜 → A.psIdl} (hR : MonoSubgroupEquivLocBotData K F w) (hfr : ∀ P, MatrixCond_2 P w) (x : InrD dep → A.M.F)
    (r : InrD dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.ssrMvP F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (InrD dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) : ∃ y : A.M.F, K.ssrMvP F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧ ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  -- 对 s 作归纳，分别处理初始情形与归纳步骤。
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (InrD dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [L2F.stepEqBot]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.ssrMvP F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) := hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(APF.RMA.box ((r c : ℝ≥0) • x c) y), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))
/-- 以 1 为上界。 -/ private theorem depLeOne {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : InrD dep → ℝ≥0) (α : mat2 dep) : ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sumLeOne_2 n (G.InrD.matDep α.1))
  obtain ⟨β, optionLeft2⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp
set_option maxRecDepth 8192 in
/-- 分情况证明条件 DepCondCond_16。 -/ theorem depMatrix_2 : DepCondCond_16 := by
  intro finishAux_9 liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ a hN hS V t ht
  have injectiveAlgebraMap_25 := liouvilleAux K dep τ hN hS
  have hR : MonoSubgroupEquivLocBotData K a.F (K.mvPIffEval (mat2 dep)) := liouvilleAux_2 K hN a.F (K.mvPIffEval (mat2 dep))
  have hw : ∀ P, MatrixCond_2 P (K.mvPIffEval (mat2 dep)) := ((liouvilleAux_6 K).1 (mat2 dep)).frame
  have hMatrixBound_9 : Fintype.card (mat2 dep) ≤ K.Q ^ 15 := injectiveAlgebraMap_25.card.2.2
  have hCardEqBy_41 : Fintype.card (InrD dep) ≤ K.Q ^ 15 := by
    have h := hMatrixBound_9
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hXEq_2
  have hN1 : 1 ≤ N := hN.oneLePow 20
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hPowEqBy_81 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.powBoundAux_13 (i := 20) (j := 21) (by norm_num)
    omega
  have hCardEqBy_60 : (Fintype.card (InrD dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (InrD dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.powBoundAux_13 (i := 15) (j := 16) (by norm_num)
      have := hN.oneLePow 15
      omega
    calc (Fintype.card (InrD dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hPowEqBy_81
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)
  have hPowEqLeTrans_18 : Fintype.card (InrD dep) * (N + 2) ≤ K.Q ^ 60 := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardEqBy_60.trans (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)))
  let r : InrD dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N := (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.erA 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep_5 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.erA 60) (hN.valPos4 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hPowEqLeTrans_18)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 t) (V.x 0 t) (K.erA 60) 100 1 := (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have isInt183 := hR.smul _ _ _ _ _ N hxt
    have evalEqZero_3 : K.S.FamA a.F ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hN).2 a.F a.wittVec4 a.hElimGt hMatrixBound_9).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (liouvilleAux_3 K hN a.F _ _ _ _ _ _ _ _ _ _ _ evalEqZero_3 isInt183 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (finishAux_9 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : mat2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (depLeOne N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hMatrixBound_9
    set u := K.erA 10 with hu
    have hu1 : 1 ≤ u := hN.oneBound_7 (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.powEq_4 (a := 10) (i := 0) (j := 10) rfl, RealDep.LamLowDepData.lamEq_3]
    have hDepBound : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤ (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤ ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mulLeLam
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : mat2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ 2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.starPos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 = 2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hMulEq_110 : (N : ℝ) * K.erA 60 = K.erA 40 := by
      rw [hXEq_2, Nat.cast_pow]
      exact hN.powEq_4 (a := 20) rfl
    have hPowEqPowEq_5 : (K.Q : ℝ) ^ 15 * K.erA 40 = K.erA 25 := hN.powEq_4 (a := 15) rfl
    have hUnivEqHcard : (Fintype.card (InrD dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardEqBy_41
    have hE : ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.erA 60 + 1) ≤ K.erA 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hMulEq_110, ← hPowEqPowEq_5]
      have := mul_le_mul_of_nonneg_right hUnivEqHcard (by linarith [hN.valPos4 40] : (0 : ℝ) ≤ K.erA 40 + 1)
      linarith
    have hOrderBd : K.erA 40 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have memComplSingletonIff_5 : K.erA 25 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have hPowEq_179 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.oneLeLam 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.powLeF (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDle : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hPowEq_179
      have hLogEqHdist : dist ((N : ℝ≥0) • V.x 0 t) y ≤ valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.erA 60 + ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.erA 60 + 1) + 1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hMulEq_110] at hLogEqHdist
      rw [hMulEq_110] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNpos]
    have real33 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hXEq_2, Nat.cast_pow]
    rw [real33]
    exact hDle
  ·
    refine sLeStep_4 _ _ (hstepA S fun b _ => ?_)
    have h := hS' b
    have hvalAux : V.val ⟨0, 0, Pi.single b 1, 0⟩ = (V.x 0 (Pi.single b 1)).step (V.subMemL 0 (Pi.single b 1) 0) := by
      change A.cardPos2 (a.mv 0) _ = _
      rw [a.exFilter]
      exact A.arActA.one Unit _
    rw [hvalAux] at h
    have hl : (0 : ℝ) ≤ (V.subMemL 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.subA 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M52347
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace StdLogCond
/-- 以 m * dist x y 为上界。 -/ theorem distBound_98 {A : SmMask} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one x y) (Nat.cast_nonneg m)
/-- 求出 dist x ((k : ℝ≥0)⁻¹ • z) 的等价表达式。 -/ theorem distEq_82 {A : SmMask} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast]
/-- 用多项式估计证明 dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e。 -/ theorem distLeMul_26 {A : SmMask} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distEq_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Aux he zero_le_one (by linarith : (0 : ℝ) ≤ k)]
/-- 以 m * K.erA 60 为上界。 -/ theorem coeffLeCard {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) : 2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.erA 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ := le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have h6Aux := hK.cardGt2.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith
end StdLogCond
set_option maxRecDepth 8192 in
open StdLogCond in
/-- 逐点验证条件 HeightTransferDepCondCond_2。 -/ theorem varArithVar : HeightTransferDepCondCond_2 := by
  intro finishAux arithmeticAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29 A n K hK σ _ _ _ Z z α γ a y hc
    maxNonneg_9 hcard hNeA hSubalgebraMemArith hMatBd hFilterGt hrp hilAux
  have hM := finishAux K.S
  have mulLeAdd := (liouvilleAux_6 K).1 σ
  have prodMulDistribHprod := (liouvilleAux_5 K hK).2 Z z hc hcard
  have hL := liouvilleAux_2 K hK Z (K.mvPIffEval σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hNodes_4, -, -⟩ := arithmeticAllDegreesForm_7 (F := A.F) 0 0
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
  have hk2Aux : 2 ≤ K.k := by
    have := hK.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hk1Aux
  have he1 : 1 ≤ K.erA 60 := hK.oneBound_7 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.arithmeticOrder.1.le (hK.oneLeLam 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have finInfLe : K.S.FamA Z ((10 : ℕ) * K.π) := prodMulDistribHprod.1 maxNonneg_9 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hCasesm : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hInjectiveEq_13 : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hExpEq_41 : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.realAux_2 := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNle v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp K.realAux_2 * Real.exp (z γ + K.realAux_2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.realAux_2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hMatBd
  choose g hg using fun v => prodMulDistribHprod.2.1 α γ (N v) hNeA (maxNonneg_9 γ) (hExpEq_41 v)
  obtain ⟨C, hDEqRange, hSLeUniv⟩ := liouvilleAux_29 K hK Z (K.mvPIffEval σ) (K.mvPIffEval σ) α γ a y N g
    (fun v => updateTopUpdate (updateTop α γ (N v))) hloc hNeA hilAux hInjectiveEq_13 hNle hFilterGt hrp mulLeAdd.frame
    fun v => ⟨le_trans (hg v) hπ, mulLeAdd.add α γ (N v) hNeA hSubalgebraMemArith⟩
  obtain ⟨G, hRangeEqBy_4, hBGtStep⟩ := K.S.bGt.evalEqMap.step C hk2Aux hCasesm
  rw [hDEqRange] at hRangeEqBy_4
  have hOneBound_25 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ := le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hDivPosEq_2 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hDepGtE := hM.of_prime hRangeEqBy_4 hDivPosEq_2
  have hX : 2 * (K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hFacE := hK.valuePos_12
    have h1 : K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hFilterGt.2.2 hValueEqZero_15.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have sqrt22 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have memComplSingletonIff : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.powLeF (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lamBinEntropy_2.2.2
      have hη := hK.levelLeOne
      have hμ := hK.valueNonneg_10
      have hPowEqPowPos_7 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at memComplSingletonIff
      nlinarith [mul_le_mul_of_nonneg_right sqrt22 hFacE.le]
    rw [div_le_iff₀ hDivPosEq_2, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1Aux
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.valueNonneg_10 hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hDepGtE hX fun P _ hP m hm hIsEqIdeal => ?_
  have hq1Aux : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have diffExp : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Aux.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hExpEqBy_35 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prodMulDistribHprod.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNeA (maxNonneg_9 γ) hExpEqBy_35
  refine ⟨g', hg', ?_⟩
  have hy : K.ssrMvP Z (K.mvPIffEval σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.erA 60) 100 1 := hL.cardGt2 a y (K.erA 60) 100 hFilterGt hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.psIdl) ≠ (N v : A.psIdl) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hCasesm v]
  have hUnfoldEq_3 : varLocalHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.valuePos_3]
  have h0 := hSLeUniv 0 hUnfoldEq_3 (by simpa using hsN 0 le_rfl)
  have hAddNonneg : matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.psIdl)) (K.mvPIffEval σ) = K.mvPIffEval σ := by
    funext β l
    simp [matrixAux_31]
  rw [hAddNonneg] at h0
  have d0 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 100 99 1 2 finInfLe hy h0 (by norm_num) (by norm_num) hcc
  have A0A : dist y ((K.k : ℝ≥0)⁻¹ • C.rHBd 0) ≤ 4 * K.erA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hLogEqBy_29 : varLocalHeight (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 _ _ diffExp hu.le
    linarith [hK.valuePos_3]
  have hU := hSLeUniv _ hLogEqBy_29 (hsN _ (by positivity))
  have hgy := hL.carry Z (updateTopUpdate (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (mulLeAdd.add α γ _ hNeA hSubalgebraMemArith) hy
  have d1 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 99 99 1 2 finInfLe hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toGsGeo.sgAbsEq g' _ y
  have A1 : dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.rHBd (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl)) ≤ 4 * K.erA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuImpl : g' • (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeEq P.1 g' ((m : ℝ≥0) • y) 0 L2Pt.o).1]
    exact congrArg _ (A.toGsGeo.sgAbsEq g' _ y)
  have hstepA := (hBGtStep P.1 m).trans (coeffLeCard hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) = ((P.1 : ℕ) : A.psIdl) ^ m := by push_cast; rfl
  have e1 := (distBound_98 P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3A := (distBound_98 P.1 m y _).trans (mul_le_mul_of_nonneg_left A0A (Nat.cast_nonneg m))
  rw [dist_comm] at e3A hstepA
  rw [hcast] at e1
  have hMulLeMulOfNonnegLeftEq_5 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.erA 60 := mul_nonneg (Nat.cast_nonneg m) (hK.valPos4 60).le
  rw [hnuImpl]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ ≤ _ := dist_triangle4 _
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.rHBd (((P.1 : ℕ) : A.psIdl) ^ m)))
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.rHBd 0)) _
    _ ≤ m * (4 * K.erA 60) + m * K.erA 60 + m * (4 * K.erA 60) := add_le_add (add_le_add e1 hstepA) e3A
    _ ≤ m * K.erA 59 := by linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M87154
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)
namespace DepMatrixDepCond
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
/-- 化简后得到 K.row b ∅ = 1。 -/ theorem rowEqOne (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [RealDep.row, K.hMonEqOne]
/-- 分情况证明K.mvPIffEval的等式。 -/ theorem emptyEq_6 {σ : Type} [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α γ : σ) :
    K.mvPIffEval σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [RealDep.mvPIffEval]
  split_ifs <;> simp [rowEqOne]
/-- 求出 natDeg (K.mvPIffEval σ) α v 的等价表达式。 -/
theorem rowEq_9 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (v : σ × K.C → ℤ) :
    natDeg (K.mvPIffEval σ) α v = ∑ I, K.row (IntMetricSpaceMulActionDepClass.int α) I * (v (α, I) : A.psIdl) := by
  simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp
/-- 化简后得到 natDeg (K.mvPIffEval σ) α v = v (α, ∅)。 -/ theorem emptyEq_5 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {α : σ}
    (h : IntMetricSpaceMulActionDepClass.int α = true) (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α v = v (α, ∅) := by
  simp [rowEq_9, RealDep.row, h]
/-- 改写后证明和式的等式。 -/ theorem matrixEqTop_4 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    natDeg (matrixAux_31 top bot e w) α v = natDeg w α v + ∑ β with top β = α, e β * natDeg w (bot β) v := by
  simp only [natDeg, matrixAux_31, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
/-- 化简后得到 topBot_2 top bot c v l = v l。 -/ theorem topBotEq_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : topBot_2 top bot c v l = v l := by
  simp [topBot_2, h]
/-- 求出 topBot_2 top bot c' (topBot_2 top bot c v) 的等价表达式。 -/ theorem topBotEq {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    topBot_2 top bot c' (topBot_2 top bot c v) = topBot_2 top bot (c + c') v := by
  funext l
  simp only [topBot_2, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring
/-- 逐点验证 topBot_2 top bot 0 v = v。 -/ theorem topBotEqV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : topBot_2 top bot 0 v = v := by
  funext l
  simp [topBot_2]
/-- 逐点验证 ValFinty (topBot_2 top bot c)。 -/ theorem topBotTop {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : ValFinty (topBot_2 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨topBot_2 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [topBot_2, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [topBotEq h, neg_add_cancel, topBotEqV]
/-- 改写后证明 top β ≠ bot β'。 -/ theorem topNeBot {σ B : Type} [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h
variable {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {B : Type} [Fintype B]
/-- 改写后证明和式的等式。 -/ theorem topBotEqTop {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α (topBot_2 top bot c v) =
      natDeg (K.mvPIffEval σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.psIdl) := by
  rw [rowEq_9, rowEq_9]
  simp only [topBot_2, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [RealDep.val, Finset.sum_mul, RealDep.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring
/-- 改写后证明和的等式。 -/ theorem topBotGtAdd {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.psIdl) : TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ))
      (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)) := by
  refine ⟨topBotTop (topNeBot hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), natDeg (K.mvPIffEval σ) (bot β) u = u (bot β, ∅) := fun β u => emptyEq_5 K (hk β).2 u
  have hs : ∀ β, topBot_2 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    topBotEq_2 top bot c v fun β' => topNeBot hk β' β
  rw [matrixEqTop_4, matrixEqTop_4, topBotEqTop K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring
omit [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] in
/-- 化简后得到 MatrixCond_2 P w。 -/ theorem matrixCond_37 {𝒜 : Type} (P : A.PrA) (w : σ → 𝒜 → A.psIdl)
    (h : ∀ g : σ → APF.ResGeo.PFC P.1, (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) : MatrixCond_2 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l
/-- 改写后证明关于矩阵的断言。 -/ theorem topBot_4 {σ : Type} [Finite σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (e : B → A.psIdl) (P : A.PrA) :
    MatrixCond_2 P (matrixAux_31 top bot e (K.mvPIffEval σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine matrixCond_37 P _ fun g hg => ?_
  have h1 : ∀ γ, IntMetricSpaceMulActionDepClass.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [matrixAux_31, emptyEq_6, fun β => (hbot β γ hγ).symm, ite_false, mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IntMetricSpaceMulActionDepClass.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [matrixAux_31, emptyEq_6, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IntMetricSpaceMulActionDepClass.int α
    · simp [h1 α hα']
    · simp [matrixAux_31, emptyEq_6, Ne.symm hα, htop _ α hα']
  · simp
/-- 分情况证明 FrameInjectiveIntBotData K σ。 -/ theorem frameMatrixCond : FrameInjectiveIntBotData K σ where
  frame P := by
    refine matrixCond_37 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [emptyEq_6, Ne.symm hα]) (by simp)] at this
    simpa [emptyEq_6] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0, Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change natDeg (K.mvPIffEval σ) (f β) v = _
    rw [rowEq_9, rowEq_9, hk]
    rfl
  add α γ u hNeA hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨updateTopUpdate (updateTop α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [updateTopUpdate, updateTop, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases hI : I = ∅ <;> by_cases h1 : a = α <;> simp [updateTopUpdate, updateTop, Function.update_apply, hNeA.symm, hI, h1]
    · have exMatFull : ∀ I, updateTopUpdate (updateTop α γ u) v (β, I) = v (β, I) + if I = ∅ ∧ α = β then u * v (γ, ∅) else 0 := fun I => by
        by_cases hI : I = ∅ <;> by_cases h1 : β = α <;> simp [updateTopUpdate, updateTop, hI, h1, eq_comm (a := α)]
      rw [matrixEqTop_4, emptyEq_5 K hk, rowEq_9, rowEq_9]
      simp only [exMatFull]
      by_cases hβ : α = β <;> simp [hβ, mul_add, Finset.sum_add_distrib, rowEqOne]
  mvPDvdEval top bot c hsep := by
    refine ⟨fun v => ?_, topBotTop (fun β β' => hsep.2 β β') c, fun hk e => topBotGtAdd K hk c e⟩
    rw [topBotEq (fun β β' => hsep.2 β β'), add_neg_cancel, topBotEqV]
variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 求出 matrixDep_4 K dep z 的等价表达式。 -/
theorem matrixDepEqMatrix (z : ι → K.C → ℤ) : matrixDep_4 K dep z = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic.G.InrD.submatId β))) (K.mvPIffEval (mat2 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, matrixAux_31]
/-- 化简后得到 K.val (c + c') = K.val c + K.val c'。 -/ theorem addNeRat (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]
end DepMatrixDepCond
open DepMatrixDepCond in
/-- 逐点验证条件 DepCondCond_25。 -/ theorem depInt : DepCondCond_25 := by
  intro A n K
  refine ⟨fun σ _ _ _ => frameMatrixCond K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : InrD dep, IntMetricSpaceMulActionDepClass.int (((β, false) : mat2 dep)) = false ∧
      IntMetricSpaceMulActionDepClass.int (((β, true) : mat2 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := topNeBot hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, matrixDepEqMatrix K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, RealDep.val]
  · funext v l
    simp [matrixDep_3, topBot_2]
  · simp only [matrixDep_3]
    rw [topBotEq hsep]
    have h0 : ((fun β : InrD dep => z (Arithmetic.G.InrD.submatId β)) + fun β => (-z) (Arithmetic.G.InrD.submatId β)) = 0 := by
      funext β I
      simp
    rw [h0, topBotEqV]
  · have he : (fun β : InrD dep => K.val ((z' + z) (Arithmetic.G.InrD.submatId β))) =
        fun β => K.val (z' (Arithmetic.G.InrD.submatId β)) + K.val (z (Arithmetic.G.InrD.submatId β)) := by
      funext β
      rw [Pi.add_apply, addNeRat]
    rw [matrixDepEqMatrix, matrixDepEqMatrix, he]
    exact topBotGtAdd K hk _ _
  · rw [matrixDepEqMatrix]
    exact topBot_4 K hk _ P
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M64770
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 证明 Loc fun ω => f fun α => Z α ω。 -/ private theorem locGt_3 {σ : Type} [Finite σ] (Z : σ → sm16) (hZImpl : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω := (ResGeo.Loc.prodSubms hZImpl).comp f
/-- 求出 submodAux_21 g (eNNRealId φ Z) 的等价表达式。 -/ private theorem submodEq_100 {σ τ : Type} (g : sgEquiv) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) :
    submodAux_21 g (eNNRealId φ Z) = eNNRealId φ (submodAux_21 g Z) := rfl
set_option maxRecDepth 8192 in
/-- 分情况证明条件 DepCondCond_2。 -/ theorem depHComp : DepCondCond_2 := by
  intro hDepEq_6 coeUnitOfCoprime shift6 arithmeticCond_170 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216,
    dvdTrans_2, -, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨continuousLinearMapProj_3, hDep_6, hDifferentiableOnStrictBound⟩, spanCond_9, -⟩ := arithmeticCond_170 K dep τ hN hS R q m hG
  have injectiveAlgebraMap_25 := hDepEq_6 K dep τ hN hS
  have hSLImpl := coeUnitOfCoprime K dep τ hN hS
  have hZImpl : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hπ := hN.arithmeticOrder.1
  have iSupConstZero : SmLiftH (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have modelCond_11 : ∀ (β : InrD dep) (I : K.C), |((y (G.InrD.submatId β) I : ℤ) : ℝ)| *
      Real.exp (logLeRk2 K dep τ (.inr (β, true)) + K.realAux_2) ≤ Real.exp (logLeRk2 K dep τ (.inr (β, false)) - K.exMvPEval I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.logBoundLePow _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [logLeRk2]; linarith [hN.logDetEqMax.1, hN.logDetEqMax.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have hTopEqRangeInclusion : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l) := by
    funext l I
    by_cases h : top K τ l = rangeInc K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.zEqZero_2 (c := 1) (I := ∅) (rangeInclusionLtMul hN injectiveAlgebraMap_25 hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨subalgebraEqTop, hIntegralLtIndicator⟩ := ((shift6 K hN).2 R.Z (logLeRk2 K dep τ) R.hElimGt injectiveAlgebraMap_25.card.1).2.2
    (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true))
    (fun β => y (G.InrD.submatId β)) iSupConstZero (fun _ => le_rfl) modelCond_11
  have hW : saMvP (submodAux_21 subalgebraEqTop R.Z) (eNNRealId (depAux_21 K dep y) R.Z) (K.π / 4) := hIntegralLtIndicator
  have hSubmodGtDep : saMvP (submodAux_21 subalgebraEqTop (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    hzAux_2 _ _ _ hW fun (x : DepMatrixCarrier K dep × K.C) v => v (.inl x.1, x.2)
  have hDepEqInl_4 : (fun (x : DepMatrixCarrier K dep × K.C) (ω : MSS) => eNNRealId (depAux_21 K dep y) R.Z (.inl x.1, x.2) ω) = R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact hSLImpl.hDepEqInl_2 y _ x.1 x.2
  rw [hDepEqInl_4] at hSubmodGtDep
  have hWEqPoly : dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.erA 60) :=
    spanCond_9 subalgebraEqTop (le_trans hSubmodGtDep (by linarith))
  refine ⟨continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3, ?_, ?_⟩
  ·
    have hdist : dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m) ≤
        2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
      calc dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
          = dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := by
            rw [mul_smul, mul_smul, ← dist_smul continuousLinearMapProj_3, smul_inv_smul]
        _ ≤ dist (subalgebraEqTop • continuousLinearMapProj_3 • R.mvPEqEval q m) (subalgebraEqTop • R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) +
            dist (R.mvPEqEval q m) (continuousLinearMapProj_3 • R.mvPEqEval q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (continuousLinearMapProj_3 • R.mvPEqEval q m) (R.mvPEqEval q m) + dist (subalgebraEqTop • R.mvPEqEval q m) (R.mvPEqEval q m) := by
            rw [dist_smul, dist_comm (R.mvPEqEval q m)]; ring
    have diffExp : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hLogBound_54 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.logDetEqMax.1])
    have hJA := hN.valuePos_3
    have e11 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erA 11 * K.J := by
      have h1 : K.L * K.erA 0 = K.erA 13 * K.J := RealDep.LamLowDepData.mulEqAdd_2 0
      have h2 : (K.Q : ℝ) ^ 2 * K.erA 13 = K.erA 11 := hN.powEq_4 rfl
      rw [RealDep.LamLowDepData.lamEq_3] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.erA 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have hPowEqPowEq : K.L * K.erA 60 = K.erA 73 * K.J := RealDep.LamLowDepData.mulEqAdd_2 60
    have hLamEq_6 : K.erA 73 ≤ K.erA 11 := hN.powLeLeOneInvPosLe (by norm_num)
    have h11Aux : 100 * K.erA 11 ≤ K.erA 10 := hN.mulBoundAux_6 (by norm_num)
    have hValuePosEq_4 := hN.valPos4 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60 :=
      (add_nonneg) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.starPos.le 2) hN.lamStrictBd.le))
        (mul_nonneg (by norm_num) (hN.valPos4 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) • R.mvPEqEval q m) (R.mvPEqEval q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.erA 60)) := mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) diffExp
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.erA 60) := mul_le_mul_of_nonneg_right hLogBound_54 hB
      _ = (4 * K.erA 11 + 3 * K.erA 73) * K.J := by
          linear_combination 4 * e11 + 3 * hPowEqPowEq
      _ ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) hJA.le
  ·
    have E1Impl : saMvP (submodAux_21 continuousLinearMapProj_3 R.F) (fun (x : mat2 dep × K.C) (ω : MSS) =>
        updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2))
        (K.π / 4) := hzAux_2 _ _ _ hDep_6 fun (x : mat2 dep × K.C) v => v (algMap K dep τ x.1, x.2)
    have hLocEq_4 : ∀ x, Loc (submodAux_21 continuousLinearMapProj_3 R.F x) := fun x => (hZImpl _).locA continuousLinearMapProj_3
    have hLocGt_3 : ∀ x : mat2 dep × K.C, Loc (fun ω : MSS =>
        updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) := fun x => locGt_3 R.Z hZImpl fun v =>
        updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have E2 := hHComp_2 _ _ _ subalgebraEqTop hLocEq_4 hLocGt_3 E1Impl
    have AdicIndexBounds : saMvP (submodAux_21 subalgebraEqTop (fun (x : mat2 dep × K.C) (ω : MSS) =>
          updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)))
        (fun (x : mat2 dep × K.C) (ω : MSS) =>
          updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) (K.π / 4) := hzAux_2 _ _ _ hW fun (x : mat2 dep × K.C) v =>
        updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) v (algMap K dep τ x.1, x.2)
    have GaloisRepresentations : (fun (x : mat2 dep × K.C) (ω : MSS) =>
          updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (depAux_21 K dep y fun α => R.Z α ω)
            (algMap K dep τ x.1, x.2)) = eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
          (fun (x : mat2 dep × K.C) (ω : MSS) =>
            updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (algMap K dep τ x.1, x.2)) := by
      funext x ω
      exact hTopEqRangeInclusion ▸ congrFun (hSLImpl.hDepEq_4 (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [GaloisRepresentations] at AdicIndexBounds
    have E6 := hzAux_2 _ _ _ (liftCond_216 _ _ _ E1Impl) fun (x : mat2 dep × K.C) v =>
      matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have T : saMvP (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F))
        (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) (submodAux_21 continuousLinearMapProj_3 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) := dvdTrans_2 _ _ _ _ _ (dvdTrans_2 _ _ _ _ _ E2 AdicIndexBounds) E6
    have hLocEqBy : ∀ x, Loc (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F) x) := fun x => ((hZImpl _).locA continuousLinearMapProj_3).locA subalgebraEqTop
    have hLocGtRangeInclusion : ∀ x, Loc (eNNRealId (matrixDep_3 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l))
        (submodAux_21 continuousLinearMapProj_3 R.F) x) := fun x =>
      locGt_3 (submodAux_21 continuousLinearMapProj_3 R.F) hLocEq_4 fun v =>
        matrixDep_3 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * rangeInc K τ l)) v x
    have E7 := hHComp_2 _ _ _ continuousLinearMapProj_3⁻¹ hLocEqBy hLocGtRangeInclusion T
    have hInv : submodAux_21 continuousLinearMapProj_3⁻¹ (submodAux_21 continuousLinearMapProj_3 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : submodAux_21 (continuousLinearMapProj_3⁻¹ * subalgebraEqTop * continuousLinearMapProj_3) R.F = submodAux_21 continuousLinearMapProj_3⁻¹ (submodAux_21 subalgebraEqTop (submodAux_21 continuousLinearMapProj_3 R.F)) := by
      rw [hComp, hComp]
    rw [submodEq_100, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M07287
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 DependsMes)
open Arithmetic.E.UFRep (eNNRealId)
namespace ElimLogCond_2
variable {𝒜 : Type}
/-- 以 fun α => v (.inl α) + u * v (.inr α) 定义此量。 -/ def inlInr_50 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)
/-- 逐点验证 ValFinty (inlInr_50 (𝒜 := 𝒜) u)。 -/ theorem inlInr_73 (u : ℕ) : ValFinty (inlInr_50 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [inlInr_50, Pi.add_apply]
    ring
  · funext α
    simp [inlInr_50]
/-- 化简后得到积的等式。 -/ theorem inlInrGtElim [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    TopBotCond (inlInr_50 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨inlInr_73 u, fun _ v => ?_⟩
  simp only [natDeg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inlInr_50, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring
/-- 改写后证明 LocMes V w 0。 -/ theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 := ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
end ElimLogCond_2
open ElimLogCond_2 in
/-- 逐步推得条件 CardCondCond_6。 -/ theorem finishHlift : CardCondCond_6 := by
  intro finishAux finishAux_3 finishAux_6 finishAux_10 finish A n L hL 𝒜 _ _ z z₁ w a u D c hok hu hz hlift
    Z hZImpl
  obtain ⟨-, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    arithmeticElimInr_2, -, -, -, hZLoc⟩ := Arithmetic.E.arithmeticElimInr
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hpowA : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 := hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hok.card
  have hexpAux : Real.exp (-L.x) ≤ Real.exp (n * L.S.real18 - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.arithmeticOrder.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hIsProbabilityMeasureEqUnfold := hL.arithmeticOrder.2.2.1
  have hcard2 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have inlInr : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.real18 - L.x)).le
  have finsuppSingle_53 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) := mul_le_mul h1 hexpAux (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  have hCardEqBy_49 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := by
    refine le_trans ?_ hIsProbabilityMeasureEqUnfold
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJA : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftData.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.lamBinEntropy_2.2.2.1
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq (∅ : Finset MAI) z₂
  have hVc : LocMes V z₂ 0 := leOfEq hV
  obtain ⟨y, hy, hLevelMapEqBy⟩ := hlift V hVc
  have prodMulDistribHprod := finishAux_10 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) V = eNNRealId (inlInr_50 u) V := rfl
  rw [happ] at prodMulDistribHprod
  obtain ⟨g, hg⟩ := hZLoc _ Z z _ 0 prodMulDistribHprod hZImpl
  have hoff : saMvP (submodAux_21 g (eNNRealId (inlInr_50 u) V)) Z L.π := by
    unfold saMvP at hg ⊢
    linarith
  have hfam : L.S.FamA V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (finishAux_6 V z₂ L.x hVc).1 L.S hok.facBd P hP
    exact ⟨E, arithmeticElimInr_2 _ V E _ _ hE hCardEqBy_49⟩
  have hrep : L.S.SmBd V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (finishAux L.S).mono hLevelMapEqBy le_rfl fun P hP hq => ?_
    exact (finishAux_3 L.S P V _ a y _ _ hP hq).opTgt y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.arithmeticOrder.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hHy_5⟩ :=
    finish L hL V Z (inlInr_50 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hfam (fun α => hVc.1 α) hoff (inlInrGtElim u w)
    (by have := hok.card; rw [Fintype.card_sum] at this; omega) hok.sum
  refine ⟨y', hy', (finishAux L.S).mono hHy_5 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (finishAux_3 L.S P Z _ a y' _ _ hP hq).opTgt y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M04297
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH dep3)
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
omit [DecidableEq ι] in
/-- 证明SmLiftH的等式。 -/ private theorem depGtInr (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injectiveAux_2 h), fun β β' => ?_⟩
  exact hR.hDepNeInr β β' _
omit [DecidableEq ι] in
/-- 逐点验证和的等式。 -/ private theorem depEq_29 (hR : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (β : InrD dep)
    (h : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)) (h' : top K τ (G.InrD.submatId β) = rangeInc K τ (G.InrD.submatId β)) :
    (fun j => (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (algMap K dep τ (β, false), j)) =
      fun j => (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : depAux_19 K dep τ ω (algMap K dep τ (β, false), j) = 0 := (hR.hDepEq ω).1 (β, false) j
  change aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) + depAux_19 K dep τ ω (algMap K dep τ (β, false), j) = 0 + polyMvP K dep τ ω ((β, true), j)
  rw [h₁, hR.hDepEqTop β j]
  simp [polyMvP, h, h']
set_option maxRecDepth 8192 in
/-- 分情况证明条件 DepCondCond_8。 -/ theorem depLeTrans : DepCondCond_8 := by
  intro liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := liouvilleAux K dep τ hK hS
  have L := liouvilleAux_2 K hK R.Z (K.mvPIffEval (toLexA K dep))
  have mulLeAdd := (liouvilleAux_6 K).1 (toLexA K dep)
  have hloc := R.hElimGt.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have h6Aux : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  set top : InrD dep → toLexA K dep := fun β => algMap K dep τ (β, false)
  set bot : InrD dep → toLexA K dep := fun β => Sum.inr (β, true)
  have hsep : SmLiftH top bot := depGtInr hR
  have hSubalgebraMemArith : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have subringAux_507 : K.ssrMvP R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (APF.RMA.box R.y₀ (R.Θ ω))
      (K.erA 60 + K.erA 60 + 1) 100 (1 + 1 + 1) := L.box _ _ _ _ _ _ _ _ _ R.depAux_9 (R.depAux_16 ω) h2
  have hTopGtDep : K.ssrMvP R.Z (matrixAux_31 top bot (fun _ => (0 : A.psIdl)) (K.mvPIffEval _)) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω)
      (APF.RMA.box R.y₀ (R.Θ ω)) (K.erA 60 + K.erA 60 + 1) (99 + 1) (1 + 1 + 1) := (L.mvPDvdEval top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 subringAux_507
  have hpullImpl := (mulLeAdd.mvPDvdEval top bot (fun β => z (G.InrD.submatId β)) hsep).2.2 hSubalgebraMemArith fun _ => 0
  have hoff' : saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := liouvilleAux_2 K hK R.Z (matrixAux_31 top bot (fun _ => (0 : A.psIdl)) (K.mvPIffEval (toLexA K dep)))
  have sm2 := L₀.carry R.Z (dep11 K dep τ z) _ g _ _ _ 99 1 _ hloc hoff' hpullImpl hTopGtDep
  have algebraMapEqSingle : K.ssrMvP R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (g • (APF.RMA.box R.y₀ (R.Θ ω)))
      (K.erA 60 + K.erA 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.mvPDvdEval top bot _ _ _ _ _ _ hsep fun β => ?_).1 sm2
    by_cases h : z (G.InrD.submatId β) = 0
    · exact Or.inl (by simp [h, RealDep.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (subMemL · l) (depEq_29 hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have evalEqZero_3 : K.S.FamA R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep τ) R.hElimGt hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := liouvilleAux_3 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ evalEqZero_3 algebraMapEqSingle subringAux_507 (by norm_num) (by norm_num) h6Aux
  have one_le := hK.oneBound_7 (i := 60) (by norm_num)
  have hDistBound_9 : dist (g • (APF.RMA.box R.y₀ (R.Θ ω))) (APF.RMA.box R.y₀ (R.Θ ω)) ≤ 7 * K.erA 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ m * (7 * K.erA 60) := by
    unfold DepSmDep.sub19
    rw [← (A.placeEq q g ((m : ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω))) 0 L2Pt.o).1]
    refine ((A.natNeEval2 q).distBd26 _ _).trans ?_
    rw [GsGeo.sgAbsEq, ← GsGeo.arLeftMat, RMA.distE, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hDistBound_9 (Nat.cast_nonneg m)
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.logDetEqMax.1])
  have hfin : K.L * (7 * K.erA 60) ≤ K.erA 10 * K.J := by
    have e₁ := hK.mulBoundAux_6 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.valPos4 73
    have e₃ := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 60
    have hJA := hK.valuePos_3
    calc K.L * (7 * K.erA 60) = 7 * (K.erA 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.erA 73 * K.J := by nlinarith
      _ ≤ K.erA 10 * K.J := mul_le_mul_of_nonneg_right e₁ hJA.le
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.erA 60)) := mul_le_mul_of_nonneg_left hν diffExp
    _ = (m * Real.log (q : ℕ)) * (7 * K.erA 60) := by ring
    _ ≤ K.L * (7 * K.erA 60) := mul_le_mul_of_nonneg_right hLogLeL (by linarith)
    _ ≤ K.erA 10 * K.J := hfin
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
