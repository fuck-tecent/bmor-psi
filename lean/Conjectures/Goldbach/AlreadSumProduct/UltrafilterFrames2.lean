import Conjectures.Goldbach.AlreadSumProduct.CrossRatioHeights
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates10
import Conjectures.Goldbach.AlreadSumProduct.EtaleCoordinateSystems

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 通过超滤子极限构造局部标架。对超越基构造并延拓对偶导子。把赋值环的整性条件转为特化点的局部界。 -/

/- P.M78429 -/
section
namespace Arithmetic.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
/-- 证明条件 P G^[99 ^ j]。 -/ theorem ChainValid.at {i : ℕ} (h : ChainValid G^[99 ^ i] P) (hG : ValH G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.facBd2 hij)
/-- 证明条件 ChainValid (jump G)^[99 ^ 0] P。 -/ theorem ChainValid.next {i : ℕ} (h : ChainValid G^[99 ^ i] P) (hG : ValH G) (hi : i ≤ 99 := by norm_num) :
    ChainValid (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.powLeJump hi b).trans (h' b)
/-- 证明条件 ChainValid G^[99 ^ (i + 1)] P。 -/ theorem ValH.liftAux_3 (hG : ValH G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : ChainValid G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.liftAux_6 i h')
/-- 证明条件 ChainValid。 -/ theorem ValH.effectiveFormJump (hG : ValH G) (h : ∀ G', ClosedCondDimCond 1 G^[99 ^ 0] G' → P G') : ChainValid (EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩
open CardAbs in
/-- 证明条件 LiftCondCond_5。 -/ theorem countDependent : LiftCondCond_5 := by
  intro algOfSizeNatAbs mvPolyDistinct count dependent relative root base cramer above quot span simple deriv norm relation readyAux etale
    normal minpoly integral residueNeEval G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have am := h₀.liftAux_3 0 fun _ h => algOfSizeNatAbs _ _ h
  have co := h₀.liftAux_3 0 fun _ h => count _ _ h
  have de := h₀.liftAux_3 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have pMemIdeal := h₀.liftAux_3 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have aevalMemSubmodule := h₁.effectiveFormJump fun _ h => mvPolyDistinct _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.effectiveFormJump fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((pMemIdeal.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace pMemIdeal := (pMemIdeal.next h₀).next h₁
  have toPAct := h₂.liftAux_3 0 fun _ h => root _ _ h
  have boundedDegreePolynomial := h₂.liftAux_3 1 fun _ h => base _ _ h (toPAct.at h₂ 1)
  have cr := h₂.liftAux_3 0 fun _ h => cramer _ _ h (am.at h₂ 0) (aevalMemSubmodule.at h₂ 0)
  have differentiableOnE := h₂.liftAux_3 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have aLePow := h₂.liftAux_3 2 fun _ h => quot _ _ h (aevalMemSubmodule.at h₂ 2) (de.at h₂ 2) (boundedDegreePolynomial.at h₂ 2) (differentiableOnE.at h₂ 2)
  have sp := h₂.liftAux_3 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (aevalMemSubmodule.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (differentiableOnE.at h₂ 3) (aLePow.at h₂ 3)
  have siA := h₂.liftAux_3 0 fun _ h => simple _ _ h
  have natBd := h₂.liftAux_3 1 fun _ h => deriv _ _ h (am.at h₂ 1) (aevalMemSubmodule.at h₂ 1) (siA.at h₂ 1)
  have nm := h₂.liftAux_3 0 fun _ h => norm _ _ h (aevalMemSubmodule.at h₂ 0)
  have re := h₂.liftAux_3 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have etaleLam := h₂.liftAux_3 1 fun _ h => etale _ _ h readyAux (re.at h₂ 1)
  have it := h₂.liftAux_3 4 fun _ h => integral _ _ h minpoly (aevalMemSubmodule.at h₂ 4) (pMemIdeal.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.liftAux_3 0 fun _ h => residueNeEval _ _ h (aevalMemSubmodule.at h₂ 0) (pMemIdeal.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (aevalMemSubmodule.next h₂) _ hG.2, (de.next h₂) _ hG.2, (pMemIdeal.next h₂) _ hG.2, (aLePow.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (siA.next h₂) _ hG.2, (natBd.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (etaleLam.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩
open MatFld in
/-- 证明条件 CardCondCond_3。 -/ theorem jumpLift_2 (hGGIndepHspanHsize : submoduleMatrix.RationalPointAux.BallEtaleSizedIteratesData) (lattice : submoduleMatrix.Core.AddSubgroupMatrixCond_5)
    (finrankCastPos : DegreeOneTransfer.NumFieldIdealCond) (denominator : DegreeOneTransfer.NumFieldLogCond_2) (specIdentity : UniformlyEncardCond.PrimeWittVectorCond)
    (fixed : WittTaylorExpansion.PrimeMvPolyCond) (natDegreeAux : WittTaylorExpansion.PolyMonicCond_2) (clear : WittTaylorExpansion.PrimeCharPCond_8) (gateAux_2 : FinitePlaceCoreTheory.ModelIdealCond_5)
    (primeSubmodMatrix : ∀ (p : ℕ) [Fact p.Prime], submoduleMatrix.SubgroupCoreConditionCondition.WittVectorCardCond p (APF.ResGeo.PFC p)) (choice : FinitePlaceCoreTheory.ModelNumFieldCond)
    (height : LiftCardCondCond_2) (wide : LiftSubmodMatrixCond_2) (algebraicIndependentGtIdeal : LiftSubmodMatrixCond_3) (algebra : EffectiveFormLiftCond_6)
    (special : LiftSubmodMatrixCond) (flowAux_2 : SubmodMatrixCoreCond_4) (filter2 : EffectiveFormLiftCond_7)
    (numBoundAux : LiftCond_84) (trueGt : LiftCond_15) (merge : EffectiveFormLiftCond_2) (matrixCard : LiftCond_125)
    (input : LiftCond_72) (sumNeClosedBall : EffectiveFormLiftCond) (matNeZero : LiftCond_78) (trace : LiftCond_83)
    (weights : LiftCond_57) (base : LiftCond_55) (descendsImpl : LiftCond_60) (lifts : IdealMvPolyCond_9)
    (cover : LiftCond_8) (wittVector_9 : LiftCond_95) (taylor : LiftCond_93)
    (arithmeticEffectiveForm_2 : LiftFacCond) (family : LiftPrimeCond_4) (existsMvPolyAeval_3 : LiftPrimeCond_2)
    (classes : LiftPrimeCond_3) (count : LiftPrimeCond) (fmA : PrimeSubmodMatrixCond) (formula : LiftCond_31)
    (gate : LiftCond_197) : CardCondCond_3 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have wi := h₀.liftAux_3 0 fun _ h => wide _ _ h hc
  have morSubalgebraEndGt := h₀.liftAux_3 0 fun _ h => algebraicIndependentGtIdeal _ _ h
  have al := h₀.liftAux_3 1 fun _ h => algebra hGGIndepHspanHsize _ _ h (morSubalgebraEndGt.at h₀ 1)
  have sp := h₀.liftAux_3 0 fun _ h => special _ _ h
  have sh := h₀.liftAux_3 0 fun _ h => (flowAux_2 lattice _ _ h).2
  have st := h₁.effectiveFormJump fun _ h => filter2 finrankCastPos _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.effectiveFormJump fun _ h => matNeZero _ _ h
  have ws := h₁.effectiveFormJump fun _ h => weights _ _ h
  have el := h₁.effectiveFormJump fun _ h => arithmeticEffectiveForm_2 clear _ _ h
  have he := h₂.liftAux_3 0 fun _ h => height _ _ h
  have re := h₂.liftAux_3 0 fun _ h => (flowAux_2 lattice _ _ h).1
  have condInrFilterGt := h₂.liftAux_3 0 fun _ h => numBoundAux hGGIndepHspanHsize _ _ h
  have mesAux2 := h₂.liftAux_3 1 fun _ h => trueGt _ _ h (condInrFilterGt.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have toSm2 := h₂.liftAux_3 1 fun _ h => merge finrankCastPos denominator _ _ h (re.at h₂ 1)
  have subIsSymm := h₂.liftAux_3 0 fun _ h => matrixCard _ _ h
  have cPair := h₂.liftAux_3 0 fun _ h => input hGGIndepHspanHsize _ _ h (sp.at h₂ 0)
  have aevalMemSubmodule := h₂.liftAux_3 2 fun _ h => sumNeClosedBall denominator _ _ h (mesAux2.at h₂ 2) (toSm2.at h₂ 2) (subIsSymm.at h₂ 2) (cPair.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.liftAux_3 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have boundedDegreePolynomial := h₂.liftAux_3 0 fun _ h => base _ _ h
  have fd := h₂.liftAux_3 1 fun _ h => descendsImpl specIdentity _ _ h (tr.at h₂ 1)
  have pf := h₂.liftAux_3 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (boundedDegreePolynomial.at h₂ 3) (fd.at h₂ 3) (aevalMemSubmodule.at h₂ 3)
  have differentiableOnGtEval := h₂.liftAux_3 0 fun _ h => wittVector_9 fixed natDegreeAux _ _ h
  have ta := h₂.liftAux_3 1 fun _ h => taylor clear _ _ h (differentiableOnGtEval.at h₂ 1)
  have fa := h₂.liftAux_3 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.liftAux_3 0 fun _ h => existsMvPolyAeval_3 _ _ h
  have cc := h₂.liftAux_3 0 fun _ h => classes _ _ h
  have cn := h₂.liftAux_3 0 fun _ h => count _ _ h
  have arrGt := h₂.liftAux_3 1 fun _ h => fmA gateAux_2 primeSubmodMatrix _ _ h (un.at h₂ 1)
  have cf := h₂.liftAux_3 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.liftAux_3 5 fun _ h => gate choice _ _ h (arrGt.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2
open Field in
/-- 证明条件 ModelCondCond_6。 -/ theorem liftHeight_2 (dual : DualCond_2) (mulEq_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3)
    (arithmeticCond_172 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_22) (minor : DerivationCharZeroTheory.CharZeroDerivationCond_11) (matrixAux_75 : MvPolyPolyRootClsData.MatrixDetCond_12)
    (free : MvPolyPolyRootClsData.CharZeroIntermediateFieldCond_8) (covers : MvPolyPolyRootClsData.MvPolyPolyCond)
    (identities : MvPolyPolyRootClsData.ModelAevalCondCond) (compare : CharZeroH.NumFieldAbsValCond_2) (height : LiftCardCondCond_2)
    (tangent : LiftCardCondCond_3) (lift : CharZeroMvPolyCond_5) (etale : MvPolySpecialisesCond) (intermediateFieldAdjoin_5 : DualCondLiftCond_5)
    (basis : DualCondLiftCond_4) (point : LiftCond_33) (mvPolyDistinct : LiftCond_52) (deriv : LiftCond_77)
    (generator : LiftCond_29) (exchange : LiftCond_89) (tree : LiftCond_74)
    (model : LiftCond_61) (gate : LiftEffectiveFormCond) (choice : LiftCond_59) (root : LiftCond_92)
    (contraction : LiftCond_56) (relation : LiftEffectiveFormCond_2) (step : EffectiveFormLiftCond_4) : ModelCondCond_6 := by
  intro G G' hG (la : ChainValid G^[99 ^ 0] _) (lamBinEnt : ChainValid G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.liftAux_3 0 fun _ h => height _ _ h
  have ta := h₀.liftAux_3 0 fun _ h => tangent _ _ h
  have singleMembership := h₀.liftAux_3 0 fun _ h => intermediateFieldAdjoin_5 dual lift etale _ _ h (la.at h₀ 0)
  have evalEq_4 := h₀.liftAux_3 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapA2 := h₀.liftAux_3 1 fun _ h => mvPolyDistinct _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.liftAux_3 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.liftAux_3 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.liftAux_3 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have finsuppAntidiagIffDegree := h₀.liftAux_3 1 fun _ h =>
    model free covers identities (tree matrixAux_75) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.liftAux_3 2 fun _ h => gate _ _ h (la.at h₀ 2) (finsuppAntidiagIffDegree.at h₀ 2) (lamBinEnt.at h₀ 2)
  have toPAct := h₀.liftAux_3 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.liftAux_3 1 fun _ h =>
    contraction (choice mulEq_31 ext) arithmeticCond_172 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (toPAct.at h₀ 1)
  have sr := h₀.liftAux_3 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (comapA2.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.liftAux_3 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (singleMembership.at h₀ 4) (evalEq_4.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2
open HeightBounds in
/-- 证明条件 ModelCondCond_4。 -/ theorem liftHeight (dual : DualCond_2) (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3) (le : CharZeroH.NumFieldInfinitePlaceCond_2)
    (euler : valAuxL.SystemOrderReductionHypotheses) (sum : MatrixLinearIndependentCondition.NumFieldFinitePlaceCond_3) (count : MatrixLinearIndependentCondition.PairNumFieldCond)
    (height : LiftCardCondCond_2) (tangent : LiftCardCondCond_3) (point : Field.LiftCond_33)
    (mvPolyDistinct : Field.LiftCond_52) (frames : LiftCond_13) (quot : LiftCond_26)
    (maximalEqLog : LiftCond_34) (mvPolyAux_49 : LiftCond_46) (normal : LiftCond_23) (comapBdL : SystemLeadCond_6)
    (algebraicIndependentEq : LiftCond_27) (algMapIff : LiftCond_22) (integers : LiftCond_94) (zero : LiftCond_44)
    (fmA : LiftCond_48) (hypersurfaceImpl : LiftCond_28) (field : LiftDualCondCond_2)
    (normLeEval : LiftDualCondCond_3) (expansionAux_3 : LiftDualCondCond) (impArithGt : DualCondCond) : ModelCondCond_4 := by
  intro G G' hG (la : ChainValid G^[99 ^ 0] _) (fldNorm : ChainValid G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.liftAux_3 0 fun _ h => height _ _ h
  have ta := h₀.liftAux_3 0 fun _ h => tangent _ _ h
  have evalEq_4 := h₀.liftAux_3 0 fun _ h => point _ _ h (la.at h₀ 0)
  have comapA2 := h₀.liftAux_3 1 fun _ h => mvPolyDistinct _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.liftAux_3 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (fldNorm.at h₀ 1)
  have matrixAux_17 := h₀.liftAux_3 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.liftAux_3 0 fun _ h => maximalEqLog _ _ h
  have ho := h₀.liftAux_3 0 fun _ h => mvPolyAux_49 _ _ h
  have nb := h₀.liftAux_3 3 fun _ h => normal euler _ _ h (matrixAux_17.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.liftAux_3 4 fun _ h => algebraicIndependentEq comapBdL _ _ h (nb.at h₀ 4)
  have mapMulMulNeZeroEq := h₀.liftAux_3 3 fun _ h => algMapIff _ _ h (matrixAux_17.at h₀ 3)
  have it := h₀.liftAux_3 4 fun _ h => integers _ _ h (mapMulMulNeZeroEq.at h₀ 4)
  have nz := h₀.liftAux_3 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have baseSuppEq := h₀.liftAux_3 1 fun _ h => fmA _ _ h (nz.at h₀ 1)
  have hy := h₀.liftAux_3 5 fun _ h => hypersurfaceImpl _ _ h (baseSuppEq.at h₀ 5) (ga.at h₀ 5)
  have rangeEq_3 := h₀.liftAux_3 2 fun _ h => field _ _ h (la.at h₀ 2) (comapA2.at h₀ 2) (fr.at h₀ 2)
  have toAffPt := h₀.liftAux_3 0 fun _ h => normLeEval _ _ h (la.at h₀ 0)
  have vandermondeEqProd := h₀.liftAux_3 3 fun _ h => expansionAux_3 sum count _ _ h (la.at h₀ 3) (evalEq_4.at h₀ 3) (toAffPt.at h₀ 3) (rangeEq_3.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (mapMulMulNeZeroEq.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    impArithGt dual ext _ ((vandermondeEqProd.next h₀) _ hG.2)⟩
end Arithmetic.V.EffectiveForm
end

/- P.M96912 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.Lang
open AbcStatement NumberField Height MvPolynomial Module
/-- 规定所列情形至少成立一种。 -/ def PairAlgIndependentCond_4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m 0 f),
    AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.heightOneSpectrumVal y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
/-- 规定所列情形至少成立一种。 -/ def PairAlgIndependentCond_5 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m 0 f),
    AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      Specialises P.x y → Exceptional (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.heightOneSpectrumVal y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)
variable (G : ℕ → ℕ)
/-- 规定 ht x ≤ G g * (1 + ∑ l, ht (w l))。 -/ def NumFieldPolyCond : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), NatDegreeBddDegreeCond g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))
/-- 要求存在 p 等，使所列约束同时成立。 -/ def PairAlgIndependentCond_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  AlgIndependentAlgOfSize g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, QuotOfSize g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, BddDegA (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))
/-- 规定条件 NumFieldPolyCond G'。 -/ def LangCond : Prop := ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → NumFieldPolyCond G'
/-- 规定条件 PairAlgIndependentCond_2 G'。 -/ def LangCond_6 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → Field.FamGenCond G → NumFieldPolyCond G →
  PairAlgIndependentCond_2 G'
/-- 规定条件 PairAlgIndependentCond_4 G' (atSum G')。 -/ def LangCond_11 : Prop := ∀ G G', Lift G G' → PairAlgIndependentCond_2 G → AbcStatementPairCond G (atSum G) → PairAlgIndependentCond_4 G' (atSum G')
/-- 规定条件 PairAlgIndependentCond_5 G' G'。 -/ def LiftCond_236 : Prop := ∀ G G', Lift G G' → PairAlgIndependentCond_2 G → EffectiveLogDerivatives.PairMvPolyCond G G → PairAlgIndependentCond_5 G' G'
/-- 规定条件 IsCMCondCurvesCond。 -/ def ArithEffectiveFormCond_16 : Prop := ∀ e C, PairAlgIndependentCond_4 e C → IsCMCondCurvesCond
/-- 证明条件 ChainValid。 -/ theorem jumpAux_24 (size : CardCondCond_4) (height : LiftCardCondCond_2) (point : Field.LiftCond_33) (root : LangCond)
    (sections : LangCond_6) {G : ℕ → ℕ} (h : ValH G) : ChainValid (jump (jump^[3] G)) PairAlgIndependentCond_2 := by
  have la : ChainValid (jump^[3] G) CardAbs.ColumnAxioms := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.valuationCondEffectiveForm 3
  generalize jump^[3] G = H at la h₃
  replace la : ChainValid H^[99 ^ 0] CardAbs.ColumnAxioms := la
  have he := h₃.liftAux_3 0 fun _ h' => height _ _ h'
  have evalEq_4 := h₃.liftAux_3 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have toPAct := h₃.liftAux_3 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.liftAux_3 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (evalEq_4.at h₃ 2) (toPAct.at h₃ 2)).next h₃
end Arithmetic.V.EffectiveForm.Lang
end
end

/- P.M27489 -/
section
namespace Arithmetic.V.BddDegA.ExplicitInequalities
open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm
/-- 用幂定义 arithmeticBddDegree_2。 -/ def arithmeticBddDegree_2 (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d
/-- 取值为 jump (jump^[3] G)。 -/ def eNNReal_5 (G : ℕ → ℕ) : ℕ → ℕ := jump (jump^[3] G)
/-- 取值为 (eNNReal_5 G)^[99]。 -/ def eNNReal_15 (G : ℕ → ℕ) : ℕ → ℕ := (eNNReal_5 G)^[99]
/-- 取值为 d * (E g * B + E (g + d) * (1 + Δ))。 -/ def arithmeticBddDegree_3 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))
/-- 用幂定义 arithmeticBddDegree。 -/ def arithmeticBddDegree (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (arithmeticBddDegree_2 d (arithmeticBddDegree_3 E g d Δ B) + 1) ^ (g + 1)
/-- 取值为 arithmeticBddDegree (eNNReal_15 G) g d Δ B。 -/ def eNNReal_13 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := arithmeticBddDegree (eNNReal_15 G) g d Δ B
/-- 规定所列各项素位条件。 -/ def PairAlgIndependentCond_8 (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m 0 f),
    AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.heightOneSpectrumVal y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (E g) (y ∘ T) ∧ P.heightOneSpectrumVal y ≤ B}.ncard ≤
        K g d Δ B
end Arithmetic.V.BddDegA.ExplicitInequalities
end

/- P.M94356 -/
section
namespace Arithmetic.V.BddDegA.ExplicitInequalities
open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm
/-- 规定 ValH (eNNReal_5 G) 等条件。 -/ def ValCondENNRealCond : Prop :=
  ValCondJumpCond → ∀ G : ℕ → ℕ, ValH G → ValH (eNNReal_5 G) ∧ ∀ b, G b ≤ eNNReal_5 G b
/-- 规定条件 AbcStatementPairCond H (atSum H)。 -/ def ArithBddDegreeCond : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → AbcStatementPairCond G (atSum G) → AbcStatementPairCond H (atSum H)
/-- 规定条件 Lang.LangCond。 -/ def LangCond : Prop := Lang.LangCond
/-- 规定条件 Lang.LangCond_6。 -/ def LangCond_6 : Prop := Lang.LangCond_6
/-- 规定条件 Lang.LangCond_11。 -/ def LangCond_11 : Prop := Lang.LangCond_11
end Arithmetic.V.BddDegA.ExplicitInequalities
end

/- P.M90854 -/
section
namespace Arithmetic.V.BddDegA.ExplicitInequalities
open AbcStatement NumberField Height Module Arithmetic.V.EffectiveForm
namespace LangCond
/-- 证明 (g + 1) * G g + 1 ≤ G' g。 -/ theorem addBound_743 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : (g + 1) * G g + 1 ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, harith, -⟩ := iterateSuccPos G hG.1
  have h1 : g + 1 ≤ G^[1] g := by simpa using hlt g
  have h2 : G g ≤ G^[1] g := by simp
  have h3 : (g + 1) * G g ≤ G^[2] g := (harith 1 g _ _ h1 h2).2.1
  have h4 : 1 ≤ G^[2] g := by
    show 1 ≤ G (G g)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt _)
  exact (harith 2 g _ _ h3 h4).1.trans ((hmono 3 99 g g (by norm_num) le_rfl).trans (hG.2 g))
/-- 比较对数高度与有限和。 -/ theorem logHeightLeNatDegree {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsmulA : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [hsmulA, ← logHeight_comp_equiv Fin.revPerm]
  have honeA : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm) 0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (Arithmetic.V.BddDegA.heightBound_6 F _ honeA).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) => logHeight₁ (p.coeff e / p.leadingCoeff))
end LangCond
open LangCond in
/-- 证明条件 LangCond。 -/ theorem hliftHquot : LangCond := by
  intro G G' hlift hquot g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, hSpanEq⟩ : ∃ p : Polynomial F, p = R.map (MvPolynomial.aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = MvPolynomial.aeval w (R.coeff j) := fun j => by
    rw [hSpanEq, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [hSpanEq, Polynomial.eval_map]
    exact hx
  have hdegAux : p.natDegree ≤ g := by
    rw [hSpanEq]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hd.le
  have hcoefA : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤
      finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by
    intro j
    have hlead : p.coeff p.natDegree = p.leadingCoeff := rfl
    have hQ : QuotOfSize g w (p.coeff j / p.leadingCoeff) := by
      refine ⟨R.coeff j, R.coeff p.natDegree, hR.2 j, hR.2 _, ?_, ?_⟩
      · rw [← hcoeff, hlead]
        exact hl
      · rw [← hcoeff, ← hcoeff, hlead]
        field_simp
    have h := hquot g F τ w _ hQ
    have h' : logHeight₁ (p.coeff j / p.leadingCoeff) / (finrank ℚ F : ℝ) ≤ G g * (1 + ∑ l, ht (w l)) := h
    rw [div_le_iff₀ hd] at h'
    exact h'.trans (le_of_eq (by ring))
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
    have hnn : (0 : ℝ) ≤ finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by positivity
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), (finrank ℚ F : ℝ) * (G g * (1 + ∑ l, ht (w l))) :=
          Finset.sum_le_sum fun e _ => hcoefA e
      _ = (p.natDegree + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by simp
      _ ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
          gcongr
  have oneLeExpExp := Arithmetic.V.BddDegA.leadingCoeffPoly F p x hp hpx
  have hCoeffsEq := logHeightLeNatDegree p hp
  have diffExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hc : ((g : ℝ) + 1) * G g + 1 ≤ G' g := by exact_mod_cast addBound_743 hlift g
  show logHeight₁ x / (finrank ℚ F : ℝ) ≤ _
  rw [div_le_iff₀ hd]
  have hFinrankEq_3 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * (1 + ∑ l, ht (w l)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd.le
  calc logHeight₁ x
      ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) + finrank ℚ F * (1 + ∑ l, ht (w l)) := by
        linarith
    _ = (((g : ℝ) + 1) * G g + 1) * (1 + ∑ l, ht (w l)) * finrank ℚ F := by ring
    _ ≤ G' g * (1 + ∑ l, ht (w l)) * finrank ℚ F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith)) hd.le
end Arithmetic.V.BddDegA.ExplicitInequalities
end

/- P.M12791 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.ModularFormHeights
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.RationalAbc Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond
open Arithmetic.V.RationalAbc.ModularFormHeights (surjIffVal NumFieldPlaceCond)
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 要求存在 P 等，使所列约束同时成立。 -/ def AbsValMatrixCond_12 : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < addLeCard w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ evalNeTop w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ addLeCard w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ addLeCard w A * (w P.det * w R.det)
/-- 规定给定的矩阵界。 -/ def AbsValInlCond_3 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < addLeCard w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * addLeCard w (fun α => A α ∘ .inl) ≤
      evalNeTop w (G (card ι + card κ + card μ + card τ)) * addLeCard w A
/-- 规定给定的矩阵界。 -/ def AbsValInlCond_5 : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < addLeCard w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * addLeCard w (fun α => A α ∘ .inl) ^ 2 ≤
      evalNeTop w (G (card ι + card κ + card μ + card τ)) * addLeCard w A ^ 2
/-- 规定给定的基数界。 -/ def AbsValInlCond_4 : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < addLeCard w A → 0 < addLeCard w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    addLeCard w A * addLeCard w (fun α => A' α ∘ .inl) ≤
      evalNeTop w (G (card ι + card ι' + card κ + card κ' + card μ)) * (addLeCard w A' * addLeCard w fun α => A α ∘ .inl)
/-- 限制 ∑ᶠ w, Real.log (a w) 的上界。 -/ def PrimesSupportCond : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ elimPadicNorm w y * a w ≤ evalNeTop (surjIffVal w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N
/-- 规定两组条件等价。 -/ def EtaleCoordinatesDerivationCond : Prop := ∀ (X : EtaleCoord) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.CardAbs g →
  X.LinearIndependentCond g v → card κ ≤ X.s ∧ (∀ a f, AlgOfSize g X.y f → AlgOfSize (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, AlgOfSize g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, AlgOfSize (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, AlgOfSize g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.LinearIndependentCond (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0
/-- 规定所列各项导子条件。 -/ def EtaleCoordinatesPrimesCond_4 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ → X.LinearIndependentCond g v →
    (∀ w, 0 < X.matrixDet_6 E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZero4 E w (f k)) ∧ matrixDet_2 v f ≠ 0 ∧
        X.matrixDet_6 E Φ v w = elimPadicNorm w (X.z.val (matrixDet_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.CharZero4 E w (f k)) → elimPadicNorm w (X.z.val (matrixDet_2 v f)) ≤ X.matrixDet_6 E Φ v w) ∧
    (Function.support fun w => Real.log (X.matrixDet_6 E Φ v w)).Finite ∧ |X.intE E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.LinearIndependentCond g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.intE E Φ v' = X.intE E Φ v
/-- 规定两组条件等价。 -/ def SubmodSpanCond_24 {X X' : EtaleCoord} (ε : EtaleCoord.EtaleCoordinatesCoordConstPrimesData X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)
/-- 要求存在满足所列约束的 r'。 -/ def EtaleCoordinatesDerivationCond_4 : Prop := ∀ (X X' : EtaleCoord) (ε : EtaleCoord.EtaleCoordinatesCoordConstPrimesData X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.LinearIndependentCond g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.LinearIndependentCond (g + 1) v' ∧ SubmodSpanCond_24 ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.SubmodSpanCond_7 g v → ArithCond_18 (Submodule.span X'.K (Set.range v')))
/-- 限制 X.intCoeff E Φ v 的上界。 -/ def EtaleCoordinatesPrimesCond_8 : Prop := ∀ (X X' : EtaleCoord) (ε : EtaleCoord.EtaleCoordinatesCoordConstPrimesData X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.MidMask g (G g) J → X'.MidMask g' (G g') J → X.CharZero2 g Φ → X'.CharZero2 g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.LinearIndependentCond g v → X'.LinearIndependentCond g' v' → SubmodSpanCond_24 ε v v' → X.intCoeff E Φ v ≤ X'.intCoeff E Φ' v' + G g'
/-- 要求存在 r 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_10 : Prop := ∀ (X : EtaleCoord) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.CardAbs g → X.LinearIndependentCond g v → n ≤ g → (∀ i, AlgOfSize g X.y (f i) ∧ AlgOfSize g X.y (γ i)) →
  ArithCond_18 (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.LinearIndependentCond (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    ArithCond_18 (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, aevalAux_2 f γ (b (.inl x)) = 0) ∧
    aevalAux_2 f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, aevalAux_2 f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => aevalAux_2 f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0
/-- 以 2 * X.intE E Φ b + G g 作为左端的上界。 -/ def EtaleCoordinatesPrimesCond_5 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.MidMask g (G g) J →
  X.CharZero2 g Φ → X.LinearIndependentCond g b → n ≤ g → (∀ i, AlgOfSize g X.y (f₀ i) ∧ AlgOfSize g X.y (γ₀ i)) → t ≠ 0 →
  ArithCond_18 (Submodule.span X.K (Set.range b)) → (∀ x, aevalAux_2 f₀ γ₀ (b (.inl x)) = 0) →
  aevalAux_2 f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, aevalAux_2 f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => aevalAux_2 f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, aevalAux_2 f γ (b x) = aevalAux_2 f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.CharZero4 E w (f k) ∧ AlgOfSize g X.y (γ k) ∧ elimPadicNorm w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.intE E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.intE E Φ b + G g
/-- 规定 ht θ ≤ Λ + r + ∑ t, ht (x t)。 -/ def BoundCond_2 : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, elimPadicNorm w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)
/-- 要求存在 Φ 使 X.CharZero2 (4 * g + 2) Φ。 -/ def LogCardCond_2 : Prop := ∀ (X : EtaleCoord) (g : ℕ) (S : Finset X.K), X.CardAbs g → FewOptimal g X.y S →
  ∃ Φ, X.CharZero2 (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ
/-- 规定条件 AbsValMatrixCond_12 G'。 -/ def LiftCond_110 : Prop := ∀ G G', Lift G G' → AbsValMatrixCond_12 G'
/-- 规定 AbsValInlCond_3 G' 等条件。 -/ def LiftCond_104 : Prop := ∀ G G', Lift G G' → AbsValMatrixCond_12 G →
  AbsValInlCond_3 G' ∧ AbsValInlCond_5 G' ∧ AbsValInlCond_4 G'
/-- 规定条件 PrimesSupportCond。 -/ def LiftCond_53 : Prop := NumFieldPlaceCond → PrimesSupportCond
/-- 规定条件 EtaleCoordinatesDerivationCond G'。 -/ def LiftLifCond : Prop := CharZeroIntermediateFieldCond_6 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → CardAbs.MatrixMvPolyCond_2 G → EtaleCoordinatesDerivationCond G'
/-- 规定条件 EtaleCoordinatesPrimesCond_4 G'。 -/ def LiftCond_107 : Prop := NumFieldPlaceCond → CharZeroIntermediateFieldCond_6 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationValCond G →
  EtaleCoordinatesDerivationCond G → EtaleCoordinatesPrimesCond_4 G'
/-- 规定条件 EtaleCoordinatesDerivationCond_4。 -/ def LiftCond_16 : Prop := CharZeroIntermediateFieldCond_6 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → EtaleCoordinatesDerivationCond_4
/-- 规定条件 EtaleCoordinatesPrimesCond_8 G'。 -/ def LiftCond_54 : Prop := CharZeroIntermediateFieldCond_6 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → PrimesSupportCond → ∀ G G', Lift G G' →
  CardAbs.ColumnAxioms G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesPrimesCond_4 G → AbsValInlCond_4 G → EtaleCoordinatesPrimesCond_8 G'
/-- 规定条件 EtaleCoordinatesDerivationCond_10 G'。 -/ def LiftBoundCondCond_3 : Prop := CharZeroIntermediateFieldCond_6 → CharZeroDerivationCond_3 → CharZeroSubmodCond_3 → ∀ G G', Lift G G' →
  CardAbs.ColumnAxioms G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesDerivationCond_10 G'
/-- 规定条件 EtaleCoordinatesPrimesCond_5 G'。 -/ def LiftBoundCondCond_2 : Prop := NumFieldPlaceCond → PrimesSupportCond → CharZeroDerivationCond_3 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  DerivationValCond G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesPrimesCond_4 G → AbsValInlCond_3 G → AbsValInlCond_5 G → EtaleCoordinatesPrimesCond_5 G'
/-- 规定条件 BoundCond_2。 -/ def BoundCondDerivationCond : Prop := NumFieldPlaceCond → BoundCond_2
/-- 规定条件 DerivationCond_6 G。 -/ def DerivationCondLiftCond : Prop := ∀ G, EtaleCoordinatesPrimesCond_8 G → DerivationCond_6 G
/-- 规定条件 SubmodCond_12 G'。 -/ def LiftBoundCondCond : Prop := NumFieldPlaceCond → PrimesMatrixCond_4 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → EtaleCoordinatesDerivationCond G →
  EtaleCoordinatesPrimesCond_4 G → SubmodCond_12 G'
/-- 规定条件 EtaleCoordinatesPrimesCond_3 G G'。 -/ def BoundCondCond : Prop := EtaleCoordinatesValCond → EtaleCoordinatesDerivationCond_4 → BoundCond_2 → LogCardCond_2 → ∀ G G₁ H G',
  LiftCond_17 G G₁ H G' → CardAbs.ColumnAxioms G → NumFieldQuotOfSizeCond G → DerivationValCond G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesPrimesCond_4 G →
  EtaleCoordinatesDerivationCond_10 G → EtaleCoordinatesPrimesCond_8 G → EtaleCoordinatesPrimesCond_5 G → EtaleCoordinatesCardCond G₁ H → EtaleCoordinatesPrimesCond_3 G G'
end Arithmetic.V.EffectiveLogDerivatives.ModularFormHeights
end
end

/- P.M00728 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.RationalAbc Arithmetic.V.RationalAbc.ContinuousDifferentiableAtCond Arithmetic.V.EffectiveLogDerivatives.ModularFormHeights Arithmetic.V.SpaceAt
open Arithmetic.V.RationalAbc.ModularFormHeights (NumFieldPlaceCond)
open Arithmetic.V.RationalAbc.IteratedDerivatives (matNeAbs exSubalgAlgIndep ArithCond_75 CharZeroDerivationCond_5 CharZeroDerivationCond_8)
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 要求存在 v' 使 X.LinearIndependentCond (G g) v'。 -/ def EtaleCoordinatesDerivationCond_9 : Prop := ∀ (X : EtaleCoord) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.MidMask g (G e) J → X.SubmodSpanCond_7 g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.LinearIndependentCond (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.CharZero2 e Φ → X.MatrixDetCond_6 E Φ v Λ → X.MatrixDetCond_6 E Φ v' Λ
/-- 要求存在 m 等，使所列约束同时成立。 -/ def CharZeroDerivationCond_24 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), ArithCond_75 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => matNeAbs (v ∘ a b) (x l)).det ≠ 0
/-- 规定加入新坐标后的代数关系界。 -/ def EtaleCoordinatesDerivationCond_5 : Prop := ∀ (X : EtaleCoord) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.CardAbs g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize g X.y (u a (X.T i))) → AlgOfSize g X.y x →
    AlgOfSize (G g) X.y (matNeAbs u x)
/-- 规定 AlgIndependentCond 的适用条件。 -/ def EtaleCoordinatesDerivationCond_12 : Prop := ∀ (X : EtaleCoord) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CardAbs g →
  X.LinearIndependentCond g v → k ≤ g → X.AlgIndependentCond (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, ArithCond_75 v (exSubalgAlgIndep (k := k) (X.T ∘ i))
/-- 要求存在 N 等，使所列约束同时成立。 -/ def EtaleCoordinatesDerivationCond_7 : Prop := ∀ (X : EtaleCoord) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CardAbs g → X.LinearIndependentCond g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, AlgOfSize (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ BddDegA (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = matNeAbs (v ∘ a) (exSubalgAlgIndep (X.T ∘ i) b)
/-- 要求存在 k 使 0 < k。 -/ def EtaleCoordinatesDerivationCond_2 : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : EtaleCoord) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.MidMask g (G g) J → X.LinearIndependentCond g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, elimPadicNorm w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (matNeAbs (v ∘ a) (exSubalgAlgIndep (X.T ∘ i) b)) = 0
/-- 规定 X.intE E Φ v ≤ r * Λ + G r。 -/ def EtaleCoordinatesPrimesCond_2 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ → X.LinearIndependentCond g v →
    X.MatrixDetCond_6 E Φ v Λ → X.intE E Φ v ≤ r * Λ + G r
/-- 要求存在 Φ' 使 X.CharZero2 (G g) Φ'。 -/ def EtaleCoordinatesPrimesCond_9 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ → X.LinearIndependentCond g v → FewOptimal g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.CharZero2 (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.CharZero4 E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, elimPadicNorm w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        elimPadicNorm w (X.z.val (matNeAbs (fun j => ∑ b, c (a j) b • v b) x)) * X.matrixDet_6 E Φ v w ^ 2 ^ m ≤
          X.matrixDet_6 E Φ' v w ^ 2 ^ m
/-- 给出有限和的等价表达式。 -/ def CharZeroPointCond_5 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : PtA K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, matNeAbs (v ∘ a) h ∈ z.A ∧ (∀ j b, matNeAbs (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, matNeAbs (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (matNeAbs (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (matNeAbs (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (matNeAbs (v ∘ a) (x l))
/-- 要求存在 Φ' 使 X.CharZero2 (G g) Φ'。 -/ def EtaleCoordinatesPrimesCond_7 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.MidMask g (G g) J →
  X.CharZero2 g Φ → X.LinearIndependentCond g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.MatrixDetCond_6 E Φ v (-Λ) →
  (∀ w b, elimPadicNorm w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (matNeAbs (v ∘ a) (exSubalgAlgIndep (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (matNeAbs (v ∘ a) (exSubalgAlgIndep (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.CharZero2 (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.intE E Φ' v - X.intE E Φ v) + G g
/-- 规定所列各项导子条件。 -/ def EtaleCoordinatesAlgOfSizeCond : Prop := ∀ (X : EtaleCoord) (g : ℕ), X.CardAbs g →
  (∀ ξ : Fin X.s → X.K, (∀ i, AlgOfSize g X.y (ξ i)) → matrixDet_2 X.D ξ ≠ 0 → ∃ D, ArithCond_45 X.κ D ξ ∧ X.LinearIndependentCond (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, AlgOfSize g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, DerivationCharZeroTheory.DetEqCond X.κ D t ∧ X.LinearIndependentCond (G g) D
/-- 要求存在 Δ 使 Δ ≠ 0。 -/ def EtaleCoordinatesDerivationCond_11 : Prop := ∀ (X : EtaleCoord) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.CardAbs g → b + r = X.s → DerivationCharZeroTheory.DetEqCond X.κ D t → X.LinearIndependentCond g D → X.LinearIndependentCond g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ AlgOfSize (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), ArithCond_45 X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ intermediateFieldAux_19 X.κ t) →
        (matrixDet_2 D τ * matrixDet_2 v (ξ ∘ B')) ^ 2 = (Δ * matrixDet_2 X.D ξ * matrixDet_2 (D' ∘ B) τ) ^ 2
open Classical in
/-- 用对数定义 logElim。 -/ def logElim (X : EtaleCoord) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (elimPadicNorm w (X.z.val (matrixDet_2 D τ))) -
    w.elim 0 fun q => if ∃ k, elimPadicNorm w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0
/-- 规定所列各项支撑条件。 -/ def EtaleCoordinatesDerivationCond_8 : Prop := ∀ (X : EtaleCoord) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.DisjointSubgroupEquivCond G g J → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) →
  DerivationCharZeroTheory.DetEqCond X.κ D t → (∀ w, matrixDet_2 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ intermediateFieldAux_19 X.κ t ∧ AlgOfSize g X.y (τ w k)) →
    (Function.support fun w => logElim X D (τ w) w).Finite ∧ ∑ᶠ w, logElim X D (τ w) w ≤ J / (g + 1)
/-- 要求存在 Δ 使 Δ ≠ 0。 -/ def EtaleCoordinatesPrimesCond_10 : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.MidMask g (G g) J → X.CharZero2 g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) → DerivationCharZeroTheory.DetEqCond X.κ D t → X.LinearIndependentCond g D →
  X.LinearIndependentCond g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, matrixDet_2 D τ ≠ 0 ∧
    (∀ k, τ k ∈ intermediateFieldAux_19 X.κ t ∧ AlgOfSize (G g) X.y (τ k)) ∧
      Real.log (X.matrixDet_6 E Φ X.D w) + Real.log (elimPadicNorm w Δ) ≤ Real.log (X.matrixDet_6 E Φ v w) + logElim X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0
/-- 规定条件 EtaleCoordinatesDerivationCond_9 G'。 -/ def LiftProCond : Prop := CharZeroIntermediateFieldCond_6 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationValCond G → EtaleCoordinatesDerivationCond G →
  EtaleCoordinatesDerivationCond_9 G'
/-- 规定条件 CharZeroDerivationCond_24。 -/ def LiftCond_117 : Prop := CharZeroDerivationCond_8 → CharZeroDerivationCond_24
/-- 规定条件 EtaleCoordinatesDerivationCond_5 G'。 -/ def LiftCond_112 : Prop := ∀ G G', ClosedCondDimCond 1 G G' → CardAbs.ColumnAxioms G → EtaleCoordinatesDerivationCond_5 G'
/-- 规定条件 EtaleCoordinatesDerivationCond_12 G'。 -/ def LiftCond_122 : Prop := CharZeroIntermediateFieldCond_6 → CharZeroDerivationCond_24 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  EtaleCoordinatesDerivationCond_5 G → EtaleCoordinatesDerivationCond_12 G'
/-- 规定条件 EtaleCoordinatesDerivationCond_7 G'。 -/ def LiftCond_99 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesDerivationCond_7 G'
/-- 规定条件 EtaleCoordinatesDerivationCond_2 G'。 -/ def LiftCond_19 : Prop := ∀ G G', Lift G G' → DerivationValCond G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesDerivationCond_7 G → EtaleCoordinatesDerivationCond_2 G'
/-- 规定条件 EtaleCoordinatesPrimesCond_2 G'。 -/ def LiftCond_111 : Prop := NumFieldPlaceCond → PrimesSupportCond → ∀ G G', Lift G G' → EtaleCoordinatesPrimesCond_4 G → EtaleCoordinatesPrimesCond_2 G'
/-- 规定条件 EtaleCoordinatesPrimesCond_9 G'。 -/ def LiftCond_49 : Prop := NumFieldPlaceCond → LogCardCond_2 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationValCond G → EtaleCoordinatesDerivationCond G →
  EtaleCoordinatesPrimesCond_4 G → EtaleCoordinatesDerivationCond_5 G → EtaleCoordinatesPrimesCond_9 G'
/-- 规定条件 EtaleCoordinatesPrimesCond_7 G'。 -/ def LiftCond_102 : Prop := NumFieldPlaceCond → CharZeroPointCond_5 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationValCond G → EtaleCoordinatesDerivationCond G →
  EtaleCoordinatesPrimesCond_4 G → EtaleCoordinatesDerivationCond_5 G → EtaleCoordinatesPrimesCond_9 G → EtaleCoordinatesPrimesCond_7 G'
/-- 规定条件 DerivationLamCond G'。 -/ def LiftCond_45 : Prop := CharZeroDerivationCond_24 → ∀ G G', ClosedCondDimCond 1 G G' → CardAbs.ColumnAxioms G → DerivationValCond G → EtaleCoordinatesPrimesCond_4 G →
  EtaleCoordinatesDerivationCond_5 G → EtaleCoordinatesDerivationCond_9 G → EtaleCoordinatesDerivationCond_12 G → EtaleCoordinatesDerivationCond_2 G → EtaleCoordinatesPrimesCond_2 G → EtaleCoordinatesPrimesCond_7 G →
  DerivationLamCond G'
/-- 规定条件 EtaleCoordinatesAlgOfSizeCond G'。 -/ def LiftHeightTransferCond_3 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → CharZeroIntermediateFieldCond_6 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → EtaleCoordinatesAlgOfSizeCond G'
/-- 规定条件 EtaleCoordinatesDerivationCond_11 G'。 -/ def LiftHeightTransferCond_2 : Prop := CharZeroIntermediateFieldCond_6 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → EtaleCoordinatesDerivationCond_11 G'
/-- 规定条件 EtaleCoordinatesDerivationCond_8 G'。 -/ def LiftHeightTransferCond_4 : Prop := EtaleCoordinatesValCond → DualCond_2 → CharZeroInfinitePlaceCond → FinitePlacePrimesCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  DerivationValCond G → HtTransferA.CharZeroAlgIndependent G → TopologicalSpaceENNRealCond.EtaleCoordinatesAlgCond G → SizedCardCond G → EtaleCoordinatesDerivationCond_8 G'
/-- 规定条件 EtaleCoordinatesPrimesCond_10 G'。 -/ def LiftHeightTransferCond_5 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationValCond G → EtaleCoordinatesDerivationCond G → EtaleCoordinatesPrimesCond_4 G →
  EtaleCoordinatesAlgOfSizeCond G → EtaleCoordinatesDerivationCond_11 G → HtTransferA.EtaleCoordinatesDerivationCond_6 G → EtaleCoordinatesPrimesCond_10 G'
/-- 规定条件 DerivationCond_2 G'。 -/ def LiftCond_10 : Prop := EtaleCoordinatesValCond → NumFieldPlaceCond → ∀ G G', Lift G G' → DerivationValCond G → EtaleCoordinatesPrimesCond_4 G → EtaleCoordinatesAlgOfSizeCond G →
  EtaleCoordinatesDerivationCond_8 G → EtaleCoordinatesPrimesCond_10 G → DerivationCond_2 G'
end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
end
end

/- P.M32997 -/
section
noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvMat
open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.RationalAbc.mvMat
open Arithmetic.V.EffectiveLogDerivatives.HtTransferA Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
open Fintype (card)
variable (G : ℕ → ℕ)
/-- 限制 ht ((minpoly ℚ x).coeff k) 的上界。 -/ def NumFieldMinpolyCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)
/-- 要求存在 K₁ 等，使所列约束同时成立。 -/ def EtaleCoordinatesCharZeroCond : Prop := ∀ (X : EtaleCoord) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.CardAbs g → (∀ l, BddDegA g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstsAux X.K K₁ X.s) (x' : μ → K₁)
      (z : PtA K₁ F), ArithHeightTransferCond X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, AlgOfSize (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, Exceptional (G e) (X.z.val ∘ X.y) ∨ AlgOfSizeCond e (algebraMap X.K K₁ ∘ X.y) z
/-- 要求存在 n' 等，使所列约束同时成立。 -/ def EtaleCoordinatesCharZeroCond_2 : Prop := ∀ (X : EtaleCoord) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstsAux X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.CardAbs g → ArithHeightTransferCond X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, matrixDet_2 evalEqPoly (u β) ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (matrixDet_2 evalEqPoly (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, AlgOfSize (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : PtA K₁ F), AlgOfSizeCond (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', infinitePlaceMult (fun β => z.val (ι (matrixDet_2 evalEqPoly (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          infinitePlaceMult (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))
/-- 要求存在 e 使 e.det ≠ 0。 -/ def EtaleCoordinatesPrimesCond : Prop := ∀ (X : EtaleCoord) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.DisjointSubgroupEquivCond G g J →
  FewOptimal g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    ExpPrimesCond E (mass E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a
/-- 限制 infinitePlaceMult j u a b 的上界。 -/ def NumFieldMatrixCond_33 : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → ExpPrimesCond E Λ f m →
    (∀ β k, InfinitePlaceFinitePlaceCond N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, infinitePlaceMult j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))
/-- 规定给定的矩阵界。 -/ def LamStmt : Prop := ∀ (X : EtaleCoord) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstsAux X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.DisjointSubgroupEquivCond G g J →
  ArithHeightTransferCond X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, matrixDet_2 evalEqPoly (u β) ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (matrixDet_2 evalEqPoly (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PtA K₁ F), AlgOfSizeCond (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      infinitePlaceMult (fun β => z.val (ι (matrixDet_2 evalEqPoly (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))
/-- 规定所列情形至少成立一种。 -/ def MvPolyCardCond_24 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, BddDegA g (ρ i)) → (∀ k, BddDegA g (p k) ∧ BddDegA g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g
/-- 要求存在满足条件的有限集 𝒢。 -/ def PairCardCond_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgIndependentAlgOfSize g P T → ArithEffectiveFormCond P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FewOptimal (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g
/-- 规定所列情形至少成立一种。 -/ def PairMvPolyCond_4 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.UniformlyEncardCond P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), ArithEffectiveFormCond P T → AlgIndependentAlgOfSize g P T → DenBddDegreeCond g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, Specialises P.x y →
      Exceptional (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.heightOneSpectrumVal y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g
/-- 规定条件 EtaleCoordinatesCharZeroCond G'。 -/ def DualCondLiftCond : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroPointCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  PolyCardCond G → EtaleCoordinatesCharZeroCond G'
/-- 规定条件 EtaleCoordinatesCharZeroCond_2 G'。 -/ def DualCondLiftCond_2 : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → CharZeroH.NumFieldAbsValCond_2 → ∀ G G', Lift G G' →
  CardAbs.ColumnAxioms G → NumFieldQuotOfSizeCond G → SizedCharZeroCond G → EtaleCoordinatesCharZeroCond_2 G'
/-- 规定条件 EtaleCoordinatesPrimesCond G'。 -/ def LiftCond_43 : Prop := EtaleCoordinatesValCond → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → RationalAbc.ModularFormHeights.NumFieldPlaceCond → ModularFormHeights.LogCardCond_2 →
  ∀ G G₁ H G', LiftCond_17 G G₁ H G' → CardAbs.ColumnAxioms G → DerivationValCond G → (CharZeroCond_6 G fun _ => True) → EtaleCoordinatesCardCond G₁ H →
    EtaleCoordinatesPrimesCond G'
/-- 规定条件 NumFieldMatrixCond_33 G'。 -/ def LiftCond_116 : Prop := NumFieldFinitePlaceCond_4 → AbsValMatrixCond_2 → ∀ G G', Lift G G' → NumFieldMatrixCond_33 G'
/-- 规定条件 LamStmt G'。 -/ def AbcTower : Prop := EtaleCoordinatesValCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → DerivationValCond G → EtaleCoordinatesCharZeroCond_2 G →
  EtaleCoordinatesCharZeroCond_3 G → EtaleCoordinatesPrimesCond G → NumFieldMatrixCond_33 G → LamStmt G'
/-- 规定条件 MvPolyCardCond_13 G'。 -/ def LiftCond_66 : Prop := EtaleCoordinatesValCond → EtaleCoordinatesCond_7 → NumFieldMinpolyCond → ArithRelativeFormCond_2 → ∀ G G₁ H G', LiftCond_17 G G₁ H G' →
  CardAbs.ColumnAxioms G → MvPolyCardCond_9 G → EtaleCoordinatesCharZeroCond G → LamStmt G → EtaleCoordinatesCardCond G₁ H → MvPolyCardCond_13 G'
/-- 规定条件 MvPolyCardCond_7 G' G'。 -/ def LiftCond_115 : Prop := CharZeroH.NumFieldInfinitePlaceCond_2 → ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → MvPolyCardCond_9 G → MvPolyCardCond_13 G →
  MvPolyCardCond_7 G' G'
/-- 规定条件 MvPolyCardCond_24 G'。 -/ def LiftCond_105 : Prop := ∀ G G', Lift G G' → NumFieldQuotOfSizeCond G → MvPolyCardCond_7 G G → MvPolyCardCond_24 G'
/-- 规定条件 NumFieldFinrankCond_79 G' G'。 -/ def LiftDualCondCond_5 : Prop := ∀ G G', Lift G G' → MvPolyCardCond_24 G → NumFieldFinrankCond_79 G' G'
/-- 规定条件 PairCardCond_2 G'。 -/ def LiftDualCondCond_6 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamGenCond_2 G → MvPolyCardCond_7 G G →
  PairCardCond_2 G'
/-- 规定条件 PairMvPolyCond_4 G'。 -/ def LiftDualCondCond_4 : Prop := MatrixLinearIndependentCondition.NumFieldFinitePlaceCond_3 → MatrixLinearIndependentCondition.PairNumFieldCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  FamGenCond G → PairQuotOfSizeCond G → PairCardCond_2 G → PairMvPolyCond_4 G'
/-- 规定条件 PairMvPolyCond G G。 -/ def DualCondCond_5 : Prop := DualCond_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3 → ∀ G, PairMvPolyCond_4 G → PairMvPolyCond G G
end Arithmetic.V.EffectiveLogDerivatives.mvMat
end
end

/- P.M12374 -/
section
namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveForm.HeightBounds TopologicalSpaceENNRealCond HtTransferA ModularFormHeights IteratedDerivatives mvMat
variable {G : ℕ → ℕ}
/-- 规定 CardAbs.ColumnAxioms G 等条件。 -/ def SectionsConesFramesSeparatesData (G : ℕ → ℕ) : Prop := CardAbs.ColumnAxioms G ∧ CardAbs.MatrixMvPolyCond_2 G ∧ NumFieldQuotOfSizeCond G ∧ MvPolyCardCond_9 G ∧ SizedCardCond G ∧
  SizedCharZeroCond G ∧ FamAlgOfSizeCond G ∧ FamGenCond G ∧ FamGenCond_2 G ∧ PairQuotOfSizeCond G
/-- 规定条件 SectionsConesFramesSeparatesData G'。 -/ def CardCondCond_18 : Prop := ∀ G G', ClosedCondDimCond 4 G G' → CardCond_16 G → SectionsConesFramesSeparatesData G'
/-- 规定 SectionsConesFramesSeparatesData G 等条件。 -/ def LocAux (G : ℕ → ℕ) : Prop := SectionsConesFramesSeparatesData G ∧ DerivationValCond G ∧ EtaleCoordinatesCardCond_3 G ∧ EtaleCoordinatesCardCond_4 G ∧ EtaleCoordinatesDerivationCond G ∧
  EtaleCoordinatesPrimesCond_4 G ∧ EtaleCoordinatesDerivationCond_10 G ∧ EtaleCoordinatesPrimesCond_8 G ∧ EtaleCoordinatesPrimesCond_5 G ∧ SubmodCond_12 G ∧
  DerivationLamCond G ∧ DerivationCond_2 G ∧ EtaleCoordinatesCharZeroCond G ∧ EtaleCoordinatesCharZeroCond_2 G ∧ EtaleCoordinatesCharZeroCond_3 G ∧ NumFieldMatrixCond_33 G
/-- 规定 MvPolyCardCond_7 G G 等条件。 -/ def ArithCond_20 (G : ℕ → ℕ) : Prop := MvPolyCardCond_7 G G ∧ NumFieldFinrankCond_79 G G ∧ PairMvPolyCond G G
/-- 汇集 dual、mulEq_31 等数据。 -/ structure DualDualCondExpansionData : Prop where
  dual : DualCond_2
  mulEq_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5
  ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3
  expansion : RationalAbc.ContinuousDifferentiableAtCond.CharZeroIntermediateFieldCond_6
  expansionAux_4 : RationalAbc.ContinuousDifferentiableAtCond.CharZeroInfinitePlaceCond
  idealNeZero : RationalAbc.ContinuousDifferentiableAtCond.FinitePlacePrimesCond
  maximalEqLog : RationalAbc.ModularFormHeights.NumFieldPlaceCond
  bracket : RationalAbc.CharZeroDerivationCond_3
  matrixCard : RationalAbc.CharZeroSubmodCond_3
  short : RationalAbc.PrimesMatrixCond_4
  wronskian : RationalAbc.IteratedDerivatives.CharZeroDerivationCond_8
  simple : SpaceAt.CharZeroValSubringCond_2
  mat15 : SpaceAt.ValSubringMultisetCond
  opTgt : SpaceAt.CharZeroIsAlgClosedCond_40
  closure : SpaceAt.CharZeroDerivationCond_2
  above : RationalAbc.mvMat.NumFieldFinitePlaceCond_4
  rankOne : RationalAbc.mvMat.AbsValMatrixCond_2
  compare : CharZeroH.NumFieldAbsValCond_2
  le : CharZeroH.NumFieldInfinitePlaceCond_2
  sum : MatrixLinearIndependentCondition.NumFieldFinitePlaceCond_3
  count : MatrixLinearIndependentCondition.PairNumFieldCond
  etale : MvPolySpecialisesCond
  tangent : ArithRelativeFormCond_2
/-- 汇集 mono、values 等数据。 -/ structure MonoValuesLiftExpansionData : Prop where
  mono : EtaleCoordinatesValCond
  values : FilterCondCond_2
  lift : CharZeroPointCond
  cut : CharZeroMvPolyCond_8
  chartA : DualCondLiftCond_3
  next : LiftCond_82
  kernel : LiftCond_12
  relative : LiftCond_6
  push : LiftCond_64
  hcardToFinset : LiftCond_25
  root : LiftCond_7
  minpoly : LiftCond_67
  isAlgAdjoin : LiftCond_106
  factor : LiftCond_75
  simple : LiftCond_123
  extend : LiftProCond_2
  transfer : LiftCond_30
  powMemO : AbsValUpdateCond
  residueNeEval : LiftCond_124
  expansion : LiftCond_90
  pivot : LiftCond_110
  normLeEval : LiftCond_104
  liftCond_22 : LiftCond_53
  expansionAux : LiftLifCond
  liftCond_4 : LiftCond_107
  intCoeff : LiftCond_54
  matrixCard : LiftBoundCondCond_3
  mvP4 : LiftBoundCondCond_2
  level : LogCardCond_2
  dichotomy : LiftBoundCondCond
  commuting : LiftProCond
  wronskian : LiftCond_117
  unifEqRoot : LiftCond_112
  liftCond_79 : LiftCond_122
  degree : LiftCond_99
  siegel : LiftCond_19
  liftCond_70 : LiftCond_111
  rangeNonunits : LiftCond_49
  leading : CharZeroPointCond_5
  order : LiftCond_102
  cardMembership : LiftCond_45
  mulEq_31 : LiftHeightTransferCond_3
  split : LiftHeightTransferCond_2
  gate : LiftHeightTransferCond_4
  quotient : LiftHeightTransferCond_5
  space : LiftCond_10
  tower : DualCondLiftCond
  expansionAux_2 : DualCondLiftCond_2
  sum : LiftCond_116
/-- 汇集 level、adjoin 等数据。 -/ structure LevelAdjoinHeightExpansionData : Prop where
  level : LiftCond_58
  adjoin : LiftCond_9
  schemeAux_4 : LiftCond_16
  height : BoundCondDerivationCond
  mono : DerivationCondLiftCond
  step : BoundCondCond
  intCoeff : LiftCondSubmodCond_2
  free : LiftCondSubmodCond
  lLeSr : ValCondJumpCond_2
  pole : LiftCond_43
  tower : AbcTower
  base : EtaleCoordinatesCond_7
  minpoly : NumFieldMinpolyCond
  liftCond_34 : LiftCond_66
  frames : LiftCond_115
  quot : LiftCond_105
  algMapIff : LiftDualCondCond_5
  field : LiftDualCondCond_6
  expansionAux_3 : LiftDualCondCond_4
  impArithGt : DualCondCond_5
/-- 证明条件 ChainValid (jump^[4] G) LocAux。 -/ theorem jumpLocal (k : DualDualCondExpansionData) (s : MonoValuesLiftExpansionData) (h₀ : ValH G) (polyAux_5 : ChainValid G^[99 ^ 0] SectionsConesFramesSeparatesData) :
    ChainValid (jump^[4] G) LocAux := by
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have h₃ := h₂.jump
  have injectiveIdentity := s.liftCond_22 k.maximalEqLog
  have wr := s.wronskian k.wronskian
  have va := h₀.liftAux_3 0 fun _ h => s.values _ _ h (polyAux_5.at h₀ 0).1 (polyAux_5.at h₀ 0).2.2.1
  have ch := h₀.liftAux_3 0 fun _ h => s.chartA k.dual s.lift k.etale _ _ h (polyAux_5.at h₀ 0).1
  have casesZero := h₀.liftAux_3 0 fun _ h => s.next s.cut _ _ h (polyAux_5.at h₀ 0).2.2.1
  have ke := h₀.liftAux_3 0 fun _ h => s.kernel _ _ h (polyAux_5.at h₀ 0).2.2.1
  have erA := h₀.liftAux_3 1 fun _ h => s.relative _ _ h (ke.at h₀ 1)
  have pu := h₀.liftAux_3 2 fun _ h => s.push k.mulEq_31 k.expansion _ _ h (polyAux_5.at h₀ 2).1 (va.at h₀ 2) (erA.at h₀ 2)
  have ce := h₀.liftAux_3 0 fun _ h => s.hcardToFinset _ _ h
  have toPAct := h₀.liftAux_3 0 fun _ h => s.root _ _ h (polyAux_5.at h₀ 0).1
  have mp := h₀.liftAux_3 0 fun _ h => s.minpoly _ _ h (polyAux_5.at h₀ 0).1
  have fa := h₀.liftAux_3 1 fun _ h => s.factor _ _ h (polyAux_5.at h₀ 1).1 (toPAct.at h₀ 1)
  have starEq_2 := h₀.liftAux_3 2 fun _ h => s.simple k.mulEq_31 _ _ h (polyAux_5.at h₀ 2).1 (ce.at h₀ 2) (toPAct.at h₀ 2) (fa.at h₀ 2)
  have wittVec6 := h₀.liftAux_3 0 fun _ h => s.transfer _ _ h (polyAux_5.at h₀ 0).1 (polyAux_5.at h₀ 0).2.2.2.2.2.2.1
  have idealSpan := h₀.liftAux_3 0 fun _ h => s.pivot _ _ h
  have optionLeft2 := h₀.liftAux_3 1 fun _ h => s.normLeEval _ _ h (idealSpan.at h₀ 1)
  have de := h₀.liftAux_3 0 fun _ h => s.expansionAux k.expansion _ _ h (polyAux_5.at h₀ 0).1 (polyAux_5.at h₀ 0).2.1
  have existsAnalyticAtMulPos := h₀.liftAux_3 1 fun _ h => s.liftCond_4 k.maximalEqLog k.expansion _ _ h (polyAux_5.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have valLtOne3 := h₀.liftAux_3 2 fun _ h =>
    s.intCoeff k.expansion k.ext injectiveIdentity _ _ h (polyAux_5.at h₀ 2).1 (de.at h₀ 2) (existsAnalyticAtMulPos.at h₀ 2) (optionLeft2.at h₀ 2).2.2
  have cs := h₀.liftAux_3 1 fun _ h => s.matrixCard k.expansion k.bracket k.matrixCard _ _ h (polyAux_5.at h₀ 1).1 (de.at h₀ 1)
  have cg := h₀.liftAux_3 2 fun _ h => s.mvP4 k.maximalEqLog injectiveIdentity k.bracket _ _ h (polyAux_5.at h₀ 2).1 (va.at h₀ 2) (de.at h₀ 2)
    (existsAnalyticAtMulPos.at h₀ 2) (optionLeft2.at h₀ 2).1 (optionLeft2.at h₀ 2).2.1
  have detMatrix := h₀.liftAux_3 2 fun _ h => s.dichotomy k.maximalEqLog k.short _ _ h (polyAux_5.at h₀ 2).1 (de.at h₀ 2) (existsAnalyticAtMulPos.at h₀ 2)
  have cbA := h₀.liftAux_3 1 fun _ h => s.commuting k.expansion _ _ h (polyAux_5.at h₀ 1).1 (va.at h₀ 1) (de.at h₀ 1)
  have dg := h₀.liftAux_3 1 fun _ h => s.degree _ _ h (polyAux_5.at h₀ 1).1 (de.at h₀ 1)
  have ssAux := h₀.liftAux_3 2 fun _ h => s.siegel _ _ h (va.at h₀ 2) (de.at h₀ 2) (dg.at h₀ 2)
  have polyMvP3 := h₀.liftAux_3 2 fun _ h => s.liftCond_70 k.maximalEqLog injectiveIdentity _ _ h (existsAnalyticAtMulPos.at h₀ 2)
  have fd := h₀.liftAux_3 0 fun _ h => s.mulEq_31 k.mulEq_31 k.expansion _ _ h (polyAux_5.at h₀ 0).1
  have sd := h₀.liftAux_3 0 fun _ h => s.split k.expansion _ _ h (polyAux_5.at h₀ 0).1
  have sg := h₀.liftAux_3 3 fun _ h => s.gate s.mono k.dual k.expansionAux_4 k.idealNeZero _ _ h (polyAux_5.at h₀ 3).1 (va.at h₀ 3)
    (ce.at h₀ 3) (pu.at h₀ 3) (polyAux_5.at h₀ 3).2.2.2.2.1
  have mapMulMulNeZeroEq := h₀.liftAux_3 1 fun _ h => s.tower k.dual k.ext s.lift _ _ h (polyAux_5.at h₀ 1).1 (toPAct.at h₀ 1)
  have cf := h₀.liftAux_3 0 fun _ h =>
    s.expansionAux_2 k.dual k.ext k.compare _ _ h (polyAux_5.at h₀ 0).1 (polyAux_5.at h₀ 0).2.2.1 (polyAux_5.at h₀ 0).2.2.2.2.2.1
  have constantCoeffEqAdd := h₀.liftAux_3 0 fun _ h => s.sum k.above k.rankOne _ _ h
  have differentiableOnE := h₁.effectiveFormJump fun _ h => s.isAlgAdjoin k.simple k.mat15 k.opTgt _ _ h ((polyAux_5.next h₀).at h₁ 0).1
    ((toPAct.next h₀).at h₁ 0) ((mp.next h₀).at h₁ 0)
  have wo := h₀.effectiveFormJump fun _ h => s.unifEqRoot _ _ h (polyAux_5.at h₀ 0).1
  have i₁ := polyAux_5.next h₀
  have io := h₁.liftAux_3 0 fun _ h => s.liftCond_79 k.expansion wr _ _ h (i₁.at h₁ 0).1 (wo.at h₁ 0)
  have sr22 := h₁.liftAux_3 0 fun _ h => s.rangeNonunits k.maximalEqLog s.level _ _ h (i₁.at h₁ 0).1 ((va.next h₀).at h₁ 0)
    ((de.next h₀).at h₁ 0) ((existsAnalyticAtMulPos.next h₀).at h₁ 0) (wo.at h₁ 0)
  have rationalPointAlgNumbersMem := h₁.liftAux_3 1 fun _ h => s.order k.maximalEqLog s.leading _ _ h (i₁.at h₁ 1).1 ((va.next h₀).at h₁ 1)
    ((de.next h₀).at h₁ 1) ((existsAnalyticAtMulPos.next h₀).at h₁ 1) (wo.at h₁ 1) (sr22.at h₁ 1)
  have two : ∀ {P i}, ChainValid G^[99 ^ i] P → i ≤ 99 → ChainValid (jump (jump G))^[99 ^ 0] P := fun h hi => (h.next h₀ hi).next h₁
  have three : ∀ {P i}, ChainValid G^[99 ^ i] P → i ≤ 99 → ChainValid (jump (jump (jump G)))^[99 ^ 0] P :=
    fun h hi => (two h hi).next h₂
  have i₂ := i₁.next h₁
  have i₃ := i₂.next h₂
  have al := h₂.effectiveFormJump fun _ h => s.cardMembership wr _ _ h (i₂.at h₂ 0).1 ((two va (by norm_num)).at h₂ 0)
    ((two existsAnalyticAtMulPos (by norm_num)).at h₂ 0) ((wo.next h₁).at h₂ 0) ((two cbA (by norm_num)).at h₂ 0) ((io.next h₁).at h₂ 0)
    ((two ssAux (by norm_num)).at h₂ 0) ((two polyMvP3 (by norm_num)).at h₂ 0) ((rationalPointAlgNumbersMem.next h₁).at h₂ 0)
  have ex := h₂.effectiveFormJump fun _ h => s.extend _ _ h (differentiableOnE.at h₂ 0) ((two starEq_2 (by norm_num)).at h₂ 0)
  have le := h₂.liftAux_3 0 fun _ h => s.expansion k.ext k.closure s.powMemO _ _ h (i₂.at h₂ 0).1
    ((two ce (by norm_num)).at h₂ 0) (differentiableOnE.at h₂ 0) ((two wittVec6 (by norm_num)).at h₂ 0)
  have lp := h₃.liftAux_3 0 fun _ h => s.residueNeEval k.mulEq_31 k.ext k.closure s.powMemO _ _ h (i₃.at h₃ 0).1
    ((three ce (by norm_num)).at h₃ 0) (ex.at h₃ 0) ((three wittVec6 (by norm_num)).at h₃ 0)
  have lq := h₃.liftAux_3 1 fun _ h => s.quotient _ _ h (i₃.at h₃ 1).1 ((three va (by norm_num)).at h₃ 1)
    ((three de (by norm_num)).at h₃ 1) ((three existsAnalyticAtMulPos (by norm_num)).at h₃ 1) ((three fd (by norm_num)).at h₃ 1)
    ((three sd (by norm_num)).at h₃ 1) (lp.at h₃ 1)
  have leCiSupBddAboveRangeLe := h₃.liftAux_3 2 fun _ h => s.space s.mono k.maximalEqLog _ _ h ((three va (by norm_num)).at h₃ 2)
    ((three existsAnalyticAtMulPos (by norm_num)).at h₃ 2) ((three fd (by norm_num)).at h₃ 2) ((three sg (by norm_num)).at h₃ 2)
    (lq.at h₃ 2)
  intro G' hG
  have four : ∀ {P i}, ChainValid G^[99 ^ i] P → i ≤ 99 → P G' := fun h hi => ((three h hi).next h₃) _ hG
  exact ⟨four polyAux_5 (by norm_num), four va (by norm_num), four ch (by norm_num), four casesZero (by norm_num),
    four de (by norm_num), four existsAnalyticAtMulPos (by norm_num), four cs (by norm_num), four valLtOne3 (by norm_num), four cg (by norm_num),
    four detMatrix (by norm_num), (al.next h₃) _ hG, (leCiSupBddAboveRangeLe.next h₃) _ hG, four mapMulMulNeZeroEq (by norm_num), four cf (by norm_num),
    ((le.next h₂).next h₃) _ hG, four constantCoeffEqAdd (by norm_num)⟩
/-- 证明条件 EtaleCoordinatesCardCond。 -/ theorem jumpAux_9 (t : LevelAdjoinHeightExpansionData) (h : ValH G) (loc : ChainValid G LocAux) : EtaleCoordinatesCardCond (jump G) (jump^[3] G)^[99 ^ 0] :=
  have l := loc _ h.xLeJump
  t.adjoin _ (jump^[2] G) _ ⟨h.valuationCondEffectiveForm 2, fun _ => le_rfl⟩ (t.level _ _ ⟨h.jump, fun _ => le_rfl⟩ l.2.2.1 l.2.2.2.1)
/-- 证明条件 LiftCond_17。 -/ theorem jumpAux_2 (h : ValH G) (i : ℕ) {G' : ℕ → ℕ} (hG : ∀ b, (jump^[3] G)^[99 ^ (i + 1)] b ≤ G' b) :
    LiftCond_17 G (jump G) (jump^[3] G)^[99 ^ i] G' :=
  ⟨ClosedCondDimCond.lift (i := 0) ⟨h, fun _ => le_rfl⟩,
    fun b => (h.jumpLeRoot 1 2 b).trans ((h.valuationCondEffectiveForm 3).facBd2 (Nat.zero_le i) b), (h.valuationCondEffectiveForm 3).liftAux_6 i hG⟩
/-- 证明条件 ChainValid。 -/ theorem stepValCondGt (k : DualDualCondExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValH G) (loc : ChainValid G LocAux) :
    ChainValid (lLeSr G) fun G' => CharZeroCond_6 G' fun _ => True := by
  have step : ∀ {G}, ValH G → ChainValid G LocAux → EtaleCoordinatesPrimesCond_3 G (jump^[3] G)^[99 ^ 1] := fun h loc =>
    have ⟨⟨la, _, he, _⟩, va, _, _, de, existsAnalyticAtMulPos, cs, valLtOne3, cg, _⟩ := loc _ fun _ => le_rfl
    t.step s.mono (t.schemeAux_4 k.expansion k.ext) (t.height k.maximalEqLog) s.level _ _ _ _ (jumpAux_2 h 0 fun _ => le_rfl)
      la he va de existsAnalyticAtMulPos cs valLtOne3 cg (jumpAux_9 t h loc)
  have top : ∀ n b, (jump^[3] (jump^[4 * n] G))^[99 ^ (1 + 1)] b ≤ jump^[4 * n + 4] G b := fun n b => by
    rw [Nat.add_comm (4 * n), Function.iterate_add_apply]
    exact ((h.valuationCondEffectiveForm _).valuationCondEffectiveForm 3).powLeJump (by norm_num) b
  have up : ∀ n, ChainValid (jump^[4 * n] G) LocAux := fun n _ hG => loc _ fun b => by
    have := h.jumpLeRoot 0 (4 * n) b
    rw [Nat.zero_add] at this
    exact this.trans (hG b)
  have below : ∀ n, EtaleCoordinatesPrimesCond_6 (jump^[4 * n] G) n := fun n => by
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ hr => absurd hr (Nat.not_lt_zero _)
    | succ n ih =>
      obtain ⟨-, va, -, -, -, -, -, valLtOne3, -, detMatrix, al, leCiSupBddAboveRangeLe, -⟩ := up n _ fun _ => le_rfl
      exact t.intCoeff s.mono n _ _ _ _ (jumpAux_2 (h.valuationCondEffectiveForm _) 1 (top n)) va detMatrix (t.mono _ valLtOne3) al leCiSupBddAboveRangeLe
        (step (h.valuationCondEffectiveForm _) (up n)) ih
  refine (t.lLeSr s.mono G h).2.2 fun n => ?_
  obtain ⟨-, va, -, -, -, -, -, -, -, detMatrix, -⟩ := up n _ fun _ => le_rfl
  exact t.free s.mono k.expansion n _ _ _ _ (jumpAux_2 (h.valuationCondEffectiveForm _) 1 (top n)) va detMatrix (step (h.valuationCondEffectiveForm _) (up n)) (below n)
/-- 证明条件 ChainValid G^[99 ^ 0] P。 -/ theorem arithmeticAux_93 {P : (ℕ → ℕ) → Prop} (h : ChainValid G P) : ChainValid G^[99 ^ 0] P := h
/-- 证明条件 ChainValid (jump^[n] G) P。 -/ theorem jumpAux_4 {P : (ℕ → ℕ) → Prop} (hG : ValH G) (h : ChainValid G P) (n : ℕ) : ChainValid (jump^[n] G) P :=
  fun _ h' => h _ fun b => (Nat.zero_add n ▸ hG.jumpLeRoot 0 n b :).trans (h' b)
/-- 证明条件 LamStmt (jump^[3 + 1] G)。 -/ theorem jumpAux_11 (k : DualDualCondExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValH G) (loc : ChainValid G LocAux)
    (free : CharZeroCond_6 G fun _ => True) : LamStmt (jump^[3 + 1] G) := by
  have h₃ := h.valuationCondEffectiveForm 3
  have pole : EtaleCoordinatesPrimesCond (jump^[3] G)^[99 ^ (0 + 1)] :=
    t.pole s.mono k.ext k.maximalEqLog s.level _ _ _ _ (jumpAux_2 h 0 fun _ => le_rfl) (loc _ fun _ => le_rfl).1.1
      (loc _ fun _ => le_rfl).2.1 free (jumpAux_9 t h loc)
  obtain ⟨⟨la, -⟩, va, -, -, -, -, -, -, -, -, -, -, -, cf, le, constantCoeffEqAdd⟩ := (arithmeticAux_93 (jumpAux_4 h loc 3)).at h₃ (0 + 1)
  rw [Function.iterate_succ_apply']
  exact t.tower s.mono _ _ (h₃.liftAux_6 (0 + 1) (h₃.powLeJump (by norm_num))) la va cf le pole constantCoeffEqAdd
/-- 证明条件 MvPolyCardCond_13 (jump^[3 + 1] G)。 -/ theorem jumpAux_26 (k : DualDualCondExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValH G) (loc : ChainValid G LocAux)
    (tower : LamStmt G) : MvPolyCardCond_13 (jump^[3 + 1] G) := by
  obtain ⟨⟨la, -, -, ta, -⟩, -, -, -, -, -, -, -, -, -, -, -, mapMulMulNeZeroEq, -⟩ := loc _ fun _ => le_rfl
  rw [Function.iterate_succ_apply']
  exact t.liftCond_34 s.mono t.base t.minpoly k.tangent _ _ _ _ (jumpAux_2 h 0 ((h.valuationCondEffectiveForm 3).powLeJump (by norm_num)))
    la ta mapMulMulNeZeroEq tower (jumpAux_9 t h loc)
/-- 证明条件 ArithCond_20 (jump G)。 -/ theorem combineEstimates (k : DualDualCondExpansionData) (t : LevelAdjoinHeightExpansionData) (h : ValH G) (loc : ChainValid G LocAux) (fldNorm : MvPolyCardCond_13 G) :
    ArithCond_20 (jump G) := by
  have polyAux_5 : ChainValid G^[99 ^ 0] SectionsConesFramesSeparatesData := fun _ h' => (loc _ h').1
  have fr := h.liftAux_3 0 fun _ h' => t.frames k.le _ _ h' (polyAux_5.at h 0).2.2.1 (polyAux_5.at h 0).2.2.2.1 fldNorm
  have matrixAux_17 := h.liftAux_3 1 fun _ h' => t.quot _ _ h' (polyAux_5.at h 1).2.2.1 (fr.at h 1)
  have tm := h.liftAux_3 2 fun _ h' => t.algMapIff _ _ h' (matrixAux_17.at h 2)
  have rangeEq_3 := h.liftAux_3 1 fun _ h' => t.field _ _ h' (polyAux_5.at h 1).1 (polyAux_5.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have vandermondeEqProd := h.liftAux_3 2 fun _ h' => t.expansionAux_3 k.sum k.count _ _ h' (polyAux_5.at h 2).1 (polyAux_5.at h 2).2.2.2.2.2.2.2.1
    (polyAux_5.at h 2).2.2.2.2.2.2.2.2.2 (rangeEq_3.at h 2)
  exact ⟨fr _ (h.powLeJump (by norm_num)), tm _ (h.powLeJump (by norm_num)),
    t.impArithGt k.dual k.ext _ (vandermondeEqProd _ (h.powLeJump (by norm_num)))⟩
/-- 证明条件 ArithCond_20。 -/ theorem blockSizeAux_11 (k : DualDualCondExpansionData) (s : MonoValuesLiftExpansionData) (t : LevelAdjoinHeightExpansionData) (base : ValCondBaseBoundCond) (existsLift : CardCondCond_18)
    {B blockSize : ℕ → ℕ} (maxAux_9 : CardCond_5 B) (pass : BlockSizeCardCond blockSize) : ArithCond_20 (jumpBaseBound B blockSize) := by
  obtain ⟨h₀, hc⟩ := base B blockSize maxAux_9 pass
  have mulEqInr : ∀ {α : Type} (f : α → α) x, f^[8] x = f^[4] (f^[4] x) := fun _ _ => rfl
  have nine : ∀ {α : Type} (f : α → α) x, f^[9] x = f (f^[3 + 1] (f^[3 + 1] x)) := fun _ _ => rfl
  rw [jumpBaseBound, mulEqInr, nine]
  generalize baseBound B blockSize = G at h₀ hc
  have polyAux_5 : ChainValid (jump^[4] G) SectionsConesFramesSeparatesData := fun _ h => existsLift _ _ ⟨h₀, h⟩ hc
  have loc := jumpLocal k s (h₀.valuationCondEffectiveForm 4) (arithmeticAux_93 polyAux_5)
  have h₈ := (h₀.valuationCondEffectiveForm 4).valuationCondEffectiveForm 4
  obtain ⟨hC, hle, -⟩ := t.lLeSr s.mono _ h₈
  have free := stepValCondGt k s t h₈ loc _ fun _ => le_rfl
  replace loc : ChainValid (lLeSr (jump^[4] (jump^[4] G))) LocAux := fun _ h => loc _ fun b => (hle b).trans (h b)
  exact combineEstimates k t ((hC.valuationCondEffectiveForm _).valuationCondEffectiveForm _) (jumpAux_4 (hC.valuationCondEffectiveForm _) (jumpAux_4 hC loc _) _)
    (jumpAux_26 k s t (hC.valuationCondEffectiveForm _) (jumpAux_4 hC loc _) (jumpAux_11 k s t hC loc free))
end Arithmetic.V.EffectiveLogDerivatives
end

/- P.M80188 -/
section
namespace Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds TopologicalSpaceENNRealCond HtTransferA mvMat
/-- 汇集 existsLift、all 等数据。 -/ structure ExistsLiftAllPowGtLangData (G : ℕ → ℕ) : Prop where
  existsLift : SectionsConesFramesSeparatesData G
  all : ArithAllDegreesFormCond_8 G
  powGt_10 : MvPolyCardCond_26 G
  vojtaConstArith : PairCardCond G
  langAux_12 : ModelIdealCond_2 G
  product : MatFld.IdealMvPolyCond_22 G fun _ => True
  next : NumFieldCardCond_2 G
  intermediateFieldAdjoin_5 : Field.CharZeroMvPolyCond_17 G
  hXEqZero : MvPolyCardCond_12 G
  langAux_6 : MvPolyCardCond_20 G
  maximalEqLog : SystemLeadCond_4 G
  mvPolyAux_49 : SystemLeadCond G
  encardAux : Lang.NumFieldPolyCond G
  lang : Lang.PairAlgIndependentCond_4 G (atSum G)
/-- 规定 MvPolyCardCond_16 的适用条件。 -/ def ArithCond_69 (G : ℕ → ℕ) : Prop := ∀ d, IsWeightedHomogLogHeightTheory.MvPolyCardCond_16 d (fun n => G (n + d)) fun n => G (n + d)
/-- 汇集 weak、valuationCondIff 等数据。 -/ structure WeakLocalAdjoinLangData (G : ℕ → ℕ) : Prop where
  weak : ExistsLiftAllPowGtLangData G
  valuationCondIff : LocAux G
  adjoin : ValH G → ChainValid (jump^[2] G) (EtaleCoordinatesCardCond G)
  free : CharZeroCond_6 G fun _ => True
  pole : EtaleCoordinatesPrimesCond G
  tower : LamStmt G
  all : ArithCond_20 G
  powGt_10 : MvPolyCardCond_24 G
  vojtaConstArith : PairCardCond_2 G
  algebraicIndependentEq : ArithCond_69 G
  lang : Lang.PairAlgIndependentCond_5 G G
  hcardToFinset : CharZeroAlgIndependent G
  arithmeticAux_35 : PolyCardCond G
  coeToRingHomAux : FamAlgOfSizeCond_2 G
  transfer : FamValSubringCond G
  kernel : NumFieldMvPolyCond_40 G
  relative : NumFieldMvPolyCond_41 G
  push : EtaleCoordinatesAlgCond G
/-- 取值为 ack 13 (g + 5)。 -/ def ackAux (g : ℕ) : ℕ := ack 13 (g + 5)
/-- 用积定义 jumpAck。 -/ def jumpAck : ℕ → ℕ := jump^[10] fun b => ack (4 * b + 21) (b + 5)
/-- 规定条件 ArithCond_69 G'。 -/ def ValLiftCond : Prop := valAuxL.SystemOrderReductionHypotheses → ∀ G G', Lift G G' → MvPolyCardCond_24 G → SystemLeadCond_4 G →
  SystemLeadCond G → ArithCond_69 G'
/-- 规定 ValH ackAux 等条件。 -/ def ValCondAckCond : Prop := ValH ackAux ∧ Computable ackAux ∧ ChainValid ackAux ExistsLiftAllPowGtLangData
/-- 规定 ValH jumpAck 等条件。 -/ def ValCondJumpAckCond : Prop := ValH jumpAck ∧ Computable jumpAck ∧ ChainValid jumpAck WeakLocalAdjoinLangData
end Arithmetic.V.EffectiveLogDerivatives
end

/- P.M88090 -/
section
namespace Arithmetic.IsComplete
/-- 用导数定义 finrankBound_6。 -/ def finrankBound_6 : ℕ → ℕ := V.EffectiveForm.jump^[2] V.EffectiveLogDerivatives.jumpAck
/-- 用导数定义 ackAux。 -/ def ackAux : ℕ → ℕ := V.EffectiveForm.jump^[2] V.EffectiveLogDerivatives.ackAux
/-- 取值为 ⟨g.factorial, g.factorial_pos⟩。 -/ def factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end Arithmetic.IsComplete
noncomputable section
namespace Arithmetic.IsComplete
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
namespace Variety
variable {k : Type} [Field k] [NumberField k] (V : Variety k)
/-- 将 injective 作为可推断的实例。 -/ instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective
/-- 汇集 U、t 等数据。 -/ structure Atlas (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  coordinates : ∀ i, IdealMvPolyAevalEqZeroLinear (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  generates : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)
variable {V} {q s : ℕ}
/-- 取值为 𝒜.t 0 ∘ 𝒜.base。 -/ def Atlas.τ (𝒜 : V.Atlas q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base
/-- 规定 q + s ≤ g 等条件。 -/ def Atlas.CardAbs (𝒜 : V.Atlas q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, AlgOfSize g 𝒜.τ (𝒜.t i j)
/-- 规定 EqnCond_3 的适用条件。 -/ def Atlas.GroundMvPolyMonicDownData (𝒜 : V.Atlas q s) (g : ℕ) (D : V.Divisor) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.EqnCond_3 (𝒜.U i) f ∧ AlgOfSize g 𝒜.τ f
/-- 规定 P.pt ∈ (𝒜.U i).1 等条件。 -/ def Atlas.IsMaxSet (𝒜 : V.Atlas q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.PtA F) (w : PlaceA F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.valueAux (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.valueAux (𝒜.t i j)) ≤ B
/-- 规定 0 < m 等条件。 -/ def Divisor.AlgIndependentDimCond (A : V.Divisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.WittVectorMvPolyCond m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end Variety
/-- 规定所列情形至少成立一种。 -/ def NumFieldDimCond_4 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K A : V.Divisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardAbs g →
    K.RegAtEqnCond (φ • Variety.dim4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolyMonicDownData g K i (κ i)) →
    A.AlgIndependentDimCond m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolyMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g (finrank ℚ F)) (P.valueAux ∘ 𝒜.τ) ∨
    ∀ (c : PlaceA F → Fin (q + 1)) (T : Finset (PlaceA F)) (D : T → V.Divisor) (h : T → V.K),
      (∀ w, 𝒜.IsMaxSet P w (c w)) → (∀ w, (D w).IsClosedPresheafCond ∧ 𝒜.GroundMvPolyMonicDownData g (D w) (c w) (h w)) →
      (∑ᶠ w : PlaceA F, -Real.log (w.norm (P.valueAux (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.valueAux (h w))) - w.1.logNorm) ≤
        1 / (g + 1) * (∑ᶠ w : PlaceA F, -Real.log (w.norm (P.valueAux (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)
variable (G : ℕ → ℕ)
/-- 规定 NumFieldDimCond_4 的适用条件。 -/ def NumFieldPointCond_2 : Prop := NumFieldDimCond_4 (atSum G) fun g d L => L + G (g + d)
/-- 规定 NumFieldDimCond_4 的适用条件。 -/ def NumFieldPointCond_5 : Prop := NumFieldDimCond_4 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
/-- 规定所列情形至少成立一种。 -/ def NumFieldPointCond : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s), 𝒜.CardAbs g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (G g) (P.valueAux ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.IsMaxSet P w i → ∀ j, w.norm (P.valueAux (𝒜.t i j)) ≤ w.bound (factorial (G g))
/-- 规定所列各项维数条件。 -/ def ExplicitInequalities : Prop := (Computable finrankBound_6 ∧ NumFieldPointCond_2 finrankBound_6) ∧
  Computable ackAux ∧ NumFieldPointCond_5 ackAux ∧ NumFieldPointCond ackAux
end Arithmetic.IsComplete
end
end

/- P.M77341 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.IsComplete
/-- 用幂塔定义 fiveExponentials。 -/ def fiveExponentials (b : ℕ) : ℕ := AbcStatement.tower 5 (10 ^ 16 * (b + 1) ^ 5)
/-- 规定 NumFieldPointCond_2 的适用条件。 -/ def ArithCond_137 : Prop := NumFieldPointCond_2 fiveExponentials ∧ NumFieldPointCond fiveExponentials
end Arithmetic.V.SharpForm
end

/- P.M72557 -/
section
noncomputable section
namespace Arithmetic.IsComplete
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HtTransferA Arithmetic.V.SchemeSetting Variety
/-- 规定所列各项对数高度条件。 -/ def NumFieldPlaceCond : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : PlaceA F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : PlaceA F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.logNorm ∧
    (w.bound N ≠ 1 → w.logNorm ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : PlaceA F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : PlaceA F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : PlaceA F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : PlaceA F, Real.log (⨆ i, w.norm (x i))
open Classical in
/-- 区分条件成立与否，分段定义 normNormFinrank。 -/ def normNormFinrank {F ι : Type} [Field F] [NumberField F] (w : PlaceA F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.logNorm else 0
/-- 要求存在满足所列约束的 u。 -/ def KaehlerDifferentialCond_2 {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (evalEqPoly : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, ArithCond_2 O t →
  ∃ u : Fin n → K, (∀ i, AlgOfSize g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => evalEqPoly j (u i) / u i).det)
/-- 规定所列情形至少成立一种。 -/ def PairNumFieldCond_3 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  AlgIndependentAlgOfSize g P T → HeightBounds.ArithEffectiveFormCond P T → ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F),
    AlgOfSizeCond (e g (finrank ℚ F)) (P.x ∘ T) z → Exceptional (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : PlaceA F → ℝ, ℓ.support.Finite → (∀ w : PlaceA F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧
      P.matrixDet u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) +
        Real.log (w.bound (factorial g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)
variable (G : ℕ → ℕ)
/-- 规定 PairNumFieldCond_3 的适用条件。 -/ def ArithCond_139 : Prop := PairNumFieldCond_3 (atSum G) fun g d L => L + G (g + d)
/-- 规定 PairNumFieldCond_3 的适用条件。 -/ def ArithCond_187 : Prop := PairNumFieldCond_3 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
/-- 要求存在满足所列不等式的 j。 -/ def NumFieldGermCond : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.FamA g a → E.FamA g b → (∀ O : ValuationSubring E.K, ArithCond_2 O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PtA E.K F) (w : PlaceA F), AlgOfSizeCond (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (factorial g)) → ∃ j, 1 ≤ w.bound (factorial (G g)) * w.norm (z.val (b j))
/-- 要求存在满足所列约束的 u。 -/ def NumFieldGermCond_4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  AlgIndependentAlgOfSize g P T → HeightBounds.ArithEffectiveFormCond P T → s ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → AlgOfSize g (P.x ∘ T) b →
  KaehlerDifferentialCond_2 g (P.x ∘ T) P.evalEqPoly t b → ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F) (w : PlaceA F),
    AlgOfSizeCond (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧ P.matrixDet u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.matrixDet u))) + Real.log (w.bound (factorial (G g)))
/-- 要求存在满足所列约束的 u。 -/ def PairAlgOfSizeCond : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  AlgIndependentAlgOfSize g P T → HeightBounds.ArithEffectiveFormCond P T → s ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → AlgOfSize g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, ArithCond_2 O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * arithmeticEqMvPoly P.evalEqPoly (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F) (w : PlaceA F),
    AlgOfSizeCond (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize (G g) (P.x ∘ T) (u i)) ∧ P.matrixDet u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + Real.log (w.bound (factorial (G g)))
/-- 规定所列情形至少成立一种。 -/ def NumFieldGermCond_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), AlgIndependentAlgOfSize g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, AlgOfSize g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ AlgOfSize g (P.x ∘ T) (a i)) →
  (∀ l, AlgOfSize g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), ArithCond_2 O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), AlgOfSizeCond (G g) (P.x ∘ T) z →
    Exceptional (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : PlaceA F → Fin q,
      (∀ (w : PlaceA F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (factorial g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : PlaceA F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)
/-- 要求存在 z 使 z.val = P.valueAux。 -/ def PrimeWittVectorCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PtA F), P.pt ∈ (𝒜.U 0).1 → ∃ z : PtA V.K F,
    z.val = P.valueAux ∧ ∀ g, 𝒜.CardAbs g → Exceptional (G g) (P.valueAux ∘ 𝒜.τ) ∨ AlgOfSizeCond g 𝒜.τ z
/-- 规定 KaehlerDifferentialCond_2 的适用条件。 -/ def NumFieldBasisCond_9 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (evalEqPoly : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.Divisor) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.CardAbs g →
  (∀ a b, evalEqPoly b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.RegAtEqnCond (φ • dim4 𝒜.τ) →
  K.EqnCond_3 (𝒜.U i) κ → D.IsClosedPresheafCond → 𝒜.GroundMvPolyMonicDownData g D i h → KaehlerDifferentialCond_2 (G g) 𝒜.τ evalEqPoly (𝒜.t i) (κ / φ * h)
/-- 规定所列各项导子条件。 -/ def NumFieldDimCond : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, AlgOfSize g τ f) ∧
    ∃ evalEqPoly : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, evalEqPoly b (τ a) = if a = b then 1 else 0
/-- 规定条件 NumFieldGermCond G'。 -/ def LangCond_2 : Prop := NumFieldPlaceCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → FamValSubringCond G → NumFieldGermCond G'
/-- 规定关于高度的条件。 -/ def LiftLangCondCond : Prop := NumFieldPlaceCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → CharZeroAlgIndependent G →
  (mvMat.PairCardCond_2 G → ArithCond_139 G') ∧ (HeightBounds.PairCardCond G → ArithCond_187 G')
/-- 规定条件 NumFieldGermCond_4 G'。 -/ def LangCond_3 : Prop := NumFieldPlaceCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → CharZeroAlgIndependent G → NumFieldGermCond G → NumFieldGermCond_4 G'
/-- 规定条件 PairAlgOfSizeCond G'。 -/ def LiftLangCond_3 : Prop := NumFieldPlaceCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → NumFieldGermCond G → PairAlgOfSizeCond G'
/-- 规定条件 NumFieldGermCond_2 G'。 -/ def LangErrCond : Prop := NumFieldPlaceCond → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → NumFieldGermCond G → Lang.PairAlgIndependentCond_2 G →
  NumFieldGermCond_2 G'
/-- 规定条件 PrimeWittVectorCond G'。 -/ def LiftCond_184 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → PrimeWittVectorCond G'
/-- 规定条件 NumFieldBasisCond_9 G'。 -/ def LiftCond_21 : Prop := NumFieldAffineOpensCond_3 → RankDimCond → NumFieldCharZeroCond →
  ∀ G G', ClosedCondDimCond 1 G G' → CardAbs.ColumnAxioms G → NumFieldBasisCond_9 G'
/-- 规定条件 NumFieldDimCond。 -/ def LiftCond_24 : Prop := RankDimCond → NumFieldCharZeroCond_9 → DerivationCharZeroTheory.CharZeroIntermediateFieldCond_5 → NumFieldDimCond
/-- 规定条件 NumFieldPointCond G'。 -/ def TowerCondArithCond : Prop := NumFieldPlaceCond → ValSubringAlgebraMapCond_7 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → NumFieldGermCond G →
  PrimeWittVectorCond G → NumFieldPointCond G'
/-- 规定关于 LiftCond_4 的条件。 -/ def LiftCond_4 : Prop := NumFieldPlaceCond → NumFieldDimCond → RankDimCond → NumFieldCharZeroCond → NumFieldAffineOpensCond_2 →
  ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → PrimeWittVectorCond G → NumFieldPointCond G → NumFieldBasisCond_9 G → NumFieldGermCond_4 G →
    PairAlgOfSizeCond G → NumFieldGermCond_2 G →
      (ArithCond_139 G → NumFieldPointCond_2 G') ∧ (ArithCond_187 G → NumFieldPointCond_5 G')
end Arithmetic.IsComplete
end
end

/- P.M02668 -/
section
noncomputable section
namespace Arithmetic.IsComplete.LangErrCond
open NumberField Module Height
/-- 证明所列各项对数高度条件。 -/ theorem logHeightLePlace (hl : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] {n q m : ℕ}
    (σ : Fin (n + 1) → F) (β : Fin q → F) (c : PlaceA F → Fin q) (N : ℕ+) (hσ : σ 0 ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hb : ∀ (w : PlaceA F) l, w.norm (σ l * β (c w) ^ m) ≤ w.bound N) :
    logHeight σ ≤ m * (∑ᶠ w : PlaceA F, -Real.log (w.norm (β (c w)))) + 2 * finrank ℚ F * Real.log (N : ℕ) ∧
      -(2 * finrank ℚ F * Real.log (N : ℕ)) ≤ m * ∑ᶠ w : PlaceA F, -Real.log (w.norm (β (c w))) := by
  obtain ⟨hmul, -, hprodA, hsum, hRkE⟩ := hl F
  have hpos : ∀ (w : PlaceA F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hmul w x x).2.2.1 fun h => hx (((hmul w x x).2.2.2.1).1 h.symm)
  have honeA : ∀ w : PlaceA F, w.norm 1 = 1 := by
    intro w
    have h := (hmul w 1 1).1
    rw [mul_one] at h
    have h0 := (hpos w 1 one_ne_zero).ne'
    exact mul_left_cancel₀ h0 (by rw [mul_one, ← h])
  have hpowA : ∀ (w : PlaceA F) (x : F) (k : ℕ), w.norm (x ^ k) = w.norm x ^ k := by
    intro w x k
    induction k with
    | zero => simp [honeA]
    | succ k ih => rw [pow_succ, (hmul w _ _).1, ih, pow_succ]
  have hb' : ∀ (w : PlaceA F) l, w.norm (σ l) * w.norm (β (c w)) ^ m ≤ w.bound N := fun w l => by
    simpa [(hmul w _ _).1, hpowA] using hb w l
  have hfin : ∀ x : F, x ≠ 0 → (fun w : PlaceA F => Real.log (w.norm x)).support.Finite := fun x hx =>
    (hprodA x hx).1.subset fun w hw h => hw (by simp [h])
  have hL : (fun w : PlaceA F => Real.log (w.norm (β (c w)))).support.Finite :=
    (Set.finite_iUnion fun i => hfin (β i) (hβ i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, hw⟩
  have hLogLeL : (fun w : PlaceA F => (m : ℝ) * -Real.log (w.norm (β (c w)))).support.Finite :=
    hL.subset fun w hw h => hw (by simp only at h; simp [h])
  have inlInr : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB : (fun w : PlaceA F => Real.log (w.bound N)).support.Finite :=
    (hprodA _ inlInr).1.subset fun w hw h => hw (by
      simp [PlaceA.bound, h])
  have hlowAux : ∀ w : PlaceA F, Real.log (w.norm (σ 0)) + m * Real.log (w.norm (β (c w))) ≤ Real.log (w.bound N) := by
    intro w
    have h0 := hpos w _ hσ
    have h1 := pow_pos (hpos w _ (hβ (c w))) m
    rw [← Real.log_pow, ← Real.log_mul h0.ne' h1.ne']
    exact Real.log_le_log (mul_pos h0 h1) (hb' w 0)
  have hLLeM : (fun w : PlaceA F => (m : ℝ) * Real.log (w.norm (β (c w)))).support.Finite :=
    hL.subset fun w hw h => hw (by simp only at h; simp [h])
  have hFinsumLeFinsumEq := finsum_le_finsum (((hfin _ hσ).union hLLeM).subset (Function.support_add _ _)) hB hlowAux
  rw [finsum_add_distrib (hfin _ hσ) hLLeM, (hprodA _ hσ).2, hsum, ← mul_finsum] at hFinsumLeFinsumEq
  have hsup : ∀ w : PlaceA F, 0 < ⨆ l, w.norm (σ l) := fun w =>
    lt_of_lt_of_le (hpos w _ hσ) (le_ciSup (Set.finite_range fun l => w.norm (σ l)).bddAbove 0)
  have hupAux : ∀ w : PlaceA F,
      Real.log (⨆ l, w.norm (σ l)) ≤ Real.log (w.bound N) + m * -Real.log (w.norm (β (c w))) := by
    intro w
    have h1 := pow_pos (hpos w _ (hβ (c w))) m
    have hle : (⨆ l, w.norm (σ l)) ≤ w.bound N / w.norm (β (c w)) ^ m :=
      ciSup_le fun l => (le_div_iff₀ h1).2 (hb' w l)
    have hB0 : 0 < w.bound N := lt_of_lt_of_le (mul_pos (hpos w _ hσ) h1) (hb' w 0)
    calc Real.log (⨆ l, w.norm (σ l)) ≤ Real.log (w.bound N / w.norm (β (c w)) ^ m) :=
          Real.log_le_log (hsup w) hle
      _ = _ := by rw [Real.log_div hB0.ne' h1.ne', Real.log_pow]; ring
  have hS : (fun w : PlaceA F => Real.log (⨆ l, w.norm (σ l))).support.Finite := by
    refine (Set.Finite.biUnion (Set.toFinite {l | σ l ≠ 0}) fun l hl => (hprodA _ hl).1).subset ?_
    intro w hw
    by_contra h
    simp only [Set.mem_iUnion, not_exists] at h
    replace h : ∀ l, σ l ≠ 0 → w.norm (σ l) = 1 := fun l hl => not_not.1 (h l hl)
    have h1 : ∀ l, w.norm (σ l) ≤ 1 := fun l => by
      by_cases hl : σ l = 0
      · rw [(hmul w (σ l) 1).2.2.2.1.2 hl]; exact zero_le_one
      · exact (h l hl).le
    have : (⨆ l, w.norm (σ l)) = 1 :=
      le_antisymm (ciSup_le h1) ((h 0 hσ).symm.le.trans (le_ciSup (Set.finite_range fun l => w.norm (σ l)).bddAbove 0))
    exact hw (by simp [this])
  have hFinsumLeFinsumEq_2 := finsum_le_finsum hS ((hB.union hLogLeL).subset (Function.support_add _ _)) hupAux
  rw [finsum_add_distrib hB hLogLeL, hsum, ← mul_finsum] at hFinsumLeFinsumEq_2
  rw [hRkE (Fin (n + 1)) σ fun h => hσ (congrFun h 0), finsum_neg_distrib]
  constructor
  · rw [finsum_neg_distrib] at hFinsumLeFinsumEq_2
    linarith
  · linarith
end Arithmetic.IsComplete.LangErrCond
end
end

end
