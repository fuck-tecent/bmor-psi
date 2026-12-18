import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent3
import Conjectures.Goldbach.AlreadSumProduct.SizedDerivations
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds2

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

/-! 比较函数芽的深度与表示所需的规模。按导子个数下降，估计导数矩阵的行空间。通过超滤子极限构造局部标架。 -/

/- P.M50038 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.RationalAbc Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond
/-- 汇集 maximalEqLog、short 等数据。 -/ structure DualDualCondExpansionData : Prop where
  maximalEqLog : ModularFormHeights.NumFieldPlaceCond
  short : PrimesMatrixCond_4
  bracket : CharZeroDerivationCond_3
  matrixCard : CharZeroSubmodCond_3
  mulEq_31 : DualCond_2
  ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCond_3
  closure : SpaceAt.CharZeroDerivationCond_2
  lift : CharZeroPointCond
  cut : CharZeroMvPolyCond_8
  arithmeticAux : SubIffFam.MonotoneCondCond
  parameters : ∀ a, SubIffFam.CharZeroMvPolyCond_4 a (SubIffFam.arithmeticAux a)^[81]
  factor : ∀ a, SubIffFam.NumFieldMvPolyCond_21 a (SubIffFam.arithmeticAux a)^[81]
  smLeSum : One.NumFieldRelativeInequalityAt
/-- 汇集 vecMulDiagonalMulOneDiv、existsMaxImageUniv_2 等数据。 -/ structure ShortPrimesIteratesData : Prop where
  vecMulDiagonalMulOneDiv : PrimesMatrixCond_2
  existsMaxImageUniv_2 : CharZeroValSubringCond_7
  bGt_5 : MatrixCondSubmodCond_2
  hGHo : SubmodCondCond_34
  hboundCard : SubmodCondCond_37
  shortPrimes : LiftBoundCondCond
  evalReflect_2 : ArithDepthCond_2
  primesPadicValRat : PrimesPadicValRatCond
/-- 汇集 hcastMvPoly、sizedDim 等数据。 -/ structure SizedDimDimSizeHcardPointIterates : Prop where
  hcastMvPoly : DualCondCond_4
  sizedDim : DualCondCond_3
  basisMemSized : DualCondCond_6
  expBoundGerm : DualCondCond_7
  hcardDimBound : DualCondLiftCondCond_3
  linearIndependentIff_2 : LiftCountCond_3
  dimSize : DualCondLiftCondCond_2
  basisHBdef : DualCondLiftCondCond
  hcardPoint : DualCondLiftCondCond_4
  valDual_2 : LiftCond_9
  zeroLeLeRfl : GermSizeCond
  linearIndependentSizeDim : UnivDualCondCond
/-- 汇集 hyUnfoldInl、hcardAux 等数据。 -/ structure PushNotHcardLogOpenImmersionData : Prop where
  hyUnfoldInl : CharZeroValSubringCond_17
  hcardAux : CharZeroValSubringCond_18
  arithmeticCond_47 : ArithCond_143
  pushNotAux_15 : ArithCond_258
  isFractionRingInjective : IsDomainCardCond
  goodCardEqZero : GoodCardCond
  hcardLog : CardCondOpenImmersionCond
  rangePiFinset : CardCond_37
  openImmersionRestriction : OpenImmersionRestriction
  leadingTerm : CharZeroDerivationCond_5
  prodEq_37 : PolyPolyCond
  singleAux_13 : CardCondOpenImmersionCond_2
  mvPolyAeval_31 : ArithCond_292
  keyMvPoly_4 : CharZeroDerivationCond_10
  mvPolyOptionEquivLeft_2 : ArithCond_314
  hcardAddBound : ArithCond_56
  charZeroAlgClosure : CharZeroPointCond_6
  hfindHbasisHbasisUnfold : ArithCond_128
/-- 汇集 matrixAux_633、hGGHcard_3 等数据。 -/ structure MatrixHGGHcardGermCondData : Prop where
  matrixAux_633 : MatrixLinearIndependentCond_3
  hGGHcard_3 : GermCond
  germCond_5 : GermCond_4
  iteratesAux : SubmodCondCond_35
  iteratesAux_4 : SubmodCondCond_32
  iteratesAux_2 : SubmodCondCond_38
  iteratesAux_5 : SubmodCondCond_42
  iteratesAux_6 : SubmodCondCond_40
  iteratesAux_3 : SubmodCondCond_39
  matrixDet_15 : GermCond_2
/-- 汇集 liftCond_23、hbasisInrDsimp 等数据。 -/ structure LiftCondUnfoldABoundLiftData : Prop where
  liftCond_23 : LiftCond_16
  hbasisInrDsimp : ArithCond_122
  ballHu : MatrixCondCond_14
  hbasisApplyHlength : LiftBoundCondCond_2
  keyMatrix_4 : MatrixCondCond_13
  uniformPointsHlength : MatrixCondCond_5
  unfoldABound : LogFinInfCond
  liftCond_47 : LiftCond_10
  absurdNotLtZero : DerivationCondSubmod
  arithmeticAux_160 : SubmodCondCond_41
/-- 汇集 ball、etale 等数据。 -/ structure BallEtaleSizedIteratesData : Prop where
  ball : PrimesMatrixCond_2
  etale : CharZeroMvPolyCond_47
  sized : CharZeroIsTranscendenceBasis
  reg : CharZeroGermCond
  linear : PrimeCharPCond_4
  dependent : InrInlCarrier
  equation : CharZeroIsTranscendenceBasis_3
  bound : CharZeroGermCond_7
  above : CharZeroGermCond_4
  adjoin : EtaleCoordinatesCardCond
  extension : GermSizeCond
  lift : CharZeroGermCond_3
  mult : LogFinInfCond
  basis : GermFinInfCond
/-- 证明条件 BallEtaleSizedIteratesData。 -/ theorem denNum (k : DualDualCondExpansionData) (l : ShortPrimesIteratesData) (g : SizedDimDimSizeHcardPointIterates) (s : PushNotHcardLogOpenImmersionData) (o : MatrixHGGHcardGermCondData)
    (c : LiftCondUnfoldABoundLiftData) : BallEtaleSizedIteratesData :=
  have mvP4 := l.bGt_5 k.maximalEqLog
  have add := l.hGHo k.maximalEqLog l.vecMulDiagonalMulOneDiv
  have dichotomy := l.shortPrimes k.maximalEqLog k.short l.vecMulDiagonalMulOneDiv l.existsMaxImageUniv_2
  have etale := g.hcastMvPoly k.arithmeticAux k.parameters
  have sized := g.sizedDim k.mulEq_31 k.ext etale
  have reg := g.basisMemSized k.ext sized
  have linear := g.expBoundGerm reg
  have dual := g.hcardDimBound reg linear
  have dependent := g.linearIndependentIff_2 k.mulEq_31 sized reg
  have equation := g.dimSize k.arithmeticAux k.factor sized
  have above := g.hcardPoint k.lift k.mulEq_31 k.ext etale
  have adjoin := g.valDual_2 k.cut reg above
  have gate := g.linearIndependentSizeDim k.smLeSum mvP4 reg linear dependent
  have roots := s.mvPolyAeval_31 s.hyUnfoldInl s.hcardAux s.prodEq_37 (s.singleAux_13 s.hyUnfoldInl
    (s.arithmeticCond_47 s.hyUnfoldInl) (s.hcardLog s.isFractionRingInjective s.goodCardEqZero) s.rangePiFinset s.openImmersionRestriction
    s.leadingTerm) (s.pushNotAux_15 s.hyUnfoldInl s.hcardAux)
  have lift := s.hfindHbasisHbasisUnfold k.closure l.existsMaxImageUniv_2 reg linear dual (g.basisHBdef equation) (s.hcardAddBound
    s.keyMvPoly_4 roots (s.mvPolyOptionEquivLeft_2 s.hyUnfoldInl roots)) s.charZeroAlgClosure
  have iterates := o.germCond_5 reg linear
  have hMatrixDetEq_7 := o.matrixDet_15 l.existsMaxImageUniv_2 reg linear dual (o.iteratesAux_3 dichotomy reg iterates
    (o.iteratesAux reg linear (o.hGGHcard_3 k.maximalEqLog l.existsMaxImageUniv_2 o.matrixAux_633) iterates)
    (o.iteratesAux_5 (o.iteratesAux_4 k.maximalEqLog l.vecMulDiagonalMulOneDiv) (o.iteratesAux_2 k.maximalEqLog))
    (o.iteratesAux_6 reg linear iterates))
  have isCartanSubalgebraAux := c.uniformPointsHlength k.maximalEqLog l.vecMulDiagonalMulOneDiv l.existsMaxImageUniv_2 mvP4 add (l.evalReflect_2 k.maximalEqLog l.vecMulDiagonalMulOneDiv)
    l.primesPadicValRat reg linear g.zeroLeLeRfl adjoin gate dual (c.liftCond_23 reg g.zeroLeLeRfl)
    (c.hbasisInrDsimp k.bracket k.matrixCard reg linear) (c.hbasisApplyHlength k.bracket k.maximalEqLog add
      (l.hboundCard k.maximalEqLog) reg linear (c.ballHu k.maximalEqLog l.vecMulDiagonalMulOneDiv)) (c.keyMatrix_4 reg dual)
  ⟨l.vecMulDiagonalMulOneDiv, etale, sized, reg, linear, dependent, equation, g.basisHBdef equation, above, adjoin, g.zeroLeLeRfl,
    lift, c.unfoldABound, c.arithmeticAux_160 mvP4 dichotomy reg c.unfoldABound isCartanSubalgebraAux (c.absurdNotLtZero mvP4 reg c.unfoldABound hMatrixDetEq_7
      (c.liftCond_47 k.maximalEqLog l.vecMulDiagonalMulOneDiv reg linear dual s.keyMvPoly_4 c.unfoldABound lift gate) isCartanSubalgebraAux)⟩
end Arithmetic.V.SharpForm
end

/- P.M73434 -/
section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
/-- 汇集 arithmeticAux_17、bounded 等数据。 -/ structure BddParametersOneExtensionData : Prop where
  arithmeticAux_17 : MonotoneCondCond
  bounded : MvPolyBddDegreeCond
  parameters : ∀ a, CharZeroMvPolyCond_4 a (arithmeticAux a)^[81]
  maximalEqLog : RationalAbc.mvMat.NumFieldFinitePlaceCond_4
  mvPIffEval : One.MatrixPrimeCond_2
  minpoly : EffectiveLogDerivatives.mvMat.NumFieldMinpolyCond
  infinitePlaceMult : CharZeroH.NumFieldInfinitePlaceCond_2
  quot : IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond
  tangent : IntermediateFieldSubmodMatrixData MvPolyCardCond_9
  root : IntermediateFieldSubmodMatrixData Lang.NumFieldPolyCond
/-- 汇集 maximalEqLog、dual 等数据。 -/ structure DualErrCondExtensionData : Prop where
  maximalEqLog : IsComplete.NumFieldPlaceCond
  dual : IsComplete.NumFieldDimCond
  errCond : ErrCond_5 → NumFieldBasisCond_10
/-- 汇集 complement、hcompHspan 等数据。 -/ structure ComplementOneCondOneCond : Prop where
  complement : NumFieldMvPolyCond_6
  hcompHspan : ArithCond_55
  numDen_6 : MvPolyBddDegreeCond_11
  equivOfBijective_5 : CharZeroGermCond_6
  oneCond : OneCond
  oneCond_2 : OneCond_2
  hcoordSizeDim : LangCondCond_2
  injectiveBasisHsurjInjective : LangCondCond
  langCond_11 : LangCond_17
  unfoldHJdef : LangCond_12
  subringLogMax : LangCond_10
  sqrtBound_22 : TowerCondCond_3
  dsimpFinrank : TowerCondCond_4
  logHcard : TowerCondTowerCond
  unfoldLeSelfPow : TowerCondTowerCond_2
/-- 汇集 hlengthErr、adjoinRange_3 等数据。 -/ structure HlengthErrErrCondAdjoinRange : Prop where
  hlengthErr : ErrCond_4
  adjoinRange_3 : LangCondCond_3
  hcardToFinset : CharZeroAlgIndependent
  langCond_9 : LangCond_18
  langCond_5 : LangCond_2
  langCond_6 : LangCond_14
  langCond_7 : LangCond_3
  placeNorm : LangErrCond
  arithmeticPointIff : NumFieldPointCond_3
  errCond_2 : ErrCond_5
  errCond_3 : ErrCond_2
  hsizeIndependent : TowerCondArithCond
  hbalancedTower : TowerCondArithCond_2
/-- 由 dsimpFinrank 推出 TowerCond_5。 -/ theorem towerCond_2 (t : BallEtaleSizedIteratesData) (k : BddParametersOneExtensionData) (s : ComplementOneCondOneCond) : TowerCond_5 :=
  s.dsimpFinrank
    (s.unfoldHJdef k.minpoly t.reg t.extension t.mult t.adjoin
      (s.langCond_11 k.bounded t.reg t.mult s.equivOfBijective_5
        (s.oneCond k.arithmeticAux_17 k.bounded k.parameters t.extension t.above)
        (s.injectiveBasisHsurjInjective t.reg t.extension t.mult s.numDen_6 s.equivOfBijective_5 t.lift t.basis
          (s.oneCond_2 k.maximalEqLog k.mvPIffEval t.ball))
        (s.hcoordSizeDim t.reg t.linear t.dependent)
        s.complement
        (s.hcompHspan k.maximalEqLog)))
    (s.subringLogMax k.arithmeticAux_17 k.bounded k.infinitePlaceMult k.quot k.tangent k.root) (s.sqrtBound_22 t.mult)
/-- 逐项验证 TowerCond 所需的条件。 -/ theorem rankFrames (t : BallEtaleSizedIteratesData) (k : BddParametersOneExtensionData) (s : ComplementOneCondOneCond) : TowerCond :=
  ⟨s.logHcard t.reg t.extension t.above t.dependent (towerCond_2 t k s), s.unfoldLeSelfPow k.bounded (towerCond_2 t k s)⟩
/-- 证明 ArithCond_32 ∧ ArithCond_137。 -/ theorem transferReg (t : BallEtaleSizedIteratesData) (k : BddParametersOneExtensionData) (k' : DualErrCondExtensionData) (s : HlengthErrErrCondAdjoinRange) (h : TowerCond_5) :
    ArithCond_32 ∧ ArithCond_137 :=
  have transfer := s.langCond_5 k'.maximalEqLog t.reg t.equation
  have chartA := s.langCond_6 k'.maximalEqLog t.reg transfer
  have errCond := k'.errCond s.errCond_2
  s.hbalancedTower
    (s.errCond_3 k'.maximalEqLog k'.dual t.reg s.arithmeticPointIff errCond (s.adjoinRange_3 t.reg t.dependent) s.hcardToFinset
      (s.langCond_9 t.reg t.linear) chartA (s.langCond_7 k'.maximalEqLog t.reg t.linear transfer)
      (s.placeNorm k'.maximalEqLog k.arithmeticAux_17 k.bounded k.root t.reg t.dependent transfer)
      (s.hlengthErr k'.maximalEqLog t.reg t.linear t.dependent))
    h (s.hsizeIndependent k'.maximalEqLog k'.dual s.arithmeticPointIff errCond chartA)
end Arithmetic.V.SharpForm
end

/- P.M47658 -/
section
namespace Arithmetic.V.SharpForm
open Finset
/-- 以 2 ^ n 作为左端的上界。 -/ private theorem univLePow_4 {n l : ℕ} (u : Fin n → ℕ) {m : Fin n} (hm : 0 < u m)
    (hml : u m < l) :
    2 * (univ.filter fun A : Finset (Fin n) => l ∣ ∑ i ∈ A, u i).card ≤ 2 ^ n := by
  classical
  set H := univ.filter fun A : Finset (Fin n) => l ∣ ∑ i ∈ A, u i with hH
  let f : Finset (Fin n) → Finset (Fin n) := fun A => if m ∈ A then A.erase m else insert m A
  have hsum : ∀ A, (∑ i ∈ A, u i = u m + ∑ i ∈ f A, u i) ∨
      (∑ i ∈ f A, u i = u m + ∑ i ∈ A, u i) := by
    intro A
    by_cases h : m ∈ A
    · left
      simp only [f, h, ↓reduceIte]
      exact (add_sum_erase A u h).symm
    · right
      simp only [f, h, ↓reduceIte]
      exact sum_insert h
  have hPrimeNatAbs : ¬ l ∣ u m := fun h => absurd (Nat.le_of_dvd hm h) (not_le.mpr hml)
  have hinv : ∀ A, f (f A) = A := by
    intro A
    by_cases h : m ∈ A
    · simp [f, h, insert_erase h]
    · simp [f, h, erase_insert h]
  have hcard : H.card ≤ (univ \ H).card := by
    refine card_le_card_of_injOn f (fun A hA => ?_) (fun A _ B _ h => ?_)
    · simp only [hH, mem_coe, mem_sdiff, mem_univ, mem_filter, true_and] at hA ⊢
      intro hfA
      rcases hsum A with h | h
      · rw [h] at hA
        exact hPrimeNatAbs ((Nat.dvd_add_left hfA).mp hA)
      · rw [h] at hfA
        exact hPrimeNatAbs ((Nat.dvd_add_left hA).mp hfA)
    · rw [← hinv A, ← hinv B, h]
  have h1 := card_univ_sdiff H
  have h2 := card_le_univ H
  rw [Fintype.card_finset, Fintype.card_fin] at h1 h2
  omega
/-- 以 (2 ^ n) ^ c 作为左端的上界。 -/ private theorem cardGt_19 {n l c : ℕ} (u : Fin n → ℕ) {m : Fin n} (hm : 0 < u m)
    (hml : u m < l) :
    2 ^ c * (univ.filter fun T : Fin c → Finset (Fin n) => ∀ j, l ∣ ∑ i ∈ T j, u i).card ≤
      (2 ^ n) ^ c := by
  classical
  have heq : (univ.filter fun T : Fin c → Finset (Fin n) => ∀ j, l ∣ ∑ i ∈ T j, u i) =
      Fintype.piFinset fun _ => univ.filter fun A : Finset (Fin n) => l ∣ ∑ i ∈ A, u i := by
    ext T
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  exact Nat.pow_le_pow_left (univLePow_4 u hm hml) c
/-- 用有限和定义 univFilter_54。 -/ private def univFilter_54 (n c : ℕ) (h : Fin n × Fin n → ℕ × (Fin n → ℕ)) :
    Finset (Fin c → Finset (Fin n)) :=
  univ.filter fun T => ∀ p, (∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1) →
    ∃ j, ¬ (h p).1 ∣ ∑ i ∈ T j, (h p).2 i
/-- 以 2 * (univFilter_54 n c h).card 作为基数的上界。 -/ private theorem univFilterBound_3 {n c : ℕ} (hc : 2 * (n * n) ≤ 2 ^ c)
    (h : Fin n × Fin n → ℕ × (Fin n → ℕ)) :
    Fintype.card (Fin c → Finset (Fin n)) ≤ 2 * (univFilter_54 n c h).card := by
  classical
  let suppLeLog : Fin n × Fin n → Finset (Fin c → Finset (Fin n)) := fun p =>
    if ∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1 then
      univ.filter fun T : Fin c → Finset (Fin n) => ∀ j, (h p).1 ∣ ∑ i ∈ T j, (h p).2 i
    else ∅
  have hUnivGtGood : ∀ p, 2 ^ c * (suppLeLog p).card ≤ (2 ^ n) ^ c := by
    intro p
    by_cases hvAux : ∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1
    · obtain ⟨m, hm, hml⟩ := hvAux
      simp only [suppLeLog, (⟨m, hm, hml⟩ : ∃ m, 0 < (h p).2 m ∧ (h p).2 m < (h p).1), ↓reduceIte]
      exact cardGt_19 _ hm hml
    · simp [suppLeLog, hvAux]
  have hcover : (univ : Finset (Fin c → Finset (Fin n))) ⊆ univFilter_54 n c h ∪ univ.biUnion suppLeLog := by
    intro T _
    by_cases hT : T ∈ univFilter_54 n c h
    · exact mem_union_left _ hT
    · apply mem_union_right
      simp only [univFilter_54, mem_filter, mem_univ, true_and, not_forall, not_exists,
        not_not] at hT
      obtain ⟨p, hvAux, hp⟩ := hT
      refine mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩
      simp only [suppLeLog, hvAux, ↓reduceIte, mem_filter, mem_univ, true_and]
      exact hp
  have hsum : 2 ^ c * (univ.biUnion suppLeLog).card ≤ n * n * (2 ^ n) ^ c := by
    calc 2 ^ c * (univ.biUnion suppLeLog).card ≤ 2 ^ c * ∑ p, (suppLeLog p).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p, 2 ^ c * (suppLeLog p).card := by rw [mul_sum]
      _ ≤ ∑ _p : Fin n × Fin n, (2 ^ n) ^ c := sum_le_sum fun p _ => hUnivGtGood p
      _ = n * n * (2 ^ n) ^ c := by simp [card_univ, Fintype.card_prod, Fintype.card_fin]
  have hα : Fintype.card (Fin c → Finset (Fin n)) = (2 ^ n) ^ c := by
    simp [Fintype.card_finset]
  have hle : Fintype.card (Fin c → Finset (Fin n)) ≤
      (univFilter_54 n c h).card + (univ.biUnion suppLeLog).card := by
    rw [← card_univ]
    exact (card_le_card hcover).trans (card_union_le _ _)
  have hExpBd9 : 2 * (univ.biUnion suppLeLog).card ≤ (2 ^ n) ^ c := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos c)
    calc 2 ^ c * (2 * (univ.biUnion suppLeLog).card) = 2 * (2 ^ c * (univ.biUnion suppLeLog).card) := by ring
      _ ≤ 2 * (n * n * (2 ^ n) ^ c) := Nat.mul_le_mul_left 2 hsum
      _ = 2 * (n * n) * (2 ^ n) ^ c := by ring
      _ ≤ 2 ^ c * (2 ^ n) ^ c := Nat.mul_le_mul_right _ hc
  omega
/-- 证明 2 * (n * n) ≤ 2 ^ (2 * Nat.log 2 n + 3)。 -/ private theorem mulLeLog_9 (n : ℕ) : 2 * (n * n) ≤ 2 ^ (2 * Nat.log 2 n + 3) := by
  have h : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  calc 2 * (n * n) ≤ 2 * (2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h)
    _ = 2 ^ (2 * Nat.log 2 n + 3) := by ring
/-- 以 2 ^ (n + 1) ^ 6 作为基数的上界。 -/ private theorem factorialLtPow_2 (n : ℕ) :
    Fintype.card (Fin n × Fin n → Fin (n.factorial + 2) × (Fin n → Fin (n.factorial + 2))) <
      2 ^ (n + 1) ^ 6 := by
  have hB : n.factorial + 2 ≤ 2 ^ (n * n + 2) := by
    have h1 : n.factorial ≤ 2 ^ (n * n) :=
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
    have h2 : 1 ≤ 2 ^ (n * n) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have hK : (n * n + 2) * ((n + 1) * (n * n)) < (n + 1) ^ 6 := by
    have h : (n + 1) ^ 6 = (n * n + 2) * ((n + 1) * (n * n)) +
        (n ^ 6 + 5 * n ^ 5 + 14 * n ^ 4 + 18 * n ^ 3 + 13 * n ^ 2 + 6 * n + 1) := by ring
    rw [h]
    exact Nat.lt_add_of_pos_right (by positivity)
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  calc ((n.factorial + 2) * (n.factorial + 2) ^ n) ^ (n * n)
        = (n.factorial + 2) ^ ((n + 1) * (n * n)) := by rw [← pow_succ', ← pow_mul]
    _ ≤ (2 ^ (n * n + 2)) ^ ((n + 1) * (n * n)) := Nat.pow_le_pow_left hB _
    _ = 2 ^ ((n * n + 2) * ((n + 1) * (n * n))) := (pow_mul _ _ _).symm
    _ < 2 ^ (n + 1) ^ 6 := Nat.pow_lt_pow_right (by norm_num) hK
/-- 选取 l 等，使所列约束同时成立。 -/ private theorem monicEqZero (arithmeticAllDegreesForm : IsDomainCardCond) {R : Type} [CommRing R] [IsDomain R]
    {n : ℕ} (M : Finset (Fin n)) (y z : Fin n → R) (hy : ∀ m ∈ M, y m ≠ 0)
    (hz : ∀ m ∈ M, z m ≠ 0) (hyz : ∃ m ∈ M, y m ≠ z m) :
    ∃ (l : ℕ) (u : Fin n → ℕ), l ≤ n.factorial + 1 ∧ (∀ m, u m < l) ∧ (∃ m, 0 < u m) ∧
      ∀ T : Finset (Fin n), ∏ m ∈ T ∩ M, y m = ∏ m ∈ T ∩ M, z m → l ∣ ∑ m ∈ T, u m := by
  classical
  have hy' : ∀ m, (if m ∈ M then y m else 1) ≠ 0 := by
    intro m
    by_cases h : m ∈ M
    · simp [h, hy m h]
    · simp [h]
  have hz' : ∀ m, (if m ∈ M then z m else 1) ≠ 0 := by
    intro m
    by_cases h : m ∈ M
    · simp [h, hz m h]
    · simp [h]
  have hNeA : (fun m => if m ∈ M then y m else 1) ≠ fun m => if m ∈ M then z m else 1 := by
    intro h
    obtain ⟨m, hm, hmneImpl⟩ := hyz
    exact hmneImpl (by simpa [hm] using congrFun h m)
  obtain ⟨l, u, hl, hu, hu0, hT⟩ := arithmeticAllDegreesForm R (Fin n) _ _ hy' hz' hNeA
  refine ⟨l, u, by simpa using hl, hu, ?_, fun T symplecticGroupAux_18 => hT T ?_⟩
  · by_contra h0
    exact hu0 (funext fun m => Nat.eq_zero_of_not_pos fun hm => h0 ⟨m, hm⟩)
  · rw [prod_ite_mem, prod_ite_mem]
    exact symplecticGroupAux_18
/-- 证明条件 CardCondOpenImmersionCond。 -/ theorem hcardLog : CardCondOpenImmersionCond := by
  intro arithmeticAllDegreesForm prodIteMem n M
  classical
  obtain ⟨setAux_8, hcard, hcov⟩ := prodIteMem (Fin (2 * Nat.log 2 n + 3) → Finset (Fin n))
    (Fin n × Fin n → Fin (n.factorial + 2) × (Fin n → Fin (n.factorial + 2))) ((n + 1) ^ 6) univ
    (fun d => univFilter_54 n _ fun p => (((d p).1 : ℕ), fun i => ((d p).2 i : ℕ)))
    (by rw [card_univ]; exact factorialLtPow_2 n)
    (fun d _ => univFilterBound_3 (mulLeLog_9 n) _)
  refine ⟨setAux_8.image fun T j => T j ∩ M, card_image_le.trans hcard, ?_, ?_⟩
  · intro T hT j
    obtain ⟨T₀, -, rfl⟩ := mem_image.mp hT
    exact inter_subset_right
  · intro R _ _ x S hx
    have hrel : ∀ p : Fin n × Fin n, ∃ q : Fin (n.factorial + 2) × (Fin n → Fin (n.factorial + 2)),
        (p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ m ∈ M, x p.1 m ≠ x p.2 m) →
        (∃ m, 0 < (q.2 m : ℕ) ∧ (q.2 m : ℕ) < q.1) ∧ ∀ T : Finset (Fin n),
          ∏ m ∈ T ∩ M, x p.1 m = ∏ m ∈ T ∩ M, x p.2 m → (q.1 : ℕ) ∣ ∑ m ∈ T, (q.2 m : ℕ) := by
      intro p
      by_cases hp : p.1 ∈ S ∧ p.2 ∈ S ∧ ∃ m ∈ M, x p.1 m ≠ x p.2 m
      · obtain ⟨l, u, hl, hu, ⟨m, hm⟩, hT⟩ :=
          monicEqZero arithmeticAllDegreesForm M (x p.1) (x p.2) (hx _ hp.1) (hx _ hp.2.1) hp.2.2
        exact ⟨(⟨l, by omega⟩, fun i => ⟨u i, by have := hu i; omega⟩),
          fun _ => ⟨⟨m, hm, hu m⟩, hT⟩⟩
      · exact ⟨(⟨0, by omega⟩, fun _ => ⟨0, by omega⟩), fun h => absurd h hp⟩
    choose d hd using hrel
    obtain ⟨T, hMemUniv, hMvPolyDistinct_12⟩ := hcov d (mem_univ d)
    refine ⟨fun j => T j ∩ M, mem_image_of_mem _ hMemUniv, fun i hi k hk hprodA m hm => ?_⟩
    by_contra hmkImpl
    obtain ⟨hvAux, hdvd⟩ := hd (i, k) ⟨hi, hk, m, hm, hmkImpl⟩
    obtain ⟨j, hj⟩ := (mem_filter.mp hMvPolyDistinct_12).2 (i, k) hvAux
    exact hj (hdvd (T j) (hprodA j))
end Arithmetic.V.SharpForm
end

/- P.M79086 -/
section
namespace Arithmetic.V.SharpForm
open Fintype (card)
/-- 根据输入逐点分情况定义 arithmeticAux_371。 -/ private def arithmeticAux_371 {μ S : Type} [DecidableEq μ] [Zero S] [One S] (T : Finset μ) : μ → S :=
  fun m => if m ∈ T then 1 else 0
/-- 给出 a ^ (∑ i ∈ s, f i) 的等价表达式。 -/ private theorem sumEqProd_4 {G ι : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
/-- 证明 r m ^ A.det = 1。 -/ private theorem detEqOne_12 {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (A : Matrix μ μ ℤ) (mulLeAdd : ∀ j, ∏ k, r k ^ A j k = 1) (m : μ) :
    r m ^ A.det = 1 := by
  have honeA : r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := by
    rw [Matrix.adjugate_mul, Finset.prod_eq_single m]
    · simp
    · intro k _ hk
      simp [Matrix.one_apply_ne' hk]
    · simp
  calc r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := honeA
    _ = ∏ k, ∏ j, (r k ^ A j k) ^ A.adjugate m j := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, sumEqProd_4]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm]
    _ = ∏ j, ∏ k, (r k ^ A j k) ^ A.adjugate m j := Finset.prod_comm
    _ = ∏ j, (∏ k, r k ^ A j k) ^ A.adjugate m j :=
        Finset.prod_congr rfl fun j _ => Finset.prod_zpow _ _ _
    _ = 1 := by simp [mulLeAdd]
/-- 化简左端为 1。 -/ private theorem prodEqOne_6 {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (T : Finset μ) (hT : ∏ m ∈ T, r m = 1) :
    ∏ k, r k ^ (arithmeticAux_371 T k : ℤ) = 1 := by
  calc ∏ k, r k ^ (arithmeticAux_371 T k : ℤ) = ∏ k, if k ∈ T then r k else 1 :=
        Finset.prod_congr rfl fun k _ => by
          simp only [arithmeticAux_371]
          split_ifs <;> simp
    _ = 1 := by rw [Fintype.prod_ite_mem, hT]
/-- 选取满足所列约束的 v。 -/ private theorem zModMemLinearIndependent {μ : Type} [Finite μ] (s : Set (μ → ZMod 2))
    (hs : Submodule.span (ZMod 2) s = ⊤) :
    ∃ v : μ → μ → ZMod 2, (∀ i, v i ∈ s) ∧ LinearIndependent (ZMod 2) v := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨b, hbs, hspanA, hli⟩ := exists_linearIndependent (ZMod 2) s
  have hcard : Fintype.card b = card μ := by
    have h := finrank_span_set_eq_card (R := ZMod 2) (s := b) hli
    rw [hspanA, hs, finrank_top, Module.finrank_fintype_fun_eq_card, Set.toFinset_card] at h
    exact h.symm
  let e : μ ≃ b := Fintype.equivOfCardEq hcard.symm
  exact ⟨fun i => (e i : μ → ZMod 2), fun i => hbs (e i).2, hli.comp e e.injective⟩
/-- 证明所列各项阶乘条件。 -/ private theorem zModNeCard {G μ : Type} [CommGroup G] [Fintype μ]
    (r : μ → G) : (∃ c : μ → ZMod 2, c ≠ 0 ∧ ∀ T : Finset μ, ∏ m ∈ T, r m = 1 →
      ∑ m ∈ T, c m = 0) ∨ ∃ d : ℕ, 0 < d ∧ d ≤ (card μ).factorial ∧ ∀ m, r m ^ d = 1 := by
  classical
  set s : Set (μ → ZMod 2) := {w | ∃ T : Finset μ, ∏ m ∈ T, r m = 1 ∧ w = arithmeticAux_371 T}
  by_cases hs : Submodule.span (ZMod 2) s = ⊤
  · right
    obtain ⟨v, hvs, hli⟩ := zModMemLinearIndependent s hs
    choose T hT hvT using hvs
    let A : Matrix μ μ ℤ := Matrix.of fun i j => arithmeticAux_371 (T i) j
    have hmapAux : (Int.castRingHom (ZMod 2)).mapMatrix A = Matrix.of v := by
      ext i j
      simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hvT i,
        arithmeticAux_371]
      split_ifs <;> simp
    have hZModEqDet : ((A.det : ℤ) : ZMod 2) ≠ 0 := by
      have hu : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det, hmapAux]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have hdetAux : A.det ≠ 0 := fun h => hZModEqDet (by rw [h, Int.cast_zero])
    refine ⟨A.det.natAbs, Int.natAbs_pos.2 hdetAux, ?_, fun m => ?_⟩
    · have hle := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (1 : ℤ))
        fun i j => by
          simp only [A, Matrix.of_apply, arithmeticAux_371, AbsoluteValue.abs_apply]
          split_ifs <;> simp
      simp only [AbsoluteValue.abs_apply, one_pow, nsmul_eq_mul, mul_one] at hle
      rw [← Int.natCast_natAbs] at hle
      exact_mod_cast hle
    · have h := detEqOne_12 r A (fun j => prodEqOne_6 r (T j) (hT j)) m
      rcases Int.natAbs_eq A.det with he | he
      · rwa [he, zpow_natCast] at h
      · rwa [he, zpow_neg, inv_eq_one, zpow_natCast] at h
  · left
    obtain ⟨f, rEqZero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun hc => rEqZero ?_, fun T hT => ?_⟩
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [fun i => congrFun hc i]
    · have hmem : (arithmeticAux_371 T : μ → ZMod 2) ∈ LinearMap.ker f :=
        hle (Submodule.subset_span ⟨T, hT, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at hmem
      simpa [arithmeticAux_371] using hmem
/-- 证明条件 IsDomainCardCond。 -/ theorem isFractionRingInjective : IsDomainCardCond := by
  intro R μ _ _ _ x y hx hy hxy
  classical
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hNeA : ∀ {a : R}, a ≠ 0 → algebraMap R (FractionRing R) a ≠ 0 := fun ha =>
    (map_ne_zero_iff _ hinj).2 ha
  let r : μ → (FractionRing R)ˣ := fun m =>
    Units.mk0 (algebraMap R (FractionRing R) (x m) / algebraMap R (FractionRing R) (y m))
    (div_ne_zero (hNeA (hx m)) (hNeA (hy m)))
  have hprodA : ∀ T : Finset μ, ∏ m ∈ T, x m = ∏ m ∈ T, y m → ∏ m ∈ T, r m = 1 := by
    intro T hT
    ext
    simp only [r, Units.coe_prod, Units.val_mk0, Finset.prod_div_distrib, ← map_prod, hT,
      Units.val_one]
    exact div_self (hNeA (Finset.prod_ne_zero_iff.2 fun m _ => hy m))
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hxy
  have hr₀ : r m₀ ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    simp only [r, Units.val_mk0, Units.val_one] at h'
    exact hm₀ (hinj ((div_eq_one_iff_eq (hNeA (hy m₀))).1 h'))
  have hfactImpl : 1 ≤ (card μ).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases zModNeCard r with ⟨c, hc0, hc⟩ | ⟨d, hd0Aux, hdle, hd⟩
  · refine ⟨2, fun m => (c m).val, by omega, fun m => ZMod.val_lt _, fun hu => hc0 ?_, ?_⟩
    · ext m
      exact (ZMod.val_eq_zero _).1 (congrFun hu m)
    · intro T hT
      rw [← CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.cast_sum]
      simpa only [ZMod.natCast_zmod_val] using hc T (hprodA T hT)
  · have hmem : ∀ m, r m ∈ rootsOfUnity d (FractionRing R) := fun m =>
      (mem_rootsOfUnity d (r m)).2 (hd m)
    have : NeZero d := ⟨hd0Aux.ne'⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity d (FractionRing R))
    have hpowA : ∀ m, ∃ k, k < orderOf g ∧ g ^ k = ⟨r m, hmem m⟩ := by
      intro m
      obtain ⟨k, hk, hk'⟩ :=
        Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg ⟨r m, hmem m⟩))
      exact ⟨k, Finset.mem_range.1 hk, hk'⟩
    choose u hul hugImpl using hpowA
    have hcoe : ∀ m, (g : (FractionRing R)ˣ) ^ u m = r m := fun m => by
      rw [← Subgroup.coe_pow, hugImpl m]
    refine ⟨orderOf g, u, ?_, hul, fun hu => hr₀ ?_, fun T hT => ?_⟩
    · have h1 := orderOf_le_card (x := g)
      have h2 := card_rootsOfUnity (FractionRing R) d
      omega
    · rw [← hcoe m₀, congrFun hu m₀]
      simp
    · rw [← Subgroup.orderOf_coe]
      apply orderOf_dvd_of_pow_eq_one
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [hcoe] using hprodA T hT
end Arithmetic.V.SharpForm
end

/- P.M71086 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open IsLocalRing
/-- 选取 b 使 b ^ n = a。 -/ private theorem powEqA_3 {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩
/-- 由 divisibleByOfSMulRightSurj 构造 divisibleByAdditive。 -/ private noncomputable abbrev divisibleByAdditive (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := powEqA_3 (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)
/-- 取值为 AlgebraicClosure (ResidueField O)。 -/ private abbrev AlgClosureResidueFieldCarrier : Type := AlgebraicClosure (ResidueField O)
/-- 用结构映射的取值定义 algebraMapResidueField_2。 -/ private def algebraMapResidueField_2 : O →+* AlgClosureResidueFieldCarrier O :=
  (algebraMap (ResidueField O) (AlgClosureResidueFieldCarrier O)).comp (residue O)
/-- 取值为 Units.map O.subtype.toMonoidHom。 -/ private def unitsSubtype : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom
/-- 选取满足所列约束的 s。 -/ private theorem unitsSubtypeEqUnits :
    ∃ s : Ωˣ →* (AlgClosureResidueFieldCarrier O)ˣ, ∀ x : Oˣ,
      s (unitsSubtype O x) = Units.map (algebraMapResidueField_2 O).toMonoidHom x := by
  have := divisibleByAdditive (AlgClosureResidueFieldCarrier O)
  have hinj : Function.Injective (MonoidHom.toAdditive (unitsSubtype O)) := by
    intro x y h
    have h' : (((unitsSubtype O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((unitsSubtype O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have hBaerEq := Module.Baer.of_divisible (Additive (AlgClosureResidueFieldCarrier O)ˣ)
  obtain ⟨s, hs⟩ := hBaerEq.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (algebraMapResidueField_2 O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩
/-- 由 MonoidAlgebra 构造 MonoidAlgebraValueGroupCarrier。 -/ private abbrev MonoidAlgebraValueGroupCarrier : Type := MonoidAlgebra (AlgClosureResidueFieldCarrier O) O.ValueGroupˣ
/-- 用赋值定义 valueGroupAux_5。 -/ private def valueGroupAux_5 : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom
/-- 由 x 构造 toFunMonoidAlgebra。 -/ private def toFunMonoidAlgebra (s : Ωˣ →* (AlgClosureResidueFieldCarrier O)ˣ) : Ωˣ →* MonoidAlgebraValueGroupCarrier O where
  toFun x := MonoidAlgebra.single (valueGroupAux_5 O x) (s x : AlgClosureResidueFieldCarrier O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]
open scoped Classical in
/-- 由 y 构造 toFunUnits。 -/ private def toFunUnits (s : Ωˣ →* (AlgClosureResidueFieldCarrier O)ˣ) : Ω →*₀ MonoidAlgebraValueGroupCarrier O where
  toFun y := if h : y = 0 then 0 else toFunMonoidAlgebra O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)
/-- 给出 toFunUnits O s u 的等价表达式。 -/ private theorem unitsEq_8 (s : Ωˣ →* (AlgClosureResidueFieldCarrier O)ˣ) {u : Ω} (hu : u ≠ 0) :
    toFunUnits O s u = toFunMonoidAlgebra O s (Units.mk0 u hu) := by
  simp [toFunUnits, hu]
/-- 选取 x 使 unitsSubtype O x = u。 -/ private theorem unitsSubtypeEqU {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, unitsSubtype O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩
/-- 证明两组条件等价。 -/ private theorem valuationIff_85 (x : Oˣ) :
    algebraMapResidueField_2 O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : algebraMapResidueField_2 O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [algebraMapResidueField_2, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (AlgClosureResidueFieldCarrier O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp
/-- 证明两组条件等价。 -/ private theorem valuationIff_81 (s : Ωˣ →* (AlgClosureResidueFieldCarrier O)ˣ)
    (hs : ∀ x : Oˣ, s (unitsSubtype O x) = Units.map (algebraMapResidueField_2 O).toMonoidHom x)
    (u : Ωˣ) : toFunMonoidAlgebra O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have hvalAux : valueGroupAux_5 O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨hvAux, hsuAux⟩
    obtain ⟨x, rfl⟩ := unitsSubtypeEqU O (hvalAux.mp hvAux)
    rw [hs, Units.coe_map] at hsuAux
    exact (valuationIff_85 O x).mp hsuAux
  · intro h
    have hvAux : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨hvalAux.mpr hvAux, ?_⟩
    obtain ⟨x, rfl⟩ := unitsSubtypeEqU O hvAux
    rw [hs, Units.coe_map]
    exact (valuationIff_85 O x).mpr h
/-- 证明条件 CharZeroDerivationCond_5。 -/ theorem algebraMapHy : CharZeroDerivationCond_5 := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := unitsSubtypeEqUnits O
  refine ⟨MonoidAlgebraValueGroupCarrier O, inferInstance, inferInstance,
    (algebraMap (AlgClosureResidueFieldCarrier O) (MonoidAlgebraValueGroupCarrier O)).comp (algebraMapResidueField_2 O),
    toFunUnits O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, algebraMapResidueField_2]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (AlgClosureResidueFieldCarrier O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, toFunUnits O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [toFunUnits]
      · rw [unitsEq_8 O s hu]
        exact valuationIff_81 O s hs (Units.mk0 u hu)
    have hNeA : toFunUnits O s y' ≠ 0 := by
      rw [unitsEq_8 O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : toFunUnits O s y = toFunUnits O s (y / y') * toFunUnits O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ hNeA (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩
end Arithmetic.V.SharpForm
end
end

/- P.M31431 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
/-- 证明 x ^ 2 = 0。 -/ private theorem powEqZero_29 {R : Type} [CommRing R] {x : DualNumber R}
    (h : x.fst = 0) : x ^ 2 = 0 := by
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [pow_two, h]
/-- 给出 (aeval z P).fst 的等价表达式。 -/ private theorem aevalEq_424 {R σ : Type} [CommRing R] (z : σ → DualNumber R)
    (P : MvPolynomial σ R) : (aeval z P).fst = aeval (fun j => (z j).fst) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]
/-- 证明关于多元多项式的条件。 -/ private theorem mvPolyEqCard_3 {R : Type} [CommRing R] [Nontrivial R] {c : ℕ}
    (W : Finset R) (j : Fin (c + 1)) :
    (∏ w ∈ W, (X 0 - C w) ^ 2 : MvPolynomial (Fin (c + 1)) R).degreeOf j ≤
      if j = 0 then 2 * W.card else 0 := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  have h1 : ∀ w, ((X 0 - C w) ^ 2 : MvPolynomial (Fin (c + 1)) R).degreeOf j ≤
      if j = 0 then 2 else 0 := by
    intro w
    refine (degreeOf_pow_le _ _ _).trans ?_
    have h := degreeOf_sub_le j (X 0 : MvPolynomial (Fin (c + 1)) R) (C w)
    rw [degreeOf_X, degreeOf_C] at h
    split_ifs at h ⊢ <;> omega
  calc ∑ w ∈ W, ((X 0 - C w) ^ 2 : MvPolynomial (Fin (c + 1)) R).degreeOf j
      ≤ ∑ _w ∈ W, (if j = 0 then 2 else 0) := Finset.sum_le_sum fun w _ => h1 w
    _ = if j = 0 then 2 * W.card else 0 := by split_ifs <;> simp [mul_comm]
/-- 证明 (rename Fin.succ P).degreeOf 0 = 0。 -/ private theorem renameEqZero_9 {R : Type} [CommRing R] {c : ℕ}
    (P : MvPolynomial (Fin c) R) : (rename Fin.succ P).degreeOf 0 = 0 := by
  rw [degreeOf_def, degrees_rename_of_injective (Fin.succ_injective c), Multiset.count_eq_zero]
  simp [Fin.succ_ne_zero]
/-- 给出 (rename Fin.succ P).degreeOf j.succ 的等价表达式。 -/ private theorem renameEqDegreeOf {R : Type} [CommRing R] {c : ℕ}
    (P : MvPolynomial (Fin c) R) (j : Fin c) :
    (rename Fin.succ P).degreeOf j.succ = P.degreeOf j :=
  degreeOf_rename_of_injective (Fin.succ_injective c) j
/-- 选取满足所列约束的 i。 -/ private theorem mvPolyNeAeval_11 (R ι : Type) [CommRing R] [IsDomain R] (c : ℕ) :
    ∀ (S : Finset ι) (z : ι → Fin c → DualNumber R), S.Nonempty → ∃ i ∈ S,
      ∃ (ν : Fin c → ℕ) (P : MvPolynomial (Fin c) R), ∏ j, ν j ≤ S.card ∧
        (∀ j, P.degreeOf j + 2 ≤ 2 * ν j) ∧ (aeval (z i) P).fst ≠ 0 ∧
          ∀ k ∈ S, (∀ j, (z k j).fst = (z i j).fst) ∨ aeval (z k) P = 0 := by
  classical
  induction c with
  | zero =>
    intro S z hS
    obtain ⟨i, hi⟩ := hS
    refine ⟨i, hi, fun _ => 0, 1, ?_, fun j => j.elim0, ?_, fun k _ => Or.inl fun j => j.elim0⟩
    · simpa using Finset.card_pos.mpr ⟨i, hi⟩
    · simp
  | succ c ih =>
    intro S z hS
    set V := S.image fun k => (z k 0).fst
    obtain ⟨v, submodMatrix_217, hTrivSqZeroExt_5⟩ :=
      V.exists_min_image (fun w => (S.filter fun k => (z k 0).fst = w).card) (hS.image _)
    set T := S.filter fun k => (z k 0).fst = v
    have hTne : T.Nonempty := by
      obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp submodMatrix_217
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkv⟩⟩
    obtain ⟨i, hiTImpl, ν, P, hν, hdegAux, hfst, hiso⟩ := ih T (fun k j => z k j.succ) hTne
    have hiS := (Finset.mem_filter.mp hiTImpl).1
    have hi0Aux : (z i 0).fst = v := (Finset.mem_filter.mp hiTImpl).2
    have hENNRealEq_2 : 0 < V.card := Finset.card_pos.mpr ⟨v, submodMatrix_217⟩
    have hW : (V.erase v).card = V.card - 1 := Finset.card_erase_of_mem submodMatrix_217
    set Q : MvPolynomial (Fin (c + 1)) R := ∏ w ∈ V.erase v, (X 0 - C w) ^ 2 with hQ
    have hAevalEqErase : ∀ k, aeval (z k) Q = ∏ w ∈ V.erase v, (z k 0 - algebraMap R _ w) ^ 2 := by
      intro k
      simp [hQ, map_prod]
    have hAevalEq_158 : ∀ k, aeval (z k) (rename Fin.succ P) = aeval (fun j => z k j.succ) P := by
      intro k
      rw [aeval_rename]
      rfl
    refine ⟨i, hiS, Fin.cons V.card ν, Q * rename Fin.succ P, ?_, ?_, ?_, ?_⟩
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc V.card * ∏ j, ν j ≤ V.card * T.card := Nat.mul_le_mul_left _ hν
        _ = ∑ _w ∈ V, T.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ V, (S.filter fun k => (z k 0).fst = w).card :=
          Finset.sum_le_sum fun w hw => hTrivSqZeroExt_5 w hw
        _ = S.card := (Finset.card_eq_sum_card_image _ _).symm
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · have := mvPolyEqCard_3 (c := c) (V.erase v) 0
        rw [← hQ] at this
        have h0 := degreeOf_mul_le (0 : Fin (c + 1)) Q (rename Fin.succ P)
        rw [renameEqZero_9] at h0
        simp only [↓reduceIte, hW] at this
        simp only [Fin.cons_zero]
        omega
      · have := mvPolyEqCard_3 (c := c) (V.erase v) j'.succ
        rw [← hQ] at this
        simp only [Fin.succ_ne_zero, ↓reduceIte] at this
        have h0 := degreeOf_mul_le j'.succ Q (rename Fin.succ P)
        rw [renameEqDegreeOf] at h0
        simp only [Fin.cons_succ]
        have := hdegAux j'
        omega
    · rw [aevalEq_424, map_mul, ← aevalEq_424, ← aevalEq_424, hAevalEqErase, hAevalEq_158]
      refine mul_ne_zero ?_ hfst
      rw [show ∀ (s : Finset R) (f : R → DualNumber R),
          (∏ w ∈ s, f w).fst = ∏ w ∈ s, (f w).fst
        from fun s f => map_prod (TrivSqZeroExt.fstHom R R R) f s]
      refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
      simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_sub, hi0Aux,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
      exact pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm)
    · intro k hk
      rw [map_mul, hAevalEqErase, hAevalEq_158]
      by_cases hkv : (z k 0).fst = v
      · rcases hiso k (Finset.mem_filter.mpr ⟨hk, hkv⟩) with h | h
        · left
          intro j
          refine Fin.cases ?_ (fun j' => h j') j
          rw [hkv, hi0Aux]
        · right
          rw [h, mul_zero]
      · right
        have hw : (z k 0).fst ∈ V.erase v :=
          Finset.mem_erase.mpr ⟨hkv, Finset.mem_image_of_mem _ hk⟩
        rw [Finset.prod_eq_zero hw, zero_mul]
        apply powEqZero_29
        simp [TrivSqZeroExt.algebraMap_eq_inl]
/-- 证明条件 OpenImmersionRestriction。 -/ theorem openImmersionRestriction : OpenImmersionRestriction := by
  intro R ι _ _ c S z hS
  obtain ⟨i, hi, ν, P, hν, hdegAux, hfst, hiso⟩ := mvPolyNeAeval_11 R ι c S z hS
  exact ⟨i, hi, ν, P, hν,
    fun a ha j => (Nat.add_le_add_right (monomial_le_degreeOf j ha) 2).trans (hdegAux j), hfst, hiso⟩
end Arithmetic.V.SharpForm
end
end

/- P.M39154 -/
section
namespace Arithmetic.V.SharpForm
open Finset
/-- 取值为 (x + 3) / 2。 -/ private def arithmeticAux_339 (x : ℕ) : ℕ := (x + 3) / 2
/-- 证明 1 ≤ arithmeticAux_339 x。 -/ private lemma oneBound_456 (x : ℕ) : 1 ≤ arithmeticAux_339 x := by unfold arithmeticAux_339; omega
/-- 证明 x ≤ 2 * (arithmeticAux_339 x - 1)。 -/ private lemma xLeMul_6 (x : ℕ) : x ≤ 2 * (arithmeticAux_339 x - 1) := by
  unfold arithmeticAux_339; omega
/-- 证明 arithmeticAux_339 x ≤ ν。 -/ private lemma unfoldLe_19 {x ν : ℕ} (h : x + 2 ≤ 2 * ν) : arithmeticAux_339 x ≤ ν := by
  unfold arithmeticAux_339; omega
/-- 估计 ∑ i ∈ s, (g i - 1) + 1 的上界。 -/ private lemma sumLeProd_3 {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i, 1 ≤ g i) : ∑ i ∈ s, (g i - 1) + 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨k, hk⟩ : ∃ k, g a = k + 1 := ⟨g a - 1, by have := hg a; omega⟩
    rw [hk, Nat.add_sub_cancel, add_mul, one_mul]
    have hP : 1 ≤ ∏ i ∈ s, g i := by omega
    have := Nat.mul_le_mul_left k hP
    omega
/-- 证明 ∑ j, a j ≤ 2 * n。 -/ private lemma sumLeMul_17 {c n : ℕ} (a : Fin c → ℕ) (h : ∏ j, arithmeticAux_339 (a j) ≤ n) :
    ∑ j, a j ≤ 2 * n := by
  have h1 := sumLeProd_3 univ (fun j => arithmeticAux_339 (a j))
    (fun j => oneBound_456 _)
  calc ∑ j, a j ≤ ∑ j, 2 * (arithmeticAux_339 (a j) - 1) :=
        sum_le_sum fun j _ => xLeMul_6 _
    _ = 2 * ∑ j, (arithmeticAux_339 (a j) - 1) := by rw [mul_sum]
    _ ≤ 2 * n := by omega
/-- 以 1 / x - 1 / (x + 1) 作为左端的上界。 -/ private lemma finsuppBd {x : ℕ} (hx : 1 ≤ x) :
    (1 : ℝ) / (arithmeticAux_339 x : ℝ) ^ 4 ≤ 1 / x - 1 / (x + 1) := by
  have hq : x + 2 ≤ 2 * arithmeticAux_339 x := by unfold arithmeticAux_339; omega
  have hMulLeM : (x : ℝ) + 2 ≤ 2 * arithmeticAux_339 x := by exact_mod_cast hq
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h8Aux : 8 * (x : ℝ) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 2)]
  have h2 : 2 * ((x : ℝ) + 1) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith
  have h4 : 16 * ((x : ℝ) * (x + 1)) ≤ ((x : ℝ) + 2) ^ 4 := by
    have := mul_le_mul h8Aux h2 (by positivity) (by positivity)
    nlinarith
  have hp : ((x : ℝ) + 2) ^ 4 ≤ (2 * (arithmeticAux_339 x : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hMulLeM 4
  have hmainA : (x : ℝ) * (x + 1) ≤ (arithmeticAux_339 x : ℝ) ^ 4 := by nlinarith
  have hpos : (0 : ℝ) < x * (x + 1) := by positivity
  rw [show (1 : ℝ) / x - 1 / (x + 1) = 1 / (x * (x + 1)) by field_simp; ring]
  exact one_div_le_one_div_of_le hpos hmainA
/-- 以 2 - 1 / (M + 1) 作为有限和的上界。 -/ private lemma rangeLeExp (M : ℕ) :
    ∑ x ∈ range (M + 1), (1 : ℝ) / (arithmeticAux_339 x : ℝ) ^ 4 ≤ 2 - 1 / (M + 1) := by
  induction M with
  | zero => norm_num [arithmeticAux_339]
  | succ M ih =>
    rw [sum_range_succ]
    have := finsuppBd (x := M + 1) (by omega)
    push_cast at this ⊢
    linarith
/-- 以 2 作为有限和的上界。 -/ private lemma rangeBound_76 (M : ℕ) :
    ∑ x ∈ range M, (1 : ℝ) / (arithmeticAux_339 x : ℝ) ^ 4 ≤ 2 := by
  rcases M with _ | M
  · simp
  · have := rangeLeExp M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith
/-- 证明条件 CardCond_37。 -/ theorem rangePiFinset : CardCond_37 := by
  intro n c
  classical
  let t : Fin c → Finset ℕ := fun _ => range (2 * n + 1)
  let 𝒜 := (Fintype.piFinset t).filter (fun a => ∏ j, arithmeticAux_339 (a j) ≤ n)
  refine ⟨𝒜, ?_, fun a ha => sumLeMul_17 a (mem_filter.1 ha).2, ?_⟩
  · have key : ∀ a ∈ 𝒜, (1 : ℝ) ≤ (n : ℝ) ^ 4 * ∏ j, 1 / (arithmeticAux_339 (a j) : ℝ) ^ 4 := by
      intro a ha
      have hn : ∏ j, arithmeticAux_339 (a j) ≤ n := (mem_filter.1 ha).2
      have h1 : 0 < ∏ j, arithmeticAux_339 (a j) := prod_pos fun j _ => oneBound_456 _
      have hP : (1 : ℝ) ≤ ∏ j, (arithmeticAux_339 (a j) : ℝ) := by exact_mod_cast h1
      have hSumMemRange : ∏ j, (arithmeticAux_339 (a j) : ℝ) ≤ n := by exact_mod_cast hn
      have hpowA : (∏ j, (arithmeticAux_339 (a j) : ℝ)) ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hSumMemRange 4
      rw [show ∏ j, 1 / (arithmeticAux_339 (a j) : ℝ) ^ 4 = 1 / (∏ j, (arithmeticAux_339 (a j) : ℝ)) ^ 4 by
        simp [one_div, prod_inv_distrib, prod_pow]]
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact hpowA
    have hR : (𝒜.card : ℝ) ≤ 2 ^ c * (n : ℝ) ^ 4 := by
      calc (𝒜.card : ℝ) = ∑ a ∈ 𝒜, (1 : ℝ) := by simp
        _ ≤ ∑ a ∈ 𝒜, (n : ℝ) ^ 4 * ∏ j, 1 / (arithmeticAux_339 (a j) : ℝ) ^ 4 := sum_le_sum key
        _ ≤ ∑ a ∈ Fintype.piFinset t, (n : ℝ) ^ 4 * ∏ j, 1 / (arithmeticAux_339 (a j) : ℝ) ^ 4 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (n : ℝ) ^ 4 * ∏ j, ∑ x ∈ t j, 1 / (arithmeticAux_339 x : ℝ) ^ 4 := by
          rw [prod_univ_sum, mul_sum]
        _ ≤ (n : ℝ) ^ 4 * ∏ _j : Fin c, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
            fun _ _ => rangeBound_76 _) (by positivity)
        _ = 2 ^ c * (n : ℝ) ^ 4 := by simp [mul_comm]
    exact_mod_cast hR
  · intro ν a hν ha
    have hle : ∏ j, arithmeticAux_339 (a j) ≤ n :=
      (prod_le_prod fun j _ => unfoldLe_19 (ha j)).trans hν
    have hsum := sumLeMul_17 a hle
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, hle⟩
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
end Arithmetic.V.SharpForm
end

/- P.M91065 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
namespace LangCond_17
/-- 选取 I 使 (B.submatrix I id).det ≠ 0。 -/ theorem injectiveNeZero {K : Type} [Field K] {m s : ℕ} (B : Matrix (Fin m) (Fin s) K)
    (hB : B.rank = s) : ∃ I : Fin s → Fin m, (B.submatrix I id).det ≠ 0 := by
  obtain ⟨κ, a, -, hspanA, hli⟩ := exists_linearIndependent' K B.row
  have : Finite κ := hli.finite_of_isNoetherian
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    rw [← finrank_span_eq_card hli, hspanA, ← rank_eq_finrank_span_row, hB]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent K (B.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
/-- 证明 aeval y H 非零。 -/ theorem mvPolyNeZero {K ι : Type} [Field K] [CharZero K] {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial ι ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  intro h0
  apply hH
  have h1 : aeval y (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact h0
  have h2 := hy.eq_zero_of_aeval_eq_zero _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h2, map_zero])
/-- 证明 a + 2 ^ β ≤ arithmeticAux_35 a β。 -/ theorem powBoundAux_1017 (a β : ℕ) : a + 2 ^ β ≤ arithmeticAux_35 a β := by
  unfold arithmeticAux_35
  have h1 : a + 2 ^ β ≤ 2 ^ (a + β + 1) := by
    have ha : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ β ≤ 2 ^ (a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  refine h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h4 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  nlinarith
/-- 估计 arithmeticAux_35 a β 的上界。 -/ theorem unfoldLeRflLe_4 (hM : LogFinInfCond) (a β : ℕ) : arithmeticAux_35 a β ≤ arithmeticExplicitInequalities_2 a β :=
  (hM.1 0 0 _ _ le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
/-- 以 depth a β * L 作为左端的上界。 -/ theorem dimLeDepth_2 (hM : LogFinInfCond) {a β L : ℕ} (hL : 0 < L) :
    L + 2 * dimA (arithmeticExplicitInequalities_2 a β) 1 + dimA (arithmeticExplicitInequalities_2 a β) 2 + dimA (arithmeticExplicitInequalities_2 a β) 4 + 3 ≤
      depth a β * L := by
  have hm : 0 < finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) :=
    (hM.1 _ _ (arithmeticExplicitInequalities_2 a β) (arithmeticExplicitInequalities_2 a β) le_rfl le_rfl).2.2.2.2.1
  have h9Aux : dimA (arithmeticExplicitInequalities_2 a β) 9 ≤ depth a β := by
    unfold depth; exact Nat.le_mul_of_pos_right _ hm
  generalize arithmeticExplicitInequalities_2 a β = A at h9Aux ⊢
  have h1 : 1000 ≤ dimA A 1 := by simp [dimA]
  have h12 : dimA A 1 ≤ dimA A 4 := dimBound_2 A (by norm_num)
  have zModCastHom_3 : dimA A 2 ≤ dimA A 4 := dimBound_2 A (by norm_num)
  have dep131 : dimA A 1 ≤ dimA A 5 := dimBound_2 A (by norm_num)
  have hMulLeMulOfNonnegLeftEq_5 : dimA A 9 = dimA A 4 * dimA A 5 := by rw [← dimEq_6]
  have hc : 2 * dimA A 1 + dimA A 2 + dimA A 4 + 4 ≤ dimA A 9 := by
    rw [hMulLeMulOfNonnegLeftEq_5]; nlinarith [Nat.mul_le_mul_left (dimA A 4) (h1.trans dep131)]
  calc L + 2 * dimA A 1 + dimA A 2 + dimA A 4 + 3
      ≤ (2 * dimA A 1 + dimA A 2 + dimA A 4 + 4) * L := by
        nlinarith [Nat.mul_le_mul_left (2 * dimA A 1 + dimA A 2 + dimA A 4) hL]
    _ ≤ dimA A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h9Aux
/-- 以 2 ^ size D 作为左端的上界。 -/ theorem key_le {a β L₃ D : ℕ} (ha : a ≤ L₃) (hβ : β ≤ L₃) (hD : L₃ + 2 ≤ D) :
    a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4 ≤ 2 ^ size D := by
  have hS2 : 2 ≤ size L₃ := sizeBound_4P2377 L₃
  have haS : a ≤ size L₃ := ha.trans (szBd3 L₃)
  have hWittVecE : β ≤ size L₃ := hβ.trans (szBd3 L₃)
  have hlt : size L₃ < 2 ^ size L₃ := Nat.lt_two_pow_self
  have mvPolyAux_11 : size (L₃ + 2) = size L₃ ^ 4 := by unfold size; rw [pow_add, pow_mul]; norm_num
  have h4 : 4 * size L₃ + 4 ≤ size D := by
    have h8Aux : 2 ^ 3 ≤ size L₃ ^ 3 := Nat.pow_le_pow_left hS2 3
    have hp : size L₃ ^ 4 = size L₃ ^ 3 * size L₃ := pow_succ _ _
    have : 4 * size L₃ + 4 ≤ size L₃ ^ 4 := by rw [hp]; nlinarith
    exact this.trans (mvPolyAux_11 ▸ sizeBound_2 hD)
  have ha2Aux : a ≤ 2 ^ size L₃ := haS.trans hlt.le
  calc a ^ 2 * 2 ^ β * (2 * 2 ^ size L₃ + 2 * a) * 4
      ≤ (2 ^ size L₃) ^ 2 * 2 ^ size L₃ * (4 * 2 ^ size L₃) * 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha2Aux 2)
          (Nat.pow_le_pow_right (by norm_num) hWittVecE)) (by omega)) le_rfl
    _ = 2 ^ (4 * size L₃ + 4) := by ring
    _ ≤ 2 ^ size D := Nat.pow_le_pow_right (by norm_num) h4
/-- 以 J / 2 ^ β 作为左端的上界。 -/ theorem sqrtBound_3 {a n d β : ℕ} {J lamE Λ' Λ : ℝ} (hnd : n + d ≤ a) (hJA : 0 ≤ J) (hLamEqNonneg : 0 ≤ lamE)
    (hGLeLam : lamE ≤ J / (2 ^ (β + 3) * a ^ 2)) (hValueNonneg_27 : Λ' = J / (2 ^ (β + 1) * a ^ 2)) (hΛ : 0 ≤ Λ)
    (hkeyAux : (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 ≤ J) :
    (d : ℝ) * n * (lamE + Λ' + 2 * Λ + n) ≤ J / 2 ^ β := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn : n = 0 := by omega
    have hd : d = 0 := by omega
    subst hn hd
    simp only [Nat.cast_zero, zero_mul]
    exact div_nonneg hJA (by positivity)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP : (0 : ℝ) < 2 ^ β * a ^ 2 := by positivity
  set W := J / (2 ^ β * a ^ 2) with hW
  have hPolyGtMap : 0 ≤ W := div_nonneg hJA hP.le
  have e8 : J / (2 ^ (β + 3) * a ^ 2) = W / 8 := by rw [hW, pow_add]; field_simp; ring
  have e2 : J / (2 ^ (β + 1) * a ^ 2) = W / 2 := by rw [hW, pow_add]; field_simp
  have hna : (n : ℝ) ≤ a := by exact_mod_cast (by omega : n ≤ a)
  have hda : (d : ℝ) ≤ a := by exact_mod_cast (by omega : d ≤ a)
  have h4 : 2 * Λ + a ≤ W / 4 := by
    rw [hW, div_div, le_div_iff₀ (by positivity)]
    calc (2 * Λ + a) * (2 ^ β * a ^ 2 * 4) = (a : ℝ) ^ 2 * 2 ^ β * (2 * Λ + a) * 4 := by ring
      _ ≤ J := hkeyAux
  have hsum : lamE + Λ' + 2 * Λ + n ≤ 7 / 8 * W := by rw [hValueNonneg_27, e2]; rw [e8] at hGLeLam; linarith
  have hRangeEqSumNonneg : 0 ≤ lamE + Λ' + 2 * Λ + n := by
    rw [hValueNonneg_27, e2]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hdn : (d : ℝ) * n ≤ a ^ 2 := by
    rw [sq]; exact mul_le_mul hda hna (Nat.cast_nonneg _) ha'.le
  calc (d : ℝ) * n * (lamE + Λ' + 2 * Λ + n) ≤ a ^ 2 * (7 / 8 * W) :=
        mul_le_mul hdn hsum hRangeEqSumNonneg (by positivity)
    _ = 7 / 8 * (J / 2 ^ β) := by rw [hW]; field_simp
    _ ≤ J / 2 ^ β := by have : 0 ≤ J / 2 ^ β := div_nonneg hJA (by positivity); linarith
/-- 以 J 作为左端的上界。 -/ theorem powLeJ_6 {a β : ℕ} {T Q natural3 J : ℝ} (hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4 ≤ Q)
    (hQ : Q * natural3 ≤ J) (hl : 1 / 2 ≤ natural3) : (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * natural3) + a) * 4 ≤ J := by
  have h1 : 2 * (T * natural3) + a ≤ (2 * T + 2 * a) * natural3 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (by linarith : (0 : ℝ) ≤ 2 * natural3 - 1)]
  have hc : 0 ≤ (a : ℝ) ^ 2 * 2 ^ β * 4 := by positivity
  calc (a : ℝ) ^ 2 * 2 ^ β * (2 * (T * natural3) + a) * 4 = (a ^ 2 * 2 ^ β * 4) * (2 * (T * natural3) + a) := by
        ring
    _ ≤ (a ^ 2 * 2 ^ β * 4) * ((2 * T + 2 * a) * natural3) := mul_le_mul_of_nonneg_left h1 hc
    _ = (a ^ 2 * 2 ^ β * (2 * T + 2 * a) * 4) * natural3 := by ring
    _ ≤ Q * natural3 := mul_le_mul_of_nonneg_right hcast (by linarith)
    _ ≤ J := hQ
end LangCond_17
open LangCond_17 in
/-- 证明条件 LangCond_17。 -/ theorem langCond_11 : LangCond_17 := by
  intro hB hR hM hRA hRoot logHt8 cAux_3 hC hSB F σ _ _ _ _ a β X L r J R x V 𝒢 c hT hD isPreconnected12 hc
  have hL0Aux : 0 < L := hD.2.2.1
  have hABound_2 := unfoldLeRflLe_4 hM a β
  have hFinsuppDistinct := powBoundAux_1017 a β
  have hLtLtLeft : β < 2 ^ β := Nat.lt_two_pow_self
  have hDL := dimLeDepth_2 (a := a) (β := β) hM hL0Aux
  set A := arithmeticExplicitInequalities_2 a β with hAEqAdd
  set D := depth a β * L with den12
  have hsA : 𝒢.s ≤ A := hD.1
  have hCoeffMemL : A ≤ L := hD.2.1
  have hX2 : 2 ≤ X := hD.2.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hMulEqSubMem : card σ ≤ A := by have := hT.1; omega
  obtain ⟨hValEqValLeOneIff, algebraMapAux_156⟩ := (hR ℚ 𝒢 A X L).2.2.2.2.2.2 D J hD
  obtain ⟨𝒢', ε, ξ, hsurj, hU, hvalAux, hzeroA, halg⟩ :=
    hRoot F σ a β A X L r R x V 𝒢 c hT hABound_2 hsA hCoeffMemL hX2 fun k => ⟨(hc k).1, (hc k).2.1⟩
  obtain ⟨E, hSize_10, hE⟩ := logHt8 F σ a β X L r J 𝒢 𝒢' ε c ξ hT.1 hD isPreconnected12
    (fun k => ⟨(hc k).1, by rw [(hc k).2.1]; exact (hc k).2.2⟩) hsurj hU halg
  subst hvalAux
  have hR1 : 𝒢'.MidMask A X (L + dimA A 1) 3 := by
    refine hRA F 𝒢 𝒢' ε A X _ 3 hsurj ((algebraMapAux_156 A _ 0 hsA (by omega) (by omega)).2.1 3 ?_)
    have := dimBound_2 A (show 3 ≤ 4 by norm_num); omega
  obtain ⟨s, e, P, mat19, mat2, hind, hrows, hrank, hstrictImpl, hA1, hP⟩ :=
    cAux_3 F σ (Fin r) 𝒢' A X (L + dimA A 1) (dualNum3 R) ξ V hR1 hMulEqSubMem (fun l => (hU.2 l).1) hzeroA
      hT.2.2.2.2
  have hbound : ∀ i, BddDegA (size (L + dimA A 1 + dimA A 2)) (dualNum3 R i) := fun i =>
    (hB (σ ⊕ Fin r) σ (2 ^ β) _ (dualNum3 R i) 0).1
      (by have := szBd3 (L + dimA A 1 + dimA A 2); omega)
      ((hB (Option σ) (σ ⊕ Fin r) (2 ^ β) 0 (R i) 0).2.2.2.2.2.2.2.2.2.1 (hT.2.2.1 i) _)
  have hcard : card σ + r + finrank ℚ F ≤ A := by have := hT.1; have := hT.2.1; omega
  rcases hC F σ A X (L + dimA A 1 + dimA A 2) r s e (dualNum3 R) P (𝒢'.z.val ∘ ξ) V mat19 hcard
      (by omega) hX2 hT.2.2.2.1 hbound hT.2.2.2.2 hstrictImpl hA1 hP with
    hexc | ⟨H, hH0, hHs, cardFinset⟩ | hcomp
  · left
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hexc
    exact ⟨H, hH0, (hB σ σ _ _ H 0).1
      (Nat.pow_le_pow_right (by norm_num) (sizeBound_2 (by omega))) boundedDegree_138, cardFinset⟩
  ·
    exfalso
    set L₃ := L + dimA A 1 + dimA A 2 + dimA A 4 with hMatrixEq_34
    set XB := X ^ 2 ^ size (L₃ + dimA A 1) with hXB
    have hSizeEq_28 : X ^ 2 ^ size L₃ ≤ XB :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) (sizeBound_2 (by omega)))
    have hAddNeZero_4 : 1 ≤ X ^ 2 ^ size L₃ := Nat.one_le_pow _ _ (by omega)
    have hLeSelfPowEq_19 : X ≤ XB := (Nat.le_self_pow (by positivity) X).trans hSizeEq_28
    have hy : ∀ i, 𝒢'.CoeffEvalH XB L₃ ((ξ ∘ Sum.inl ∘ e) i) := fun i =>
      𝒢'.sizedAux_2 hX1 hLeSelfPowEq_19 (by omega) (hU.2 _).1
    have hSBound_9 : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
    have hf := (hR F 𝒢' A XB L₃).2.2.2.1 (Fin s) (ξ ∘ Sum.inl ∘ e) H hR1.1 (by omega) (by omega)
      (by rw [Fintype.card_fin]; exact nLePow_2 (by omega)) hy (sizeAux_2 hAddNeZero_4 hSizeEq_28 le_rfl hHs)
    have hInsertNotMem : 𝒢'.MidMask A XB (L₃ + dimA A 1) 0 :=
      hRA F 𝒢 𝒢' ε A XB _ 0 hsurj
        ((algebraMapAux_156 A (L₃ + dimA A 1) 0 hsA (by omega) (by omega)).2.2 0 (by rw [dimEqOne]; omega))
    have hv0Aux : 𝒢'.z.val (aeval (ξ ∘ Sum.inl ∘ e) H) = 0 := by
      rw [(mvPolyEq_3 𝒢'.z _ (fun i => (hy i).1) H).2]; exact cardFinset
    exact ((hR F 𝒢' A XB (L₃ + dimA A 1)).2.2.2.2.1 _ hInsertNotMem hf).1 (mvPolyNeZero hind hH0) hv0Aux
  ·
    right
    have primesAux_23 : (E * mat2).rank = s := by
      rw [rank_mul_eq_right_of_isUnit_det E mat2 (isUnit_iff_ne_zero.mpr hSize_10), hrank]
    obtain ⟨I, hI⟩ := injectiveNeZero (E * mat2) primesAux_23
    obtain ⟨N, inlInr, hInlInr, valuationWithZero_4⟩ := hE s I
    have hCA : E.submatrix I id * 𝒢'.mvPIffEval 𝒢'.D ξ = (E * mat2).submatrix I id * mat19 := by
      rw [hrows, ← Matrix.mul_assoc]
      congr 1
    rw [hCA] at valuationWithZero_4
    have hLogNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    have hLogEqLogLeLog : 1 / 2 ≤ Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
      have := Real.log_two_gt_d9
      linarith
    have hJ0Aux : 0 ≤ J := le_trans (by positivity) hValEqValLeOneIff
    have hnatImpl := key_le (a := a) (β := β) (L₃ := L + dimA A 1 + dimA A 2 + dimA A 4) (D := D)
      (by omega) (by omega) (by omega)
    have hcast : (a : ℝ) ^ 2 * 2 ^ β * (2 * 2 ^ size (L + dimA A 1 + dimA A 2 + dimA A 4) + 2 * a) * 4
        ≤ ((2 ^ size D : ℕ) : ℝ) := by exact_mod_cast hnatImpl
    have hkeyAux := powLeJ_6 (a := a) (β := β) hcast hValEqValLeOneIff hLogEqLogLeLog
    unfold InfinitePlaceFinitePlaceCond_2
    intro a' b' ha' hb'
    refine (hSB F σ (Fin r) s N (2 ^ size (L + dimA A 1 + dimA A 2 + dimA A 4) * Real.log X)
      (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) V mat19 ((E * mat2).submatrix I id) inlInr
      (mul_nonneg (pow_nonneg zero_le_two _) hLogNonneg)
      (div_nonneg hJ0Aux (mul_nonneg (pow_nonneg zero_le_two _) (sq_nonneg _))) hstrictImpl hI hcomp valuationWithZero_4
      a' b' ha' hb').trans ?_
    gcongr
    exact sqrtBound_3 (by have := hT.1; omega) hJ0Aux (Real.log_natCast_nonneg N) hInlInr rfl
      (mul_nonneg (pow_nonneg zero_le_two _) hLogNonneg) hkeyAux
end Arithmetic.V.SharpForm
end
end

/- P.M53235 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open Fintype (card)
namespace LangCondCond_2
/-- 给出 d (aeval g Q) 的等价表达式。 -/ theorem mvPolyEq_9 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K)
    (g : ι → K) (Q : MvPolynomial ι ℤ) : d (aeval g Q) = ∑ l, aeval g (pderiv l Q) * d (g l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval g (pderiv l (p * X i)) =
        (if i = l then aeval g p else 0) + g i * aeval g (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
/-- 化简左端为 0。 -/ theorem aevalEqZero_156 {K F ι : Type} [Field K] [CharZero K] [Field F] [Fintype ι]
    (z : Arithmetic.V.PtA K F) (d : Derivation ℚ K K) (g : ι → K) (hg : ∀ l, g l ∈ z.A)
    (torsionPoints : ∀ l, d (g l) ∈ z.A) (Q : MvPolynomial ι ℤ) (hQ : aeval g Q = 0) :
    ∑ l, z.val (d (g l)) * aeval (z.val ∘ g) (pderiv l Q) = 0 := by
  have hmem : ∀ l, d (g l) * aeval g (pderiv l Q) ∈ z.A := fun l =>
    z.A.mul_mem (torsionPoints l) (mvPolyEq_3 z g hg _).1
  calc ∑ l, z.val (d (g l)) * aeval (z.val ∘ g) (pderiv l Q)
      = ∑ l, z.val (d (g l) * aeval g (pderiv l Q)) := Finset.sum_congr rfl fun l _ => by
        rw [algMap2 z (torsionPoints l) (mvPolyEq_3 z g hg _).1, (mvPolyEq_3 z g hg _).2]
    _ = z.val (∑ l, d (g l) * aeval g (pderiv l Q)) := (algebraMapEqSum z _ _ fun l _ => hmem l).2.symm
    _ = 0 := by
        rw [show ∑ l, d (g l) * aeval g (pderiv l Q) = d (aeval g Q) by
          rw [mvPolyEq_9]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _, hQ, map_zero,
          valEqZero2]
/-- 由外延性得 N *ᵥ c = ∑ j, c j • N.col j。 -/ theorem colEq_6 {m n F : Type} [Fintype n] [Field F] (N : Matrix m n F) (c : n → F) :
    N *ᵥ c = ∑ j, c j • N.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
/-- 证明 r l = ∑ t, r (.inl t) * V t l。 -/ theorem inlEq_27 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {V : Matrix σ (σ ⊕ ν) F}
    (hT : Arithmetic.V.EffectiveForm.Tangent ρ x V) (r : σ ⊕ ν → F)
    (hr : ∀ i, ∑ l, r l * aeval x (pderiv l (ρ i)) = 0) (l : σ ⊕ ν) :
    r l = ∑ t, r (.inl t) * V t l := by
  obtain ⟨-, hdetAux, hV, hkerAux⟩ := hT
  set w : σ ⊕ ν → F := fun l => r l - ∑ t, r (.inl t) * V t l with hw
  have hwl : ∀ t, w (.inl t) = 0 := by
    intro t
    simp [hw, hV]
  have hwJ : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0 := by
    intro i
    have h2 : ∑ l, (∑ t, r (.inl t) * V t l) * aeval x (pderiv l (ρ i)) = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hkerAux]
    simp only [hw, sub_mul, Finset.sum_sub_distrib, hr i, h2, sub_zero]
  have hwr : (fun j => w (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hdetAux
    ext i
    have h := hwJ i
    rw [Fintype.sum_sum_type] at h
    simp only [hwl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h0 : w l = 0 := by
    cases l with
    | inl t => exact hwl t
    | inr j => exact congrFun hwr j
  exact sub_eq_zero.mp h0
/-- 选取 A 使 W * V = W.submatrix id e * A。 -/ theorem evalEqEval {m σ ν F : Type} [Fintype m] [Fintype σ] [DecidableEq σ] [Fintype ν] [Field F]
    {n : ℕ} (W : Matrix m σ F) (V : Matrix σ (σ ⊕ ν) F) (e : Fin n ↪ σ)
    (hV : ∀ s t, V s (.inl t) = if s = t then 1 else 0) (hrank : W.rank = n)
    (hind : LinearIndependent F (W.submatrix id e).col) :
    ∃ A : Matrix (Fin n) (σ ⊕ ν) F, W * V = W.submatrix id e * A ∧ A = A.submatrix id .inl * V ∧
      A.submatrix id (.inl ∘ e) = 1 := by
  classical
  have hspanA : Submodule.span F (Set.range (W.submatrix id e).col) =
      Submodule.span F (Set.range W.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rw [finrank_span_eq_card hind, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_cols, hrank]
  have hcol : ∀ b, ∃ c : Fin n → F, W.submatrix id e *ᵥ c = W.col b := by
    intro b
    have hb : W.col b ∈ Submodule.span F (Set.range (W.submatrix id e).col) :=
      hspanA ▸ Submodule.subset_span ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hb
    exact ⟨c, by rw [colEq_6, hc]⟩
  choose c hc using hcol
  have hinj : ∀ u v : Fin n → F, W.submatrix id e *ᵥ u = W.submatrix id e *ᵥ v → u = v := by
    intro u v huv
    have h0 : ∑ j, (u - v) j • (W.submatrix id e).col j = 0 := by
      rw [← colEq_6, Matrix.mulVec_sub, huv, sub_self]
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ h0 j)
  have hce : ∀ j, c (e j) = Pi.single j 1 := by
    intro j
    apply hinj
    rw [hc]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col_apply]
  let C : Matrix (Fin n) σ F := Matrix.of fun k b => c b k
  have hWEqSubmatrix : W = W.submatrix id e * C := by
    ext i b
    have h := congrFun (hc b) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, C, Matrix.col_apply] using h.symm
  have hSubmatrixEq : (C * V).submatrix id .inl = C := by
    ext k b
    simp [Matrix.mul_apply, hV]
  refine ⟨C * V, ?_, by rw [hSubmatrixEq], ?_⟩
  · conv_lhs => rw [hWEqSubmatrix]
    rw [Matrix.mul_assoc]
  · ext k j
    simp [Matrix.mul_apply, hV, C, hce, Pi.single_apply, Matrix.one_apply]
end LangCondCond_2
open LangCondCond_2 in
/-- 证明条件 LangCondCond_2。 -/ theorem hcoordSizeDim : LangCondCond_2 := by
  intro updateAux_19 hgateAux integralNormalizationAux F σ ν _ _ _ _ _ _ 𝒢 a X L ρ ξ V uniformPointsHbasisApply hσ hξ hρ hT
  classical
  obtain ⟨-, hcoord, hsum, -, -, hderAux, -⟩ := updateAux_19 F 𝒢 a X L
  have hX : 2 ≤ X := uniformPointsHbasisApply.2.2.1
  have hSizeDimEq_2 : 𝒢.MidMask a X L 2 := 𝒢.sizeDim (by norm_num) uniformPointsHbasisApply
  have hDimEqBy_4 : 𝒢.MidMask a X (L + dimA a 2) 2 := by
    refine ⟨uniformPointsHbasisApply.1, uniformPointsHbasisApply.2.1.trans (Nat.le_add_right _ _), hX, fun H hH hs => uniformPointsHbasisApply.2.2.2 H hH ?_⟩
    refine sizeAux_2 (by omega) le_rfl (sizeBound_2 ?_) hs
    have : 2 * dimA a 2 ≤ dimA a 3 := dimBound_6 a 2
    omega
  have hbalanced : ∀ k i, 𝒢.CoeffEvalH X L (𝒢.D k (𝒢.T i)) := (hcoord hX).1.2
  have aevalAux_89 : ∀ k l, 𝒢.CoeffEvalH X (L + dimA a 2) (𝒢.D k (ξ l)) := fun k l =>
    hderAux (ξ l) (𝒢.D k) hSizeDimEq_2 (hξ l) (hbalanced k)
  let col : σ → Fin 𝒢.s → 𝒢.K := fun b k => 𝒢.D k (ξ (.inl b))
  obtain ⟨S, hAlgIndependentSubtype, hExistsMaxImageCard⟩ := exists_maximal_linearIndepOn 𝒢.K col
  let eqv : Fin (card S) ≃ S := (Fintype.equivFin S).symm
  let e : Fin (card S) ↪ σ := ⟨fun j => (eqv j : σ), fun j k h => eqv.injective (Subtype.ext h)⟩
  have hrange : Set.range e = S := by
    ext b
    constructor
    · rintro ⟨j, rfl⟩
      exact (eqv j).2
    · intro hb
      refine ⟨eqv.symm ⟨b, hb⟩, ?_⟩
      show ((eqv (eqv.symm ⟨b, hb⟩) : S) : σ) = b
      simp
  have hind : LinearIndependent 𝒢.K (col ∘ e) := hAlgIndependentSubtype.comp eqv eqv.injective
  have hColEqBy : ∀ b, col b ∈ Submodule.span 𝒢.K (Set.range (col ∘ e)) := by
    intro b
    rw [Set.range_comp, hrange]
    by_cases hb : b ∈ S
    · exact Submodule.subset_span ⟨b, hb, rfl⟩
    · obtain ⟨c, hc, hmem⟩ := hExistsMaxImageCard b hb
      exact (Submodule.smul_mem_iff _ hc).mp hmem
  have hy : AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) := ((integralNormalizationAux F 𝒢 _ (ξ ∘ .inl ∘ e)).1).mpr hind
  let M : Matrix (Fin 𝒢.s) σ 𝒢.K := Matrix.of fun k b => col b k
  have hRankEqCard_2 : M.rank = card S := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have h : Submodule.span 𝒢.K (Set.range M.col) = Submodule.span 𝒢.K (Set.range (col ∘ e)) :=
      le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hColEqBy b))
        (Submodule.span_mono (Set.range_comp_subset_range _ _))
    rw [h, finrank_span_eq_card hind, Fintype.card_fin]
  have hSubmatrixEqCard_2 : (M.submatrix id e).rank = card S := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hind).trans (Fintype.card_fin _)
  obtain ⟨hrk, -, -⟩ := hgateAux F 𝒢 a X (L + dimA a 2) hDimEqBy_4
  have hcard : card (Fin (card S)) ≤ a := by
    rw [Fintype.card_fin]
    exact (Fintype.card_subtype_le _).trans hσ
  set R := 𝒢.mvPIffEval 𝒢.D ξ with hSmEqMaxSm
  have hSubmatrixEqCard_3 : (R.submatrix id .inl).rank = card S := by
    exact (hrk _ _ M hσ fun k b => aevalAux_89 k (.inl b)).trans hRankEqCard_2
  have hSubmatrixEqCard : ((R.submatrix id .inl).submatrix id e).rank = card S := by
    exact (hrk _ _ (M.submatrix id e) hcard fun k j => aevalAux_89 k (.inl (e j))).trans hSubmatrixEqCard_2
  have hLinearIndependentEqBy_13 : LinearIndependent F ((R.submatrix id .inl).submatrix id e).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, hSubmatrixEqCard]
  have hREqSubmatrix : R = R.submatrix id .inl * V := by
    ext k l
    rw [Matrix.mul_apply]
    exact inlEq_27 hT (R k) (fun i => aevalEqZero_156 𝒢.z (𝒢.D k) ξ
      (fun l => (hξ l).1) (fun l => (aevalAux_89 k l).1) (ρ i) (hρ i)) l
  obtain ⟨A, hfac, hstrictImpl, hMatrixNonneg⟩ := evalEqEval (R.submatrix id .inl) V e hT.2.2.1 hSubmatrixEqCard_3 hLinearIndependentEqBy_13
  have hP : ∀ i, ∃ Q : MvPolynomial (Option (Fin (card S))) ℤ, i ∉ Set.range e →
      MatDer X (size (L + dimA a 2)) Q ∧
      aeval (fun o : Option (Fin (card S)) => o.elim (ξ (.inl i)) (ξ ∘ .inl ∘ e)) Q = 0 ∧
      aeval (fun o : Option (Fin (card S)) => 𝒢.z.val (o.elim (ξ (.inl i)) (ξ ∘ .inl ∘ e)))
        (pderiv none Q) ≠ 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hColEqBy i)
    have hexpAux : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) g, d g = ∑ k, d (𝒢.T k) * 𝒢.D k g := by
      intro d g
      conv_lhs => rw [hsum d]
      simp
    have hcoefA : ∀ k, 𝒢.D k (ξ (.inl i)) = ∑ j, c j * 𝒢.D k (ξ (.inl (e j))) := by
      intro k
      have h := congrFun hc k
      simpa [col, Finset.sum_apply] using h.symm
    have hd : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ j, d ((ξ ∘ .inl ∘ e) j) = 0) → d (ξ (.inl i)) = 0 := by
      intro d hdj
      rw [hexpAux d]
      simp_rw [hcoefA, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := hdj j
      simp only [Function.comp_apply] at h
      rw [hexpAux d] at h
      rw [show ∑ k, d (𝒢.T k) * (c j * 𝒢.D k (ξ (.inl (e j)))) =
          c j * ∑ k, d (𝒢.T k) * 𝒢.D k (ξ (.inl (e j))) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, h, mul_zero]
    obtain ⟨Q, hQs, hAevalGtElim, hNatDegreeLeN_2⟩ := (integralNormalizationAux F 𝒢 _ (ξ ∘ .inl ∘ e)).2 a X L (ξ (.inl i)) hSizeDimEq_2 hy
      (fun j => hξ (.inl (e j))) (hξ _) hd
    exact ⟨Q, fun _ => ⟨hQs, hAevalGtElim, hNatDegreeLeN_2⟩⟩
  choose P hP using hP
  refine ⟨card S, e, P, A, (R.submatrix id .inl).submatrix id e, hy, hREqSubmatrix.trans hfac, hSubmatrixEqCard, hstrictImpl,
    hMatrixNonneg, ?_⟩
  intro i hi c x
  obtain ⟨hQs, hAevalGtElim, hNatDegreeLeN_2⟩ := hP i hi
  let g : Option (Fin (card S)) → 𝒢.K := fun o => ξ (c o)
  have hg : g = fun o => o.elim (ξ (.inl i)) (ξ ∘ .inl ∘ e) := by
    funext o
    cases o <;> rfl
  have hgA : ∀ o, g o ∈ 𝒢.z.A := fun o => (hξ (c o)).1
  have hg0 : aeval g (P i) = 0 := by rw [hg]; exact hAevalGtElim
  have hxc : x ∘ c = 𝒢.z.val ∘ g := rfl
  refine ⟨hQs, ?_, ?_, ?_⟩
  · rw [hxc, ← (mvPolyEq_3 𝒢.z g hgA (P i)).2, hg0, valEqZero2]
  · rw [hxc, hg]
    exact hNatDegreeLeN_2
  · intro k
    have hw : (R.submatrix id .inl).submatrix id e *ᵥ
        (fun k => ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o)) = 0 := by
      funext k'
      have h0 := aevalEqZero_156 𝒢.z (𝒢.D k') g hgA (fun o => (aevalAux_89 k' (c o)).1) (P i) hg0
      have hR' : ∀ o, 𝒢.z.val (𝒢.D k' (g o)) =
          ∑ k, (R.submatrix id .inl).submatrix id e k' k * A k (c o) := by
        intro o
        rw [← Matrix.mul_apply, ← hfac, ← hREqSubmatrix, hSmEqMaxSm]
        rfl
      simp only [hR', Finset.sum_mul] at h0
      rw [Finset.sum_comm] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [hxc]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h0
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    exact Fintype.linearIndependent_iff.mp hLinearIndependentEqBy_13 _ (by rw [← colEq_6]; exact hw) k
end Arithmetic.V.SharpForm
end
end

/- P.M33484 -/
section
namespace Arithmetic.V.SharpForm
open AbcStatement (tower)
namespace TowerCondCond_3
/-- 给出 Nat.log 2 (arithmeticAux_35 a β) 的等价表达式。 -/ theorem logEqPow_2 (a β : ℕ) : Nat.log 2 (arithmeticAux_35 a β) = (a + 11) ^ 163 * (β + 1) :=
  Nat.log_pow (by norm_num) _
/-- 给出 arithmeticExplicitInequalities_2 a β 的等价表达式。 -/ theorem powEq_251 (a β : ℕ) :
    arithmeticExplicitInequalities_2 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [arithmeticExplicitInequalities_2, logAux_15, logEqPow_2, ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = R
  rw [show 32 ^ (0 + 2) * (R + 6) * 4 = 4096 * (R + 6) by ring]
/-- 证明 dimA (2 ^ l) 9 ≤ 2 ^ (9 * (l + 11))。 -/ theorem dimLePow_5 (l : ℕ) : dimA (2 ^ l) 9 ≤ 2 ^ (9 * (l + 11)) := by
  have h : 1000 * (2 ^ l + 1) ≤ 2 ^ (l + 11) := by
    have h1 := Nat.one_le_two_pow (n := l)
    have h2 : (2 : ℕ) ^ 11 = 2048 := by norm_num
    rw [pow_add, h2]
    omega
  rw [dimA, mul_comm 9, pow_mul]
  exact Nat.pow_le_pow_left h 9
/-- 估计 depth a β 的上界。 -/ theorem depthLeMin (hM : LogFinInfCond) (a β : ℕ) :
    depth a β ≤ 2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) := by
  rw [depth, powEq_251, pow_add]
  refine Nat.mul_le_mul (dimLePow_5 _) ?_
  have h := hM.2 (a ^ 2 + 1) (2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)))
  rwa [Nat.log_pow (by norm_num), show a ^ 2 + 1 + 1 = a ^ 2 + 2 by ring] at h
/-- 以 10 ^ 4 * (a + 1) ^ 3 作为左端的上界。 -/ theorem powStrictBound_137 (a : ℕ) :
    24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3) < 10 ^ 4 * (a + 1) ^ 3 := by
  nlinarith [Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]
/-- 以 2 ^ (10 ^ 4 * (a + 1) ^ 3) 作为左端的上界。 -/ theorem powStrictBound_107 (a : ℕ) :
    2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) := by
  have hx : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have e5 : 2 ^ (a + 5) = 2 ^ (a + 1) * 16 := by ring
  have subNeZero : 2 ^ (2 * a + 10) = 2 ^ (a + 1) * 2 ^ (a + 1) * 256 := by ring
  have e3A : 2 ^ (2 * a + 3) = 2 ^ (a + 1) * 2 ^ (a + 1) * 2 := by ring
  have h1 : a + 11 ≤ 2 ^ (a + 5) := by rw [e5]; omega
  have h2 : 100 * (a ^ 2 + 2) ≤ 2 ^ (2 * a + 10) := by
    rw [subNeZero]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h3 : 2 * a ^ 2 + 2 ≤ 2 ^ (2 * a + 3) := by
    rw [e3A]
    generalize 2 ^ (a + 1) = x at hx ⊢
    nlinarith [Nat.mul_le_mul hx.le hx.le]
  have h4 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) ≤ 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2))) := by
    rw [pow_mul 2]; exact Nat.pow_le_pow_left h2 _
  have h5 : (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10 ≤
      2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) := by
    have h6Aux := Nat.one_le_two_pow (n := (2 * a + 10) * (10 * (a ^ 2 + 2)))
    have h7 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [pow_add, h7]
    omega
  have h8Aux : (a + 11) ^ 652 ≤ 2 ^ ((a + 5) * 652) := by
    rw [pow_mul]; gcongr
  calc 2 ^ 24 * (a + 11) ^ 652 * ((100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) + 10) * (2 * a ^ 2 + 2)
      ≤ 2 ^ 24 * 2 ^ ((a + 5) * 652) * 2 ^ ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) * 2 ^ (2 * a + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h8Aux) h5) h3
    _ = 2 ^ (24 + (a + 5) * 652 + ((2 * a + 10) * (10 * (a ^ 2 + 2)) + 4) + (2 * a + 3)) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ < 2 ^ (10 ^ 4 * (a + 1) ^ 3) := Nat.pow_lt_pow_right (by norm_num) (powStrictBound_137 a)
/-- 估计 (9 * (l + 11) + M * (l + 3)) * q + l 的上界。 -/ theorem expStrictBound_2 {R l M q A c B : ℕ} (hR : 1 ≤ R) (hl : l = 4096 * (R + 6)) (hq : 1 ≤ q)
    (hA : R ≤ A * c) (hB : 2 ^ 24 * A * (M + 10) * q < B) (hc : 1 ≤ c) :
    (9 * (l + 11) + M * (l + 3)) * q + l < B * c := by
  have e2 : l ≤ q * (l + 11) := by nlinarith
  have e3A : M * (l + 3) * q ≤ M * (l + 11) * q := by gcongr; norm_num
  have e4 : l + 11 ≤ 2 ^ 24 * (A * c) := by
    generalize A * c = y at hA
    omega
  calc (9 * (l + 11) + M * (l + 3)) * q + l
      ≤ (M + 10) * q * (l + 11) := by nlinarith
    _ ≤ (M + 10) * q * (2 ^ 24 * (A * c)) := Nat.mul_le_mul_left _ e4
    _ = 2 ^ 24 * A * (M + 10) * q * c := by ring
    _ < B * c := Nat.mul_lt_mul_of_pos_right hB hc
/-- 以 2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1) 作为左端的上界。 -/ theorem addStrictBound_5 (a β : ℕ) :
    (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
      (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)) *
        (2 * a ^ 2 + 2) + 4096 * ((a + 11) ^ 163 * (β + 1) + 6) <
      2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1) := by
  have hR : 1 ≤ (a + 11) ^ 163 * (β + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hA : (a + 11) ^ 163 * (β + 1) ≤ (a + 11) ^ 652 * (β + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  exact expStrictBound_2 hR rfl (by omega) hA (powStrictBound_107 a) (Nat.succ_pos β)
/-- 估计 depthAux_12 a β 的上界。 -/ theorem powStrictBound_56 (hM : LogFinInfCond) (a β : ℕ) :
    depthAux_12 a β < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
  calc depthAux_12 a β
      ≤ (2 ^ (9 * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 11) +
          (100 * (a ^ 2 + 2)) ^ (10 * (a ^ 2 + 2)) * (4096 * ((a + 11) ^ 163 * (β + 1) + 6) + 3)))
            ^ (2 * a ^ 2 + 2) * 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
        rw [depthAux_12, powEq_251]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (depthLeMin hM a β) _)
    _ < 2 ^ (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1)) := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_lt_pow_right (by norm_num) (addStrictBound_5 a β)
/-- 估计 (a + 11) ^ 163 * (β + 1) 的上界。 -/ theorem powStrictBound_87 (hM : LogFinInfCond) (a β : ℕ) : (a + 11) ^ 163 * (β + 1) < depthAux_12 a β := by
  have hpos : 0 < depth a β :=
    Nat.mul_pos (dimPos _ _) (hM.1 _ _ _ _ le_rfl le_rfl).2.2.2.2.1
  have hR : ∀ R : ℕ, R ≤ 4096 * (R + 6) := fun R => by nlinarith
  calc (a + 11) ^ 163 * (β + 1) ≤ 4096 * ((a + 11) ^ 163 * (β + 1) + 6) := hR _
    _ < arithmeticExplicitInequalities_2 a β := by rw [powEq_251]; exact Nat.lt_two_pow_self
    _ ≤ depthAux_12 a β := by
        rw [depthAux_12]; exact Nat.le_mul_of_pos_left _ (pow_pos hpos _)
/-- 证明 2 ^ R * (1 + 2 ^ size L) ≤ tower 4 T。 -/ theorem sqrtBound_3 {R L T : ℕ} (injectiveAlgebraMap_25 : R < L) (hLogBd47 : L < 2 ^ T) : 2 ^ R * (1 + 2 ^ size L) ≤ tower 4 T := by
  have hRs : R + 1 ≤ size L := injectiveAlgebraMap_25.trans_le (szBd3 L)
  have hs : 1 + 2 ^ size L ≤ 2 ^ (size L + 1) := by
    have := Nat.one_le_two_pow (n := size L); rw [pow_succ]; omega
  have h2s : size L + size L = 2 ^ (2 ^ L + 1) := by rw [size, pow_succ]; ring
  have hL1Aux : 2 ^ L + 1 ≤ 2 ^ 2 ^ T :=
    calc 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
          have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hLogBd47
  calc 2 ^ R * (1 + 2 ^ size L) ≤ 2 ^ R * 2 ^ (size L + 1) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (R + 1 + size L) := by rw [← pow_add, add_comm (size L) 1, ← add_assoc]
    _ ≤ 2 ^ (size L + size L) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ 2 ^ (2 ^ L + 1) := by rw [h2s]
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ T :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hL1Aux)
    _ = tower 4 T := rfl
end TowerCondCond_3
open TowerCondCond_3 in
/-- 证明条件 TowerCondCond_3。 -/ theorem sqrtBound_22 : TowerCondCond_3 := by
  intro hM a β
  have hLogBd47 := powStrictBound_56 hM a β
  have injectiveAlgebraMap_25 := powStrictBound_87 hM a β
  rw [arithmeticAux_35, towerAux]
  exact sqrtBound_3 injectiveAlgebraMap_25 hLogBd47
end Arithmetic.V.SharpForm
end

/- P.M63456 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm
open Fintype (card)
namespace TowerCondCond_4
variable {σ ν μ F : Type}
/-- 证明 pderiv (.inr l') (dualNum3 R l) = 0。 -/ theorem pderivEqZero_19 [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (dualNum3 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all
/-- 化简左端为 dualNum3 R (k l)。 -/ theorem renameEqDualNumber (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (dualNum3 (R ∘ k) l) = dualNum3 R (k l) := by
  simp only [dualNum3, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]
/-- 证明两侧 aeval 的值相同。 -/ theorem aevalEq_685 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (dualNum3 (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (dualNum3 R (k l))) := by
  rw [← renameEqDualNumber R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]
/-- 给出 of 的计算公式。 -/ theorem matrixEq_1135 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (dualNum3 (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (dualNum3 R (k i))) := by
  ext i j
  rw [Matrix.of_apply, aevalEq_685 R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, pderivEqZero_19 R (hk.ne (Ne.symm hij)), map_zero]
/-- 证明条件 Tangent。 -/ theorem tangentGt_5 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : Tangent (dualNum3 R) x v) :
    Tangent (dualNum3 (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, hdetAux, hvAux, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (dualNum3 R l)) ≠ 0 := by
    have := matrixEq_1135 R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (dualNum3 R i))) = _ from this,
      Matrix.det_diagonal] at hdetAux
    exact fun l => Finset.prod_ne_zero_iff.1 hdetAux l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => hvAux s t, fun s l => ?_⟩
  · rw [← aeval_rename, renameEqDualNumber]
    exact h0 (k l)
  · rw [matrixEq_1135 R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have hNeA : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [pderivEqZero_19 R hNeA, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (aevalEq_685 R hk x m l)
/-- 证明 x (I s) 非零。 -/ theorem valueNeZero_235 [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : matrixDet_3 x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])
/-- 证明条件 InfinitePlaceFinitePlaceCond_2 x v c。 -/ theorem hrangeInl [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : InfinitePlaceFinitePlaceCond_2 (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : InfinitePlaceFinitePlaceCond_2 x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), matrixDet_3 x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := valueNeZero_235 x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb
end TowerCondCond_4
open TowerCondCond_4 in
/-- 证明条件 TowerCondCond_4。 -/ theorem dsimpFinrank : TowerCondCond_4 := by
  intro cardCond_62 injectiveId injectiveId_2 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with hJA
  have hJ0Aux : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have oneLeExpExp : 0 < arithmeticAux_35 m β := by unfold arithmeticAux_35; positivity
  have hE : 2 ^ size (depthAux_12 m β) ≤ towerAux m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ oneLeExpExp).trans (injectiveId_2 m β))
  by_cases transcendentalAlgebraMap_9 : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := transcendentalAlgebraMap_9
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at transcendentalAlgebraMap_9
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : CardFinrankCond m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      tangentGt_5 R hk x v hT⟩
    rintro (i | j)
    · exact transcendentalAlgebraMap_9 i
    · exact (e j).2
  have hN : (arithmeticAux_35 m β : ℝ) * (1 + ((2 ^ size (depthAux_12 m β) : ℕ) : ℝ)) ≤ towerAux m β := by
    exact_mod_cast injectiveId_2 m β
  have evalEqNatDegree : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases hbig : ((2 ^ size (depthAux_12 m β) : ℕ) : ℝ) ≤ J
  · rcases cardCond_62 F σ m β _ (R ∘ k) _ _ hP hbig with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := hrangeInl x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ towerAux m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := hrangeInl x v hx _ (injectiveId F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (arithmeticAux_35 m β : ℝ) * (1 + J) at h1
    have h2 : (arithmeticAux_35 m β : ℝ) * (1 + J) ≤ arithmeticAux_35 m β * (1 + ((2 ^ size (depthAux_12 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
end Arithmetic.V.SharpForm
end
end

end
