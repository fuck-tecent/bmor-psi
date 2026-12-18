import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps10
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps11
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps2
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps5
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps6
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps8
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps9
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics4
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations7
import Conjectures.Goldbach.AlreadFieldsGeneral.UniformEffectiveAlgebra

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

/- P.M12978 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample
/-- 由depMax_3推出PrimeDepCond_14等条件同时成立。 -/
theorem depMax_2 :
    PrimeDepCond_14 ∧ PrimeSubfieldCond_20 ∧ PrimeNeZeroCond_58 ∧ PrimeNeZeroCond_57 ∧ ComparisonConstantDiagonalCond ∧ ComparisonConstantDiagonalCond_2 ∧
      ArithCond_53 :=
  ⟨DepWittVector_2.depSubfieldGoalOf, MatAlg.mulPosIffOfPosLeftPos, depHZDepTransport, DepFact_2.arithAllDegreesForm_49, arithAllDegreesForm_61,
    depMax_3, DepFrobenius.hzeroDepDepHcont⟩
end Arithmetic.AllDegreesForm.DyadSample
end

/- P.M59375 -/
/- 用阿廷–哈塞指数及其整性研究维特向量的加法。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeep
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo DyadSample DyadSample.DepFrobenius
open E.ConstantFamilyCore in
/-- 由cardBd2推出该结论。 -/
theorem cardBoundCount : DepConstantFamilyCond :=
  have cardBd2 : DepElimInrCond := evalBoundDep_3 unfoldAddMul
  have count : DepGeneralPositionCond := cardBoundDep cardBd2
  have total : DepDepCondCond_4 := depCount_2 (evalBoundDep unfoldAddMul)
  have existsAlgebraicIndepOnInjective : DepMaxCond_2 := totDep total (depCount (evalBoundDep_2 unfoldAddMul))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := depMax_2
  depHmarked h₃ (hzeroDep (depHcont_2 h₁ h₂ h₃ h₄ depRep depHcont depValuationEq depElimInr)
    depKey depWeight depMemFilter
    (h₆ depGeneralPosition (h₅ existsAlgebraicIndepOnInjective cardBd2 count) (depWide existsAlgebraicIndepOnInjective cardBd2 count) (depSubm_3 existsAlgebraicIndepOnInjective total count) existsAlgebraicIndepOnInjective total))
/-- 由线性关系推出所需的s存在。 -/
theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeA : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : UFRep, s.A ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittField p) {V : Type}
      (y : V → ι → WittField p), FibreTransport ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → OrthonormalCond (Matrix.of w) → E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s := by
  have hnum : E.ConstantFamilyCore.ComparisonConstantMaxCond := E.ConstantFamilyCore.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamilyCore.maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamilyCore.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamilyCore.sgEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamilyCore.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialAux_120⟩ := E.ConstantFamilyCore.maxNonneg.2 (E.ConstantFamilyCore.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamilyCore.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamilyCore.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := cardBoundCount dep n k hNeA hDepPos_3 hk (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) hε0 hSubMemPow hDep_5 polynomialAux_120
    (E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxSqrt_2 (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxMaxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxMaxSqrt_2 (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamilyCore.comparisonConstantCore (E.ConstantFamilyCore.sgEval dep) n k : ℝ) ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamilyCore.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k), E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k / E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k : ℝ) *
      (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k / E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamilyCore.comparisonConstantCore (E.ConstantFamilyCore.sgEval dep) n k *
          (E.ConstantFamilyCore.maxMaxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamilyCore.comparisonConstantCore (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.KeepKeep
end
end

/- P.M46914 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
/-- 由hqNatCastNeZero推出MatrixSubCond。 -/
theorem subEqGrpOver : MatrixSubCond :=
  hqNatCastNeZero (ElimCondValuationCond.divisorsBoundMatrixEq (ElimCondValuationCond.grpOverSubmSystem ElimCondValuationCond.subEq_23)) (ElimCondValuationCond.evalDistinctMulLeMulOfNonnegLeft ElimCondValuationCond.degEqEquivFin)
    (ElimCondValuationCond.cutDirectSumSubms ElimCondValuationCond.degEqEquivFin)
    (ElimCondValuationCond.submSystemSub_15 (ElimCondValuationCond.matrixGrpOver ElimCondValuationCond.subEq_23)
        (ElimCondValuationCond.castRingHomMatrix ElimCondValuationCond.subEq_23) ElimCondValuationCond.degEqEquivFin)
    (ElimCondValuationCond.unfoldTsumCongrMap (ElimCondValuationCond.grpOver_4 ElimCondValuationCond.subEq_23))
/-- 由subEqGrpOver推出PrimesLogCond_2。 -/
theorem arithAllDegreesForm_18 : PrimesLogCond_2 := oneBoundOneLePow (subDirectSumSubms_2 subEqGrpOver submSystemInf_2) lamDegEq
/-- 由gamSumEmpty推出LogDegCond_2。 -/
theorem arithAllDegreesForm_27 : PadicValIntENNReal.LogDegCond_2 := PadicValIntENNReal.gamSumEmpty arithAllDegreesForm_18
/-- 由detCastDet推出该结论。 -/
theorem arithAllDegreesForm_32 : InjectiveSupportMonomialCond := detCastDet
/-- 由fiberSumMap推出LogFinrankLogCond。 -/
theorem finAux_9 : LogFinrankLogCond :=
  fiberSumMap finAux_10 integralFinsetSumIntegrable submSystemSub_10 matrixFinCases logLogBound arithAllDegreesForm_18
/-- 由valueNonnegUnit推出PrimesBelowCond。 -/
theorem injInjective_4 : PrimesBelowCond :=
  valueNonnegUnit pairwiseSubDivisibility subNonnegTransGe distLeRange injInjective_2 arithAllDegreesForm_18
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end

/- P.M89444 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
  Arithmetic.AllDegreesForm.ColumnAxioms
namespace PrimesBelowCond_2
variable {A : SmMask}
/-- 改写后证明RLat.rel的上界。 -/
private theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E')
    (s q : A.psIdl) (e : ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, π.rkBd q) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), (q : A.F)) e))) ≤
          FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, q) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.rank_red π (E.sections e),
    ← FMS.relEqSub (SubBigOperators.DataResCond.resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 化简后证明E.saMvP。 -/
private theorem extIffInt {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E')
    {s q : A.psIdl} (hs : E'.saMvP (π.rkBd s, π.rkBd q)) : E.saMvP ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int
/-- 由多项式不等式推出距离的上界。 -/
private theorem distLeRange {k : ℕ} (E : A.B.SuppDeg k) (π : A.prodMes) (E' : BinFm.Data (A.rkBd π).M k)
    (s q : A.psIdl)
    (h : E.ResH π E') (hs' : E'.saMvP (π.rkBd s, π.rkBd q)) :
    dist (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) (E'.rHBd (π.rkBd s, π.rkBd q)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
          (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  have hp := extIffInt E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, π.rkBd q)) 1 E.sumR :=
    suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) 1 E.sumR :=
    suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, π.rkBd q)).mom1 =
      (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _ fun a => RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR,
        RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s q _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
/-- 逐点验证D.saMvP等条件同时成立。 -/
private theorem matMatIdEq {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ}
    (D : BinFm.Data M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.saMvP p) : D.saMvP (c • p) ∧ D.rHBd (c • p) = D.rHBd p := by
  have off : D.saMvP (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [BinFm.Data.degNeEval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.stepVarEq off, ← D.stepVarEq hp]
  exact L2F.ext (funext fun a => (D.saturatedHull (D.sectionAt a)).matMatIdEq p hc)
end PrimesBelowCond_2
open PrimesBelowCond_2
/-- 由多项式不等式推出PrimesBelowCond_2。 -/
theorem valueNonnegUnit_2 : PrimesBelowCond_2 := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast PrimesBelowCond.rangeInclusionCast C
  refine ⟨PrimesBelowCond.intCoeff C.E, PrimesBelowCond.imageSubsetLhs C.E,
    ⟨PrimesBelowCond.valNonneg65 SubBigOperators.subNonnegTransGe C.E,
        PrimesBelowCond.sumLeDim SubBigOperators.subNonnegTransGe C.E⟩,
    ⟨PrimesBelowCond.valueNonneg_130 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (PrimesBelowCond.logBound_128 SubBigOperators.arithAllDegreesForm_18 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := SubBigOperators.pairwiseSubDivisibility A C P hP
  have hE := hex.choose_spec
  have hFinrankBoundEqPair : P.rkBd (Q : A.psIdl) = (Q : AlgClosZMod P.1) := by simp [Pair.rkBd]
  have hc : (Q : AlgClosZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hFinrankBoundEqCoeff_2 : P.rkBd s = (Q : AlgClosZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hPowEq_337 : (Q : AlgClosZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : AlgClosZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
  set s' : A.psIdl := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.psIdl) * s with hsAux_2
  have hFinrankBoundEqCoeff : P.rkBd s' = σ.coeff 0 := by
    rw [hsAux_2, map_mul, map_natCast, hFinrankBoundEqCoeff_2, Nat.cast_pow, ← mul_assoc, hPowEq_337, one_mul]
  have hTop4 : hex.choose.saMvP (P.rkBd s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [BinFm.Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, hFinrankBoundEqCoeff, sub_eq_add_neg] using hu
  have hptAux : (P.rkBd s, P.rkBd (Q : A.psIdl)) = (Q : AlgClosZMod P.1) • (P.rkBd s', (1 : AlgClosZMod P.1)) := by
    rw [hFinrankBoundEqCoeff, hFinrankBoundEqCoeff_2, hFinrankBoundEqPair]
    simp [Prod.smul_mk]
  obtain ⟨hCanonicalHeightsFinrankBound, canonicalHeights_26⟩ := matMatIdEq hex.choose (P.rkBd s', 1) hc hTop4
  rw [← hptAux] at hCanonicalHeightsFinrankBound canonicalHeights_26
  have d := distLeRange C.E P hex.choose s (Q : A.psIdl) hE hCanonicalHeightsFinrankBound
  have hres : onePointSubfield_2 σ = onePointSubfield_2 (P.2 s') := by
    simp only [onePointSubfield_2]
    rw [← hFinrankBoundEqCoeff]
    rfl
  have powLeDist := SubBigOperators.injInjective_2 A C P hex.choose s' hE inj hTop4
  rw [hres, powLeDist, ← canonicalHeights_26, PrimesBelowCond.rangeEq_46 C.E hex, ← rr]
  simpa [arFm2] using d
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace SubmSystemSubCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
/-- 整理多项式得C.E.degNeEval恒等式。 -/
theorem algebraMapEq_21 (C : A.SaturatedFil k R H N z) (v : Fin k) (a b : A.F) : C.E.degNeEval v (a, b) =
    a - (N v : A.F) * b := by
  simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal]
  ring
/-- 改写后证明C.E.saMvP。 -/
theorem outsidePartL (C : A.SaturatedFil k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.saMvP ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [algebraMapEq_21, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 改写后证明C.E.saMvP。 -/
theorem extIffLinearCombination (C : A.SaturatedFil k R H N z) {a b : A.F} (hp : C.E.saMvP (a, b)) : C.E.saMvP (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [algebraMapEq_21] at h ⊢
    linear_combination -h
/-- 化简后证明C.E.sumR恒等式。 -/
theorem mulEq_120 (C : A.SaturatedFil k R H N z) : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
/-- 改写后证明mvPolyFractionRing恒等式。 -/
theorem supportMonomialEq_22 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) e) = BinFm.monomialRow ((s : A.F), (Q : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat69]
  simp
/-- 改写后证明mvPolyFractionRing恒等式。 -/
theorem supportMonomialEq_15 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e) = BinFm.linMat (Q : A.F) (-(s : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat130]
  simp
/-- 改写后证明A.IsFinGenerated。 -/
theorem fin (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : A.IsFinGenerated (C.E.rHBd p) := by
  rw [← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1
/-- 改写后证明BinFm.IntStep。 -/
theorem mulGeVal (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    BinFm.IntStep (C.E.rHBd p) (k * R) := by
  rw [← C.E.stepVarEq hp, ← mulEq_120 C]
  exact C.E.oneInfty hp.1
/-- 改写后证明C.E.rHBd恒等式。 -/
theorem eNNRealLeBall (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : (C.E.rHBd p).mom1 = ∑ v,
    (z v).mom1 := by
  rw [← C.E.stepVarEq hp, C.E.sum3 hp.1]
  simp [C.lab]
/-- 改写后证明交恒等式。 -/
theorem idealEqRH (C : A.SaturatedFil k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) := by
  have hp := outsidePartL C hs hQ
  rw [supportMonomialEq_22, supportMonomialEq_15, BinFm.smsSub2 hp.1, ← C.E.comapSmId5 (extIffLinearCombination C hp) j,
      SMS.Sub.comapEqSub,
    inf_comm]
/-- 由整数约束推出和式恒等式。 -/
theorem suppEqStep (C : A.SaturatedFil k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) =
      (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := outsidePartL C hs hQ
  have idx : C.E.sectionAt ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [BinFm.Data.sectionAt, mulEq_120, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [arFm2, C.E.stepEqComapNe hp, supportMonomialEq_22]
  exact congrArg (fun e => (C.E.sections e).map (BinFm.monomialRow ((s : A.F), (Q : A.F)) e)) idx.symm
/-- 用归纳法证明属于Finset.range。 -/
private theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
/-- 整理多项式得属于Finset.range。 -/
theorem rangeEqPow_10 (C : A.SaturatedFil k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank
        ((C.E.rHBd p).step ((k * R : ℕ) - (j : ℝ)))) =
      radius (C.E.rHBd p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.range12 hp.1, C.E.stepVarEq hp, mulEq_120 C]
  rw [(mulGeVal C hp).powEqRk, A.mass, mul_one, Finset.sum_sub_distrib, range26,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring
end SubmSystemSubCond_3
/-- 由hs推出SubmSystemSubCond_3。 -/
theorem finAux_8 : SubmSystemSubCond_3 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := SubmSystemSubCond_3.outsidePartL C hs hQ
  ⟨SubmSystemSubCond_3.fin C hp, SubmSystemSubCond_3.mulGeVal C hp, SubmSystemSubCond_3.eNNRealLeBall C hp,
    fun j => ⟨SubmSystemSubCond_3.idealEqRH C hs hQ j, SubmSystemSubCond_3.suppEqStep C hs hQ j⟩, SubmSystemSubCond_3.rangeEqPow_10 C hp⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open Polynomial Matrix
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF.BinFm
/-- 用外延性验证乘积恒等式。 -/
private theorem matrixEq_674 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    symMat g (e + 1) * linMat α β e =
      linMat (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symMat g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * rowPoly g 0 + C β * rowPoly g 1 := by
    simp only [rowPoly, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) * symMat g e) i j =
      (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) *ᵥ
        ValNat.prodGt e (rowPoly g 0 ^ (j : ℕ) * rowPoly g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [mat30 (α * g 0 0 + β * g 1 0), hl, hc,
    ValNat.matEqProdGt _ (ValNat.matLtE g j), suppEqSucc]
  simp only [symMat, ValNat.prodGt, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun p : R[X] => p.coeff i) (by ring)
/-- 用外延性验证IsCoprimeMatrixCond。 -/
theorem matrixMatrix_7 : IsCoprimeMatrixCond := by
  intro R _ s Q hSMemQ
  obtain ⟨u, v, huv⟩ := hSMemQ
  refine ⟨fun e => symMat !![v, s; -u, Q] e, fun e => symMat !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← matE16, hg, matEqOne3]
  · rw [mat38]
    simp
  · rw [matrixEq_674]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace PrimesIntegralEqCond_7
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subE2, top]
  exact mul_eq_zero_of_right _ hn
/-- 改写后证明degLog为零。 -/
theorem degLogEqZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) :
    degLog A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero5 A q n, mul_zero, add_zero]
  exact A.degEqZero
/-- 改写后证明degLog为零。 -/
theorem degLogEqZero (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    degLog A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero4 A q hn, mul_zero, add_zero]
  exact A.degEqZero2
/-- 整理多项式得A.logAux_2恒等式。 -/
theorem degLogEq (A : SmMask) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.natNeEval2 q).intE n = 0)
    (hy : A.IsFinGenerated y) : A.logAux_2 q n y = -∫ a, degLog A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.grpPrimes q (y.step a) n :=
    (L2F.intgGtStep3 hy.1 (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n)
        (subEqZero4 A q hn)).const_mul _
  have hIntegralClosureMvPoly : (A.natNeEval2 q).b y n = ∫ a, A.B.grpPrimes q (y.step a) n := by
    simp only [(A.natNeEval2 q).grpOver2 y hy.1 n hn, NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.intgGtDeg hy
  simp only [SmMask.logAux_2, SmMask.D, degLog, hIntegralClosureMvPoly]
  rw [integral_add hd hb, integral_const_mul]
  simp only [SmMask.idlEqP]
  ring
/-- 由整数约束推出属于Finset.Ioc。 -/
theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]
end PrimesIntegralEqCond_7
open PrimesIntegralEqCond_7 in
/-- 改写后证明该结论。 -/
theorem degLogStep : PrimesIntegralEqCond_7 := by
  intro A q n y R hn hy hR
  rw [degLogEq A q hn hy,
    hR.stepEqIoc (degLog A q n) (degLogEqZero_2 A q n) (degLogEqZero A q hn),
    iocEqRange2 R fun a => degLog A q n (y.step a)]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M68810 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ColumnAxioms SMS.Sub
namespace PrimesIntegralEqCond_6
section Graph
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
/-- 逐点验证evalNeEqSm恒等式。 -/
theorem comapSubmEq_55 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    RedEmptyLeft.evalNeEqSm t Λ = (Λ.comap t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine aEqB fun x => ?_
  rw [RedEmptyLeft.comapIffInr]
  simp only [specIffTop, sysActIff, arEqElim, arEqEval]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩
end Graph
variable (A : SmMask) (q : Nat.Primes) {n : A.X q}
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero5 {ι : Type} [Fintype ι] (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub ι) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem subEqZero4 {ι : Type} [Fintype ι] (hn : (A.natNeEval2 q).intE n = 0) : A.B.grpPrimes q (⊤ : A.M.Sub ι) n = 0 := by
  have intE : (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 := hn
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.subE2, CSys.card6 n.pt.2, intE, mul_zero]
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem directSumSubmsEqAdd_4 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.grpPrimes q (S.directSum S' : A.M.Sub (ι ⊕ κ)) n = A.B.grpPrimes q S n + A.B.grpPrimes q S' n := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, A.B.realize_directSum, CSys.dirEqAdd3 (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 n.pt.2]
  rfl
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem closedEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.grpPrimes q (S.map (matZ A.F t)) n = A.B.grpPrimes q S n := by
  rw [NumberFieldPrimesPlaceDegData.grpPrimes, PadicValIntENNReal.PrimesPadicValIntCond.grpOverEq_8 A q h S, CSys.limEqInfCommEq h (A.B.isPurerank q S).1 n.pt.2]
  rfl
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem actArithActionEq {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.grpPrimes q T n = A.B.grpPrimes q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (matZ A.F (reindexMat ℤ e)) := by
    rw [applyCastEq]
    refine aEqB fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, closedEq_2 A q (matEqOne36 e)]
/-- 改写后证明A.B.grpPrimes为零。 -/
theorem valueEqZero_702 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.grpPrimes q S n = 0 := by
  have eq : S = ⊥ := aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, subEqZero5]
/-- 改写后证明A.M.Sub恒等式。 -/
theorem subEqSum_3 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine actArithActionEq A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (valueEqZero_702 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← directSumSubmsEqAdd_4]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine actArithActionEq A q e _ (fun x => ?_) n
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem sum69 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (BinFm.piSp U) n = ∑ j, A.B.grpPrimes q (U j) n := by
  rw [← subEqSum_3 A q n ι U]
  refine actArithActionEq A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [smsIff, BinFm.iffEquiv]
  rfl
variable {A q} {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.grpPrimes恒等式。 -/
theorem lamEqSum_2 (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (RedEmptyLeft.lam E.z E.R) n = ∑ v, (A.natNeEval2 q).b (E.z v) n := by
  rw [RedEmptyLeft.lam, sum69 A q (fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PadicValIntENNReal.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn,
    PadicValIntENNReal.PrimesIsCoprimeCond_2.iocEqRange2 (E.R v) fun a => A.B.grpPrimes q ((E.z v).step a) n, Finset.sum_range]
/-- 改写后证明A.B.toGsGeo.StepGen。 -/
theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, BinFm.piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _
/-- 用外延性验证和式的上界。 -/
theorem subBound_12 (hn : (A.natNeEval2 q).intE n = 0) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, (A.natNeEval2 q).b (E.z v) n - (A.B.localReal q (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal ≤ A.B.grpPrimes q (E.sections e) n := by
  classical
  set co := RedEmptyLeft.co E.exIsFac E.R e
  set Λ := RedEmptyLeft.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ RedEmptyLeft.TruncCarrier E.R) := (⊤ : A.M.Sub (Fin e)).directSum Λ
  set t := RedEmptyLeft.evalNeElim co
  have word : A.B.toGsGeo.StepGen S :=
    SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)
  have fin : A.B.localReal q t S ≠ ∞ := PadicValIntENNReal.PrimesSupportMonomialCond.matNe A q (A.dg.summable t S word)
  have hK : (A.natNeEval2 q).T.IsPure ((A.B.realize q S) ⊓ SMS.Sub.comap t ⊥) := by
    rw [← SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.sms4]
    exact (A.B.isPurerank q _).1
  have law := CSys.smsBd2 t (A.B.isPurerank q S).1 hK (A.B.isPurerank q (S.map (matZ A.F t))).1
    (SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.grpOverBound_5 A q t S) fin n.pt.2
  rw [← SubBigOperators.ElimCondValuationCond.PrimesMatrixCond_3.sms4] at law
  change A.B.grpPrimes q S n ≤ A.B.grpPrimes q _ n + A.B.grpPrimes q (S.map (matZ A.F t)) n + (A.B.localReal q t S).toReal at law
  have evalNe : S.map (matZ A.F t) = ⊤ := by
    rw [RedEmptyLeft.oneApplyEq]
    exact RedEmptyLeft.subEqTop14 _ _ (RedEmptyLeft.subEqTop12 E.toData E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (RedEmptyLeft.TruncCarrier E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (matZ A.F co) := by
    ext (i | i) j <;> simp [matZ, Matrix.one_apply]
  have ker : S ⊓ SMS.Sub.comap (matZ A.F t) ⊥ = (E.sections e).map (matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [RedEmptyLeft.oneApplyEq, cast, RedEmptyLeft.lam7 E.toData E.cast E.one e]
    exact comapSubmEq_55 _ _
  rw [ker, closedEq_2 A q split, evalNe, subEqZero4 A q hn, add_zero] at law
  rw [directSumSubmsEqAdd_4, subEqZero4 A q hn, zero_add, lamEqSum_2 E hn] at law
  linarith
end PrimesIntegralEqCond_6
open PrimesIntegralEqCond_6 in
/-- 由多项式不等式推出该结论。 -/
theorem logLogNonneg : PrimesIntegralEqCond_6 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logAux_2 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.natNeEval2 q).b (E.z v) n := fun v => by
    rw [SmMask.logAux_2]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hValueEqZero_16 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := SubBigOperators.DegLamCond.iocEq_5 A (E.z v) (E.int v)
      rw [hValueEqZero_16 v] at this
      simpa using this
    have hb : ∀ v, (A.natNeEval2 q).b (E.z v) n = 0 := fun v => by
      have := PadicValIntENNReal.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn
      rw [hValueEqZero_16 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [degLog, hR, mul_zero, SubBigOperators.DegLamCond.degEqZero3, valueEqZero_702 A q]
    simp
  · have gam := SubBigOperators.arithAllDegreesForm_18 A E (2 * E.sumR) {q} hR (by omega)
    rw [Finset.sum_singleton] at gam
    have twist := subBound_12 E hn (le_refl (2 * E.sumR))
    have diffExp := PadicValIntENNReal.LogDegCond_2.logNonneg_19 E.H E.sumR hR
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
    have exists_ne_zero_ne_one := mul_nonneg hsq diffExp
    have domDeg := mul_le_mul_of_nonneg_left twist hL
    rw [degLog]
    nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M95430 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
/-- 由imageSubsetLhs推出PrimesLogCond_4。 -/
theorem iocIntegrable_2 : PrimesLogCond_4 :=
  imageSubsetLhs (partToReal (arithAllDegreesForm_41 SubBigOperators.subEqGrpOver) matrixSubmSystem) SubBigOperators.arithAllDegreesForm_27
      iocIntegrable
/-- 由intFin推出LogCond_7。 -/
theorem intFinDivFin : LogCond_7 :=
  mapNatCastMapIntCast (intFin (divFin (arithAllDegreesForm_42 SubBigOperators.subEqGrpOver) finTransEq)
    (arithAllDegreesForm_35 SubBigOperators.subEqGrpOver) iocIntegrable) SubBigOperators.arithAllDegreesForm_27
/-- 由iocIntegrable_2推出PrimesLogCond_5。 -/
theorem iocIntegrableFinLab : PrimesLogCond_5 := kposSupportMonomial iocIntegrable_2 (finLab finDet)
/-- 由toRealZero推出PrimesStepCond。 -/
theorem iocIntegrableHsSub : PrimesStepCond := toRealZero iocIntegrable_2 (hsSub matrixDet_13)
end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNReal
end

/- P.M39612 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 由frobBGt推出NumberFieldCond_14。 -/
theorem frobBGtSubAnti : NumberFieldCond_14 :=
  frobBGt basisFinrankCharPrime (cardCond_21 degLogStep logLogNonneg
    (logMulNonneg matrixMatrix_7 matrixCond_33) (logInsert matrixMatrix_7) finAux_8
    (subNeZeroLog subAnti relGrpOver_8 subStep isEmptyOrNonemptyIsEmptyElim_2 mulOneStep finAux_8)
        valueNonnegUnit_2)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end

/- P.M72686 -/
/- 把素数处的像缺损累加为整体估计。 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.BigOperatorsLam
/-- 由Box.sumRed推出LogLog。 -/
theorem mes4 : LogLog :=
  Box.sumRed
    (Box.finSumLeTsum
      (ConvIndex.hyLeRfl ConvIndex.valuationCondValuation (ConvIndex.goodKey ConvIndex.valuationCondValuation) ConvIndex.hyLeRfl_2)
      SummableNeTopOfTsumNeTop.subCond_2 (Box.hyHz ConvIndex.hyLeRfl_2) (Box.goodStep ConvIndex.valuationCondValuation))
    (Box.primesCastNonneg
      (Box.boundSumLeSum (Box.stepSupportMonomial (Box.goodStep ConvIndex.valuationCondValuation))
        (Box.hyHz ConvIndex.hyLeRfl_2)))
/-- 由boxSums推出ModelCondCond_3。 -/
theorem measureBox : ModelCondCond_3 :=
  boxSums mes4 (partsHU ⟨SummableNeTopOfTsumNeTop.subCond_2, SummableNeTopOfTsumNeTop.finSummable, Box.supBelow⟩) stepNegNonneg
    derivationDerivationEq polynomialLog hnPolyLog logPoly (ConvIndex.boxAux_18 mes4)
    SummableNeTopOfTsumNeTop.finSummableHSClosed SummableNeTopOfTsumNeTop.subBound_26 arithAux_122 ConvIndex.submHN CMS.constantFamilyComparisonConstant_4 unfoldSumAddDistrib
    CMS.assembleSupFinSummable SubBigOperators.arithAllDegreesForm_32 SubBigOperators.finAux_9 SubBigOperators.injInjective_4 PadicValIntENNReal.intFinDivFin
    PadicValIntENNReal.iocIntegrableFinLab PadicValIntENNReal.iocIntegrableHsSub
end Arithmetic.AllDegreesForm.ColumnAxioms
end

/- P.M22373 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.TaylorExpansionCore Arithmetic.V.MvPolyPolyRootClsData
  Arithmetic.V.EffectiveForm.PolyBounds
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Arithmetic.V.CardLeIndep (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
namespace TrailingCoeffNonzeroIffNonzero
section Point
variable {K F : Type} [Field K] [Field F] (z : Specialization K F)
/-- 化简后证明z.val恒等式。 -/
theorem eval13 (y : z.A) : z.val y = z.φ y := by
  simp [Specialization.val]
/-- 化简后证明z.val为零。 -/
theorem valEqZero2 : z.val 0 = 0 := by
  simpa using eval13 z 0
/-- 改写后证明乘积恒等式。 -/
theorem algMap2 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := eval13 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← eval13, ← eval13] at h
  exact h
variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
/-- 逐点定义polynomialMvPoly_19。 -/
def polynomialMvPoly_19 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)
/-- 逐点定义mvPolyAux_443。 -/
def mvPolyAux_443 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩
include hF
/-- 化简后证明z.A.subtype.comp恒等式。 -/
theorem subtypeEqDerivation {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (polynomialMvPoly_19 z hF c u hu) = evalAt (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPoly_19, evalAt]
  · rintro (k | i) <;> simp [polynomialMvPoly_19, evalAt]
/-- 改写后证明z.φ.comp恒等式。 -/
theorem derivationEq_33 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (polynomialMvPoly_19 z hF c u hu) = evalAt c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [polynomialMvPoly_19, evalAt]
  · rintro (k | i)
    · simp only [polynomialMvPoly_19, RingHom.comp_apply, evalAt, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← eval13]
      exact (hF _).2
    · simp only [polynomialMvPoly_19, RingHom.comp_apply, evalAt, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← eval13]
/-- 化简后证明z.A.subtype.comp恒等式。 -/
theorem subtypeEqAeval_2 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (mvPolyAux_443 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [mvPolyAux_443]
  · intro i; simp [mvPolyAux_443]
/-- 改写后证明z.φ.comp恒等式。 -/
theorem mvPolyEqAeval_16 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (mvPolyAux_443 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [mvPolyAux_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← eval13]
    exact (hF f).2
  · intro i
    simp only [mvPolyAux_443, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← eval13]
/-- 改写后证明属于z.A。 -/
theorem derivationEq_31 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalAt (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (evalAt (algebraMap F K ∘ c) u P) =
        evalAt c (z.val ∘ u) P := by
  have e1 : evalAt (algebraMap F K ∘ c) u P = (polynomialMvPoly_19 z hF c u hu P : K) :=
    (RingHom.congr_fun (subtypeEqDerivation z hF c u hu) P).symm
  refine ⟨e1 ▸ (polynomialMvPoly_19 z hF c u hu P).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, derivationEq_33 z hF c u hu]
/-- 改写后证明属于z.A。 -/
theorem algebraMapEq_111 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalOver (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalOver (algebraMap F K ∘ c) u Θ q) = evalOver c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (polynomialMvPoly_19 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (evalAt (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtypeEqDerivation z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (evalAt c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← derivationEq_33 z hF c u hu]
    · simp [ψ, eval13 z ⟨Θ, hΘ⟩]
  have e1 : evalOver (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, h2]
  rfl
/-- 改写后证明属于z.A。 -/
theorem evalEq_87 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (mvPolyAux_443 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtypeEqAeval_2 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (mvPolyEqAeval_16 z hF u hu) p
    · simp [ψ, eval13 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, eval13, ← RingHom.comp_apply, h2]
  rfl
end Point
section cardinalAux_3
variable {γ σ F : Type} [Field F]
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEqAeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  rw [evalAt, aeval_def, algebraMap_int_eq]
  rfl
/-- 改写后证明evalAt恒等式。 -/
theorem derivationEq_22 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : evalAt c x (rename (Sum.map j id) P) = evalAt (c ∘ j) x P := by
  rw [derivationEqAeval, derivationEqAeval, aeval_rename, Sum.elim_comp_map]
  rfl
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_15 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = evalAt (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, evalAt]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [evalAt]
/-- 由aevalEq_15推出求值恒等式。 -/
theorem aevalEqDerivation_4 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = evalAt c u P :=
  aevalEq_15 c u P
/-- 用归纳法证明subst恒等式。 -/
theorem algebraMapEqMvPoly {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp
/-- 化简后证明AevalPderivCond。 -/
theorem pderivMapMvPolyGt {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : AevalPderivCond T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        AevalPderivCond T (fun i => subst c (ρ i)) x := by
  simpa only [AevalPderivCond, algebraMapEqMvPoly, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h
end cardinalAux_3
section relationAux_2
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)
/-- 取index为(Finset.mem_map.1 t.2).choose。 -/
def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose
/-- 由1推出index恒等式。 -/
theorem indexEqT (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2
/-- 逐点定义zMod8。 -/
def zMod8 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))
/-- 逐点定义该量。 -/
def mvPolyToSumCoordinateRing {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom
/-- 由optionEquivLeft构造polyMvP13。 -/
def polyMvP13 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod8 e) P)).map (mvPolyToSumCoordinateRing c)
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEqEval_24 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (polyMvP13 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, polyMvP13, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, polyMvP13] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, polyMvP13] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_some]
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_none]
    · simp [zMod8, mvPolyToSumCoordinateRing, optionEquivLeft_X_some]
end relationAux_2
section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}
/-- 由h0推出MvPolyAevalCond_2。 -/
theorem arithOne {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : MvPolyAevalCond_2 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : MvPolyAevalCond_2 d' r' t :=
  let ⟨H, h0, hdegAux, hc, hvAux⟩ := h
  ⟨H, h0, hdegAux.trans hd, fun α => (hc α).trans hr, hvAux⟩
/-- 逐点验证MvPolyAevalCond_2。 -/
theorem filterUniv (relation : NumberFieldMvPolyCond_13) (z : Specialization K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : BddDegA g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    MvPolyAevalCond_2 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set WinWt := polyMvP13 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [indexEqT]
  have hgen : WinWt.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aevalEqEval_24, hw]
    exact hrel
  have hNeA : WinWt ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aevalEqEval_24 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (indexEqT e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := WinWt.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ WinWt :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hk0Aux : WinWt.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hNeA
  have hR0Aux : R.coeff 0 = WinWt.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hEvalEq_29 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hvalAux⟩ := evalEq_87 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hEvalEq_29, valEqZero2, hxe, hyv, Polynomial.eval₂_at_zero, hR0Aux] at hvalAux
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (zMod8 e) P)).coeff k
  have hq : WinWt.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((optionEquivLeftAux (boundedDegreeRename hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact hk0Aux
  · rw [← hq]
    simpa using hvalAux.symm
end Relation
section Bounds
variable {a : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_279 (hG : MonotoneCond a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithAux
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
/-- 由Nat.le_self_pow推出和式的上界。 -/
theorem addBound_9 (hG : MonotoneCond a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundAux_279 hG b)
/-- 用归纳法证明幂的上界。 -/
theorem bLePow (hG : MonotoneCond a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((addBound_9 hG _).trans' (by omega))
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_6 (hG : MonotoneCond a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (bLePow hG d b')
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_178 (hG : MonotoneCond a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (powBoundAux_279 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBd102 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)
end Bounds
section Model
variable {F : Type} [Field F]
/-- 由hq.1.trans推出PolyDegreeBound。 -/
theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : PolyDegreeBound g q) : PolyDegreeBound g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩
/-- 由hvAux.1推出IsAdmissible。 -/
theorem isAdmissibleAux_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hvAux : IsAdmissible g 𝓜 I) : IsAdmissible g' 𝓜 I :=
  ⟨hvAux.1, hvAux.2.1, hvAux.2.2.1.trans h, boundedDegree h hvAux.2.2.2.1, boundedDegree_7 h hvAux.2.2.2.2.1,
    fun f => boundedDegree_7 h (hvAux.2.2.2.2.2.1 f), fun β => boundedDegree h (hvAux.2.2.2.2.2.2 β)⟩
/-- 由div_nonneg推出ht非负。 -/
theorem valueNonneg_54 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
/-- 用外延性验证QuotOfSizeCore。 -/
theorem quotOfSizeElim {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : BddDegA N θ) (hOneEq_13 : PolyDegreeBound N el) (hdl : BddDegA N dl) {v : F}
    (hD : evalAt c (x ∘ e) dl ≠ 0)
    (hvAux : evalAt c (x ∘ e) dl * v = evalOver c (x ∘ e) (evalAt c x θ) el) :
    QuotOfSizeCore ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hAevalEq_4 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = evalAt c (x ∘ e) P := by
    intro P
    rw [aeval_rename, derivationEqAeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      evalAt c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hAevalEq_4 P
  have hdegAux := hOneEq_13.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine boundedDegree ?_ (boundedDegreeMembership_2 _ _ fun i hi =>
      boundedDegree (?_ : N + i * N ≤ N + N * N)
          (boundedDegree_3 (boundedDegreeRename (hOneEq_13.2 i) _) (boundedDegree_4 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact boundedDegree (by nlinarith) (boundedDegreeRename hdl _)
  · rw [hAevalEq_4]
    exact hD
  · rw [hAevalEq_4, hvAux]
    unfold evalOver
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← derivationEqAeval]
end Model
end TrailingCoeffNonzeroIffNonzero
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.TaylorExpansionCore Arithmetic.V.MvPolyPolyRootClsData
  Arithmetic.V.EffectiveForm.PolyBounds Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.TrailingCoeffNonzeroIffNonzero
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst CharZeroPointCond)
open Fintype (card)
/-- 分情形证明ArithCond_21。 -/
theorem hliftHcover (specIdentity : NumberFieldMvPolyCond_25) (relation : NumberFieldMvPolyCond_13)
    (model : MonotoneCondCond_2) :
    ArithCond_21 := by
  intro hlift transcendentalAlgebraMap_9 hcover a G G' hstepA hquot hetale hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι hliftHcover_2 hρ
    het hx0 hnd
  obtain ⟨hcastAux, h9Aux⟩ := hstepA
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hEmptyGtFinrank, hind⟩ := specIdentity hlift F γ ι s c e ρ x het
  have hRelation := pderivMapMvPolyGt _ c ρ x' hEmptyGtFinrank
  obtain ⟨γ', _, c', j, θ, W, B, A, hAddBound_21, hθ, hW, hB, hA, hmonAux, hrestA⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hRelation hind
  dsimp only at hrestA
  obtain ⟨hEvalDerivationEqZero, hminAux, hHrest, hBA⟩ := hrestA
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hRelation_2 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalAt (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (evalAt (algebraMap F K ∘ c) x' P) = evalAt c x P := by
    intro P
    have h := derivationEq_31 z hF c x' hxA P
    rwa [hvx] at h
  have hAevalEq_4 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      evalAt (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          evalAt (algebraMap F K ∘ c) x' P := by
    intro P
    rw [derivationEq_22, Function.comp_assoc, hAddBound_21.1]
  have hNeA : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalAt c x P ≠ 0 →
      evalAt (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hAevalEq_4] at h0
    apply hP
    rw [← (hspec P).2, h0, valEqZero2]
  have hMulNeZeroDistinct : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, valEqZero2])
  set g₁ := G g + a + g with hg₁
  have hFAux := addBound_9 hcastAux g
  have hHmonoEq : g₁ ≤ G^[2] g := by
    have h := powBoundAux_279 hcastAux (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hAddBound_21.2.1
    omega
  obtain ⟨Φ, _, 𝓜, matrixVandermondeEq, co, sym, hSymHuniv_2, -, hptAux, hSymHuniv, huniv⟩ :=
      model transcendentalAlgebraMap_9 hcover a G hcastAux hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (boundedDegree (by omega) hθ) (boundedDegree_7 (by omega) hW) (boundedDegree_7 (by omega) hB)
    (fun l => boundedDegree_7 (by omega) (hA l)) hmonAux hind hMulNeZeroDistinct
    (fun f => ⟨boundedDegree (by omega) (boundedDegreeRename (hnd f).1 _),
      boundedDegree (by omega) (boundedDegreeRename (hnd f).2.1 _), hNeA _ (hnd f).2.2.1,
          hNeA _ (hnd f).2.2.2⟩)
    hEvalDerivationEqZero hminAux hHrest hBA
  set N := G^[4] g₁ with hN
  have hPowEqLeTrans_9 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact powBoundAux_6 hcastAux le_rfl hHmonoEq
  have hitAux : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (powBoundAux_6 hcastAux hi le_rfl).trans (h9Aux g)
  have encodeAux_9 : G g ≤ N := by
    have h := powBoundAux_6 hcastAux (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have coefficientNormAux_5 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hitAux 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => valueNonneg_54 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hAddBound_21.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAddBound_21.2.1) (by positivity)
  by_cases hDl : evalAt c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hptAux.1.ne_zero
      rw [← aevalEq_15, h0, map_zero]
    have hvan : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aevalEqDerivation_4]
      exact hDl
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hSymHuniv_2.2.2.2.1 hsub hvan
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (addBound_178 hcastAux (by omega) (encodeAux_9.trans hPowEqLeTrans_9)).trans coefficientNormAux_5
    refine arithOne hrel (hPowEqLeTrans_9.trans (hitAux 6 (by omega))) ?_
    have := addBd102 (Y := 0) hS le_rfl hC hM
    simpa using this
  have hPowEqHmono : G g ≤ G' g := by
    have h := hitAux 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hBoundedDegreeEq_9 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, BddDegA g h ∧ evalAt c x h = 0 ∧
      evalAt (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, listHeightLog, hh'⟩ := hBoundedDegreeEq_9
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hMvPolyEq_21⟩ := hetale g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh hRelation
    rw [aevalEq_15 c x' h] at hMvPolyEq_21
    have hrel := filterUniv relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, listHeightLog]) hMvPolyEq_21
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := addBound_9 hcastAux (G g); omega)
      (hitAux 2 (by omega))
    refine arithOne hrel hPowEqHmono (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at hBoundedDegreeEq_9
    obtain ⟨hDmem, hAevalEq_31⟩ := derivationEq_31 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [hRelation_2] at hAevalEq_31
    obtain ⟨hRingKrullDim, hDerivationEq_21⟩ := derivationEq_31 z hF c' x' hxA θ
    rw [hvx] at hDerivationEq_21
    have hValuationEq_4 : ∀ f, matrixVandermondeEq f ∈ z.A ∧
        evalAt c' (x ∘ e) 𝓜.dl * z.val (matrixVandermondeEq f) = evalOver c' (x ∘ e) (evalAt c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hEmem, hEval⟩ := algebraMapEq_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim (𝓜.el f)
      rw [hRelation_2, hDerivationEq_21] at hEval
      have hinv : (evalAt (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hDmem (by rw [hAevalEq_31]; exact hDl)
      have hmem : matrixVandermondeEq f ∈ z.A := by
        have h := hptAux.2.2 f
        have hq : matrixVandermondeEq f = (evalAt (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalOver (algebraMap F K ∘ c') (x' ∘ e) (evalAt (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hptAux.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hEmem
      refine ⟨hmem, ?_⟩
      rw [← hAevalEq_31, ← algMap2 z hDmem hmem, hptAux.2.2 f, hEval]
    have hWx : evalOver c' (x ∘ e) (evalAt c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hOrder⟩ := algebraMapEq_111 z hF c' (x' ∘ e) (fun i => hxA _) hRingKrullDim 𝓜.W
      rw [hRelation_2, hDerivationEq_21, hptAux.2.1, valEqZero2] at hOrder
      exact hOrder.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, evalAt c' x θ, fun f => z.val (matrixVandermondeEq f),
        co, sym,
      ⟨hAddBound_21.1, hAddBound_21.2.1.trans hPowEqHmono, fun k => (hAddBound_21.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowEqHmono) (by positivity))⟩,
      isAdmissibleAux_4 (hPowEqLeTrans_9.trans (hitAux 6 (by omega))) hSymHuniv_2,
          ⟨isUnit_iff_ne_zero.mpr hDl, hWx, fun f => (hValuationEq_4 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show matrixVandermondeEq (co l) = x' l from congrFun hSymHuniv l, (hx l).2]
    · intro f
      have hq := quotOfSizeElim c' x e θ (𝓜.el f) 𝓜.dl (boundedDegree encodeAux_9 hθ)
          (hSymHuniv_2.2.2.2.2.2.1 f)
        hSymHuniv_2.2.2.2.1 hDl (hValuationEq_4 f).2
      have hFinrankEq := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hFinrankEq
      simp only [Sum.elim_inl, Sum.elim_inr] at hFinrankEq
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (powBoundAux_279 hcastAux N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := powBoundAux_6 hcastAux (i := 2) (j := 2) le_rfl hPowEqLeTrans_9
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hcastAux.1 hsq) h
      have hMap_15 : G g ≤ G^[8] g := by
        have h := powBoundAux_6 hcastAux (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have frameAux_17 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h9Aux g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (addBound_178 hcastAux (by omega) hMap_15).trans frameAux_17
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => valueNonneg_54 _
      rw [← add_assoc] at hFinrankEq
      exact hFinrankEq.trans (addBd102 hS hX hC hM)
    · intro S _ c'' T Θ v' hsatAux hpt'
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hsatAux hpt'
      refine ⟨h1, fun f => ?_, fun h hh listHeightLog => ?_⟩
      · simpa only [derivationEq_22] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hAevalEq_4]; exact hBoundedDegreeEq_9 h hh listHeightLog)
        rwa [derivationEq_22] at h4
end Arithmetic.V.SubIffFam
end
end
end

/- P.M88548 -/
/- 为消元与特化选取一致的次数界。 -/
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial
namespace CharZeroMvPolyCond_10
variable {s : ℕ} {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
/-- 逐点定义reindexA。 -/
def reindexA : ι ⊕ Option (Fin s) ≃ Option (ι ⊕ Fin s) where
  toFun := Sum.elim (fun l => some (.inl l)) fun o => o.elim none fun i => some (.inr i)
  invFun := fun o => o.elim (.inr none) (Sum.elim .inl fun i => .inr (some i))
  left_inv := by rintro (l | _ | i) <;> rfl
  right_inv := by rintro (_ | l | i) <;> rfl
/-- 由renameEquiv构造aevalEq_20。 -/
def aevalEq_20 : MvPolynomial (ι ⊕ Option (Fin s)) F ≃ₐ[F] Polynomial (MvPolynomial (ι ⊕ Fin s) F) :=
  (renameEquiv F reindexA).trans (optionEquivLeft F _)
/-- 逐点定义mvPolySubfield_3。 -/
def mvPolySubfield_3 (t : Fin s → K) : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K :=
  aeval (Sum.elim X fun i => C (t i))
/-- 取mvPolyAux_103为∑ l, C (x l) * X l。 -/
def mvPolyAux_103 (x : ι → K) : MvPolynomial ι K := ∑ l, C (x l) * X l
/-- 用归纳法证明optionEquivLeft恒等式。 -/
theorem optionEquivLeftEqPoly_3 {S : Type} (p : MvPolynomial (Option S) F) :
    optionEquivLeft F S (pderiv none p) = Polynomial.derivative (optionEquivLeft F S p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    cases n <;> simp [Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, h, mul_comm]
omit [Fintype ι] in
/-- 化简后证明aevalEq_20恒等式。 -/
theorem aevalEqEqPoly (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aevalEq_20 (pderiv (.inr none) p) = Polynomial.derivative (aevalEq_20 p) := by
  have h := pderiv_rename (R := F) (reindexA (ι := ι) (s := s)).injective (.inr none) p
  simp only [aevalEq_20, AlgEquiv.trans_apply, renameEquiv_apply, ← h]
  exact optionEquivLeftEqPoly_3 _
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEqAlgebraMap_9 (x : ι → K) (t : Fin s → K) (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    aeval (baseChangeToAffine x t) p = (aevalEq_20 p).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) := by
  have hX : ∀ n, aeval (baseChangeToAffine x t) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F) =
      (aevalEq_20 (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)).eval₂ (mvPolySubfield_3 t).toRingHom
          (mvPolyAux_103 x) := by
    rintro (l | _ | i) <;> simp [aevalEq_20, reindexA, mvPolySubfield_3, baseChangeToAffine, mvPolyAux_103]
  induction p using MvPolynomial.induction_on with
  | C a => simp [aevalEq_20, mvPolySubfield_3, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h => rw [map_mul, map_mul, Polynomial.eval₂_mul, h, hX]
omit [Fintype ι] in
/-- 改写后证明Function.Injective。 -/
theorem injectiveAux_84 {t : Fin s → K} (ht : AlgebraicIndependent F t) :
    Function.Injective (mvPolySubfield_3 (F := F) (ι := ι) t) := by
  have h : (mvPolySubfield_3 (F := F) (ι := ι) t : MvPolynomial (ι ⊕ Fin s) F →ₐ[F] MvPolynomial ι K) =
      (mapAlgHom (aeval t)).comp (sumAlgEquiv F ι (Fin s)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (l | i) <;> simp [mvPolySubfield_3, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  rw [h]
  exact (map_injective _ (algebraicIndependent_iff_injective_aeval.mp ht)).comp
    (sumAlgEquiv F ι (Fin s)).injective
/-- 改写后证明所需的V存在。 -/
theorem irreducibleEqZero {A B : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B]
    [IsDomain B] (φ : A →+* B) {W : A} (hW : W ≠ 0) (hz : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  revert hW hz
  refine UniqueFactorizationMonoid.induction_on_prime W ?_ ?_ ?_
  · intro h
    exact absurd rfl h
  · intro u hu _ hz
    exact absurd hz (hu.map φ).ne_zero
  · intro a p _ hp ih hW hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨V, hV, hd, hz'⟩ := ih (right_ne_zero_of_mul hW) h
      exact ⟨V, hV, hd.mul_left p, hz'⟩
/-- 逐步推得求值的上界。 -/
theorem polynomialLeNatDegree {σ τ R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial τ A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (g i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
            (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hm
/-- 改写后证明pderiv的上界。 -/
theorem pderivEqZero {σ R : Type} [CommSemiring R] (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
  refine le_trans ?_ (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_right _ _
/-- 用反证法证明所需的μ存在。 -/
theorem evalNeZero [CharZero K] {Q : MvPolynomial ι K} (hQ : Q ≠ 0) {d : ℕ}
    (hd : Q.totalDegree ≤ d) :
    ∃ μ : ι → ℕ, (∀ l, μ l ≤ d) ∧ eval (fun l => (μ l : K)) Q ≠ 0 := by
  classical
  by_contra hNeA
  push Not at hNeA
  apply hQ
  refine eq_zero_of_eval_zero_at_prod_finset Q
      (fun _ => (Finset.range (d + 1)).image (Nat.cast : ℕ → K))
    (fun l => ?_) (fun y hy => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q l).trans hd)
  · choose μ hμ using fun l => Finset.mem_image.mp (hy l)
    have hy' : y = fun l => (μ l : K) := funext fun l => ((hμ l).2).symm
    rw [hy']
    exact hNeA μ (fun l => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hμ l).1))
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqAeval_11 (μ : ι → ℕ) (x : ι → K) (t : Fin s → K)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    eval (fun l => (μ l : K)) (aeval (baseChangeToAffine x t) p) = aeval (elimAux_17 μ x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [map_mul, h]
    rcases n with l | _ | i <;> simp [baseChangeToAffine, elimAux_17, mul_comm]
/-- 用归纳法证明求值恒等式。 -/
theorem pderivEqAeval_5 (x : ι → K) (t : Fin s → K) (l : ι)
    (p : MvPolynomial (ι ⊕ Option (Fin s)) F) :
    pderiv l (aeval (baseChangeToAffine x t) p) = aeval (baseChangeToAffine x t) (pderiv (.inl l) p) +
      C (x l) * aeval (baseChangeToAffine x t) (pderiv (.inr none) p) := by
  classical
  have hX : ∀ n, pderiv l (baseChangeToAffine x t n) =
      aeval (baseChangeToAffine x t) (pderiv (.inl l) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) +
        C (x l) * aeval (baseChangeToAffine x t)
            (pderiv (.inr none) (X n : MvPolynomial (ι ⊕ Option (Fin s)) F)) := by
    rintro (j | _ | i)
    · by_cases hj : j = l
      · subst hj
        simp [baseChangeToAffine]
      · simp [baseChangeToAffine, pderiv_X_of_ne hj, pderiv_X_of_ne (Sum.inl_injective.ne hj)]
    · simp [baseChangeToAffine, pderiv_X, Pi.single_apply]
    · simp [baseChangeToAffine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p n h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h, hX]
    ring
/-- 用外延性验证derivative非零。 -/
theorem eval₂_derivative_ne_zero {R B : Type} (k L : Type) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [CharZero R] [CommRing B] [IsDomain B] [Field k] [Algebra R k] [IsFractionRing R k] [Field L]
        [Algebra B L]
    [IsFractionRing B L] (ψ : R →+* B) (hψ : Function.Injective ψ) {p : Polynomial R}
        (hp : Irreducible p)
    (hdegAux : p.natDegree ≠ 0) {θ : B} (hθ : p.eval₂ ψ θ = 0) :
        (Polynomial.derivative p).eval₂ ψ θ ≠ 0 := by
  have hg : Function.Injective ((algebraMap B L).comp ψ) := (IsFractionRing.injective B L).comp hψ
  have hj : (IsFractionRing.lift (K := k) hg).comp (algebraMap R k) = (algebraMap B L).comp ψ := by
    ext r
    exact IsFractionRing.lift_algebraMap hg r
  have heval : ∀ q : Polynomial R, (q.map (algebraMap R k)).eval₂ (IsFractionRing.lift hg)
      (algebraMap B L θ) =
      algebraMap B L (q.eval₂ ψ θ) := by
    intro q
    rw [Polynomial.eval₂_map, hj, Polynomial.hom_eval₂]
  have hIsPrimitiveEq := ((hp.isPrimitive hdegAux).irreducible_iff_irreducible_map_fraction_map (K := k)).mp hp
  have hsep : (p.map (algebraMap R k)).Separable := by
    rw [Polynomial.separable_iff_derivative_ne_zero hIsPrimitiveEq, Polynomial.derivative_map]
    exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R k)).mpr
      fun h => hdegAux (Polynomial.derivative_eq_zero.mp h)
  have h1 := hsep.eval₂_derivative_ne_zero (IsFractionRing.lift hg) (x := algebraMap B L θ)
    (by rw [heval, hθ, map_zero])
  rw [Polynomial.derivative_map, heval] at h1
  exact fun h => h1 (by rw [h, map_zero])
/-- 改写后证明baseChangeToAffine至多为一。 -/
theorem totalDegreeLeOne (x : ι → K) (t : Fin s → K) (n : ι ⊕ Option (Fin s)) :
    (baseChangeToAffine x t n).totalDegree ≤ 1 := by
  rcases n with l | _ | i
  · exact (totalDegree_X l).le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X l).le
  · simp [baseChangeToAffine]
/-- 改写后证明求值非零。 -/
theorem aevalNeZero_17 [CharZero F] {x : ι → K} {t : Fin s → K}
    (ht : AlgebraicIndependent F t)
    {V : MvPolynomial (ι ⊕ Option (Fin s)) F} (hV : Irreducible V)
    (hz : aeval (baseChangeToAffine x t) V = 0) :
    aeval (baseChangeToAffine x t) (pderiv (.inr none) V) ≠ 0 := by
  have hirr : Irreducible (aevalEq_20 V) :=
    (MulEquiv.irreducible_iff (aevalEq_20 (F := F) (ι := ι) (s := s)).toMulEquiv).mpr hV
  have hpz : (aevalEq_20 V).eval₂ (mvPolySubfield_3 t).toRingHom (mvPolyAux_103 x) = 0 := by
    rw [← aevalEqAlgebraMap_9]
    exact hz
  have hdegAux : (aevalEq_20 V).natDegree ≠ 0 := by
    intro h0
    have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hc, Polynomial.eval₂_C] at hpz
    have h1 : (aevalEq_20 V).coeff 0 = 0 := injectiveAux_84 ht (by simpa using hpz)
    exact hirr.ne_zero (by rw [hc, h1, map_zero])
  rw [aevalEqAlgebraMap_9, aevalEqEqPoly]
  exact eval₂_derivative_ne_zero (FractionRing (MvPolynomial (ι ⊕ Fin s) F))
      (FractionRing (MvPolynomial ι K)) _
    (injectiveAux_84 ht) hirr hdegAux hpz
end CharZeroMvPolyCond_10
open CharZeroMvPolyCond_10 in
/-- 改写后证明该结论。 -/
theorem charZeroCharZeroOfInjectiveAlgebra_4 : CharZeroMvPolyCond_10 := by
  intro s F K ι _ _ _ _ _ W x t hW ht hz
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨V, hirr, hdvd, hV⟩ := irreducibleEqZero (aeval (baseChangeToAffine x t)).toRingHom hW hz
  replace hV : aeval (baseChangeToAffine x t) V = 0 := hV
  have hD := aevalNeZero_17 ht hirr hV
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hirr.ne_zero
  obtain ⟨c, hc⟩ : ∃ c, c = (V.coeff α)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ inv_ne_zero hα
  have hcKCore : algebraMap F K c ≠ 0 := (map_ne_zero _).mpr hc0
  have hAevalEqAlgebraMap_3 : ∀ P, aeval (baseChangeToAffine x t) (C c * P) =
      C (algebraMap F K c) * aeval (baseChangeToAffine x t) P := by
    intro P
    rw [map_mul, aeval_C, MvPolynomial.algebraMap_apply]
  have hVW : C c * V ∣ W := (IsUnit.mul_left_dvd ((Ne.isUnit hc0).map C)).mpr hdvd
  have hQ : aeval (baseChangeToAffine x t) (pderiv (.inr none) (C c * V)) ≠ 0 := by
    rw [pderiv_C_mul, hAevalEqAlgebraMap_3]
    exact mul_ne_zero (by simpa using hcKCore) hD
  have hdegAux : (aeval (baseChangeToAffine x t) (pderiv (.inr none) (C c * V))).totalDegree ≤
      W.totalDegree := by
    obtain ⟨U, hU⟩ := hVW
    have hU0Aux : U ≠ 0 := by
      rintro rfl
      exact hW (by simpa using hU)
    have hV0 : C c * V ≠ 0 := mul_ne_zero (by simpa using hc0) hirr.ne_zero
    have h1 := polynomialLeNatDegree (R := F) (A := K) (baseChangeToAffine x t)
        (totalDegreeLeOne x t)
      (pderiv (.inr none) (C c * V))
    have h2 := pderivEqZero (.inr none) (C c * V)
    have h3 : (C c * V).totalDegree ≤ W.totalDegree := by
      rw [hU, totalDegree_mul_of_isDomain hV0 hU0Aux]
      exact Nat.le_add_right _ _
    exact h1.trans (h2.trans h3)
  obtain ⟨μ, hμ, hMulEqSubEqZero_2⟩ := evalNeZero hQ hdegAux
  refine ⟨C c * V, μ, hVW, ⟨α, by rw [coeff_C_mul, hc, inv_mul_cancel₀ hα]⟩, hμ, ?_, ?_, ?_⟩
  · rw [← evalEqAeval_11, hAevalEqAlgebraMap_3, hV, mul_zero, map_zero]
  · rwa [← evalEqAeval_11]
  · intro l
    have h := pderivEqAeval_5 x t l (C c * V)
    rw [hAevalEqAlgebraMap_3, hV, mul_zero, map_zero] at h
    have h2 := congrArg (eval fun l => (μ l : K)) h
    rw [map_zero, map_add, MvPolynomial.eval_mul, eval_C, evalEqAeval_11,
        evalEqAeval_11] at h2
    linear_combination -h2
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Height
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
namespace MapConstConstApply
variable {F γ : Type} [Field F] [Fintype γ] {s : ℕ}
/-- 改写后证明subst恒等式。 -/
private lemma monomialEqInl (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    subst c (monomial m a) = C ((a : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  simp only [subst]
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [map_mul, map_prod, map_pow, mul_assoc]
/-- 改写后证明subst恒等式。 -/
private lemma supportEq_14 (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    subst c q = ∑ m ∈ q.support,
      C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) := by
  conv_lhs => rw [← support_sum_monomial_coeff q]
  simp only [subst, map_sum]
  exact Finset.sum_congr rfl fun m _ => monomialEqInl c m _
/-- 改写后证明乘积至多为一。 -/
private lemma mvPolyLeOne_10 (v : AbsoluteValue F ℝ) (e : Fin s → ℕ) (α : Fin s →₀ ℕ) :
    v ((∏ i, X i ^ e i : MvPolynomial (Fin s) F).coeff α) ≤ 1 := by
  simp_rw [X_pow_eq_monomial]
  rw [← monomial_sum_one, coeff_monomial]
  split_ifs <;> simp
/-- 用归纳法证明n.natAbs的上界。 -/
private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue F ℝ) (n : ℤ) : v (n : F) ≤ n.natAbs := by
  have hnatCore : ∀ k : ℕ, v (k : F) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (v.add_le _ _).trans (by simp [ih])
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hnatCore k
  · simpa using hnatCore k
/-- 改写后证明幂的上界。 -/
private lemma powLeMax_6 (v : AbsoluteValue F ℝ) (x : F) {e g : ℕ} (he : e ≤ g) :
    v x ^ e ≤ max (v (x ^ g)) 1 := by
  rw [map_pow]
  rcases le_or_gt (v x) 1 with h | h
  · exact (pow_le_one₀ (v.nonneg x) h).trans (le_max_right _ _)
  · exact (pow_le_pow_right₀ h.le he).trans (le_max_left _ _)
/-- 借助单调性证明乘积的上界。 -/
private lemma coeffBound_3 (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) {m : γ ⊕ Fin s →₀ ℕ} (hm : m ∈ q.support) (α : Fin s →₀ ℕ) :
    v ((C ((q.coeff m : F) * ∏ k, c k ^ m (Sum.inl k)) * ∏ i, X i ^ m (Sum.inr i) :
      MvPolynomial (Fin s) F).coeff α) ≤ v (q.coeff m : F) * ∏ k, max (v (c k ^ g)) 1 := by
  have hdegAux : ∀ k, m (Sum.inl k) ≤ g := fun k =>
    (Finsupp.le_degree _ m).trans ((le_totalDegree hm).trans hq)
  have h1 := mvPolyLeOne_10 v (fun i => m (Sum.inr i)) α
  have h2 : v (∏ k, c k ^ m (Sum.inl k)) ≤ ∏ k, max (v (c k ^ g)) 1 := by
    rw [map_prod]
    gcongr with k
    rw [map_pow]
    exact powLeMax_6 v (c k) (hdegAux k)
  rw [coeff_C_mul, map_mul, map_mul]
  calc v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * v ((∏ i, X i ^ m (Sum.inr i) :
        MvPolynomial (Fin s) F).coeff α)
      ≤ v (q.coeff m : F) * v (∏ k, c k ^ m (Sum.inl k)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (v.nonneg _)
/-- 改写后证明系数的上界。 -/
private lemma maxLeSupport (v : AbsoluteValue F ℝ) (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : BddDegA g q) (hq0Aux : q ≠ 0) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤
      ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) * ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq0Aux)
  have hS : (1 : ℝ) ≤ ((∑ m ∈ q.support, (q.coeff m).natAbs : ℕ) : ℝ) := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le hS hP)
  rw [supportEq_14, coeff_sum]
  refine (v.sum_le _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm => (coeffBound_3 v c hq.1 hm α).trans
    (mul_le_mul_of_nonneg_right (natAbsIsNonarchimedean_2 v _) (by positivity))
/-- 由线性关系推出系数的上界。 -/
private lemma maxBound_24 (v : AbsoluteValue F ℝ) (hvAux : IsNonarchimedean v)
    (c : γ → F) {g : ℕ}
    {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : q.totalDegree ≤ g) (α : Fin s →₀ ℕ) :
    max (v ((subst c q).coeff α)) 1 ≤ ∏ k, max (v (c k ^ g)) 1 := by
  have hP : 1 ≤ ∏ k, max (v (c k ^ g)) 1 := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  refine max_le ?_ hP
  rw [supportEq_14, coeff_sum]
  rcases q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  refine (hvAux.apply_sum_le_sup h).trans (Finset.sup'_le _ _ fun m hm => ?_)
  refine (coeffBound_3 v c hq hm α).trans ?_
  have h1 : v (q.coeff m : F) ≤ 1 := hvAux.apply_intCast_le_one (by simp) (map_one v)
      (map_neg_eq_map v)
  calc _ ≤ 1 * ∏ k, max (v (c k ^ g)) 1 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _
/-- 逐步推得subst的上界。 -/
private lemma totalDegreeBound_2 (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hq : q.totalDegree ≤ g) :
    (subst c q).totalDegree ≤ g := by
  rw [supportEq_14]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X_pow]
  calc ∑ i, m (Sum.inr i) ≤ ∑ k, m (Sum.inl k) + ∑ i, m (Sum.inr i) := Nat.le_add_left _ _
    _ = m.degree := by rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
    _ ≤ g := (le_totalDegree hm).trans hq
variable [NumberField F]
/-- 化简后证明nonarchAbsVal。 -/
private lemma admissibleAbsValuesNonarchAbsVal_2 (x : F) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) ↦ v.val x ⊔ 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v hvAux => ?_
  intro h
  simp [h] at hvAux
/-- 借助单调性证明mulHeight₁的上界。 -/
private lemma mulHeightLeTotalWeight (x : F) (y : γ → F) (A : ℕ)
    (hExpBound_8 : ∀ v : AbsoluteValue F ℝ, max (v x) 1 ≤ A * ∏ k, max (v (y k)) 1)
    (hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → max (v x) 1 ≤ ∏ k, max (v (y k)) 1) :
    mulHeight₁ x ≤ A ^ totalWeight F * ∏ k, mulHeight₁ (y k) := by
  have hf := admissibleAbsValuesNonarchAbsVal_2 (F := F)
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ (fun k _ => hf (y k)), ← Multiset.prod_map_prod, ← mul_assoc,
        ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦ hExpBound_8 v
  · exact finprod_le_finprod₀ (hf x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun k => hf (y k)) _) <|
      fun v ↦ hnon v.1 (AdmissibleAbsValues.isNonarchimedean _ v.prop)
/-- 清分母后证明系数的上界。 -/
private lemma coeffLeNatDegree (c : γ → F) {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : BddDegA g q)
    (hq0Aux : q ≠ 0)
    (α : Fin s →₀ ℕ) : ht ((subst c q).coeff α) ≤ (g + 1) * (1 + ∑ k, ht (c k)) := by
  set S : ℕ := ∑ m ∈ q.support, (q.coeff m).natAbs with hSdef
  obtain ⟨m₀, hm₀⟩ : q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hq0Aux)
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ (q.coeff m₀).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm₀)
    exact_mod_cast this.trans (Finset.single_le_sum (f := fun m => (q.coeff m).natAbs)
        (fun _ _ => Nat.zero_le _) hm₀)
  have hS2 : (S : ℝ) ≤ 2 ^ g := by exact_mod_cast hq.2
  have hmul := mulHeightLeTotalWeight ((subst c q).coeff α) (fun k => c k ^ g) S
    (fun v => maxLeSupport v c hq hq0Aux α) (fun v hvAux => maxBound_24 v hvAux c hq.1 α)
  have diffExp : logHeight₁ ((subst c q).coeff α) ≤
      totalWeight F * Real.log S + g * ∑ k, logHeight₁ (c k) := by
    rw [logHeight₁_eq_log_mulHeight₁]
    refine (Real.log_le_log (mulHeight₁_pos _) hmul).trans_eq ?_
    have hpos : ∀ k ∈ (Finset.univ : Finset γ), mulHeight₁ (c k ^ g) ≠ 0 :=
        fun k _ => mulHeight₁_ne_zero _
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hpos), Real.log_pow,
        Real.log_prod hpos,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← logHeight₁_eq_log_mulHeight₁, logHeight₁_pow]
  have hLogBound_40 : Real.log S ≤ g := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    calc Real.log S ≤ Real.log (2 ^ g) := Real.log_le_log (by linarith) hS2
      _ = g * Real.log 2 := Real.log_pow _ _
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = g := mul_one _
  rw [totalWeight_eq_finrank] at diffExp
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ ∑ k, logHeight₁ (c k) := Finset.sum_nonneg fun k _ => zero_le_logHeight₁ _
  have hsum : ∑ k, ht (c k) = (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [hsum, ht, div_le_iff₀ hd]
  have e : ((g : ℝ) + 1) * (1 + (∑ k, logHeight₁ (c k)) / Module.finrank ℚ F) * Module.finrank ℚ F =
      (g + 1) * (Module.finrank ℚ F + ∑ k, logHeight₁ (c k)) := by
    field_simp
  rw [e]
  have h3 : (Module.finrank ℚ F : ℝ) * Real.log S ≤ Module.finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left hLogBound_40 hd.le
  nlinarith
end MapConstConstApply
/-- 化简后证明该结论。 -/
theorem coeAevalEqEval : NumberFieldMvPolyCond_13 := by
  intro g s F γ _ _ _ c q t hq hH hvAux
  have hq0Aux : q ≠ 0 := by
    rintro rfl
    exact hH (by simp [subst])
  refine ⟨subst c q, hH, MapConstConstApply.totalDegreeBound_2 c hq.1,
    fun α => MapConstConstApply.coeffLeNatDegree c hq hq0Aux α, ?_⟩
  rwa [← coe_aeval_eq_eval]
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end
section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
/-- 由hliftHcover推出ArithCond_21。 -/
theorem arithAux_32 : Arithmetic.V.SubIffFam.ArithCond_21 :=
  Arithmetic.V.SubIffFam.hliftHcover hliftHcomp coeAevalEqEval coverInverse
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
end

/- P.M65076 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.HomogGenCond_2
open Arithmetic.V.SubIffFam
/-- 由div_nonneg推出AbcStatement.ht非负。 -/
theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_295 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : (b + 2) ^ (2 * a + 4) ≤
    G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithAux
  calc (b + 2) ^ (2 * a + 4) ≤ (a + b + 2) ^ (2 * a + 4) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 由整数约束推出和式的上界。 -/
theorem addBound_9 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (powBoundAux_295 hG b)
/-- 由整数约束推出乘积的上界。 -/
theorem matEqPlace {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x * y + x + y + 1 ≤ G u := by
  refine le_trans ?_ (powBoundAux_295 hG u)
  calc x * y + x + y + 1 = (x + 1) * (y + 1) := by ring
    _ ≤ (u + 2) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (u + 2) ^ 2 := by ring
    _ ≤ (u + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
/-- 用归纳法证明幂的上界。 -/
theorem monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans
                   ((Nat.le_add_right _ 2).trans (addBound_9 hG _))
/-- 由整数约束推出大小关系。 -/
theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : a ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithAux
  exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_138 {u v : ℕ} {A X : ℝ} (hX : 1 ≤ X) (hA : A ≤ v * X) :
    (u : ℝ) * (1 + A) ≤ ((u * v + u + v + 1 : ℕ) : ℝ) * X := by
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have hvAux : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  nlinarith [mul_le_mul_of_nonneg_left hA hu]
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.HomogGenCond_2
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.MvPolyPolyRootClsData Arithmetic.V.EffectiveForm.PolyBounds
  Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.HomogGenCond_2
  Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.CompEqZeroIffSumAlgEquivXInl AbcStatement
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Fintype (card)
/-- 逐点验证ArithCond_10。 -/
theorem hstepHquot (relation : MonotoneCondCond_3) (derivative : CharZeroMvPolyCond_10)
    (factor : NumberFieldPolyCond_3) :
    ArithCond_10 := by
  intro a G G' hstepA hquot hetale hRangeFilter g s F K γ ι _ _ _ _ _ _ c e ρ x hι hγ hρ hx hind
  classical
  have hG := hstepA.1
  have hB : ∀ i, G^[i + 1] g = G (G^[i] g) := fun i => Function.iterate_succ_apply' G i g
  have hValueNonneg_35 : ∀ i {u v : ℕ}, u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[i + 1] g :=
    fun i _ _ hu hvAux => (hB i).symm ▸ matEqPlace hG hu hvAux
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => monotoneGtPow hG g h
  set S := ∑ k, ht (c k) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => valNonneg2 (c k)
  obtain ⟨P, hPb, hP0, hPx⟩ := relation a G hG hetale g s F K γ ι c e ρ x hι hρ hx
  obtain ⟨V, μ, hVW, hV1, hμ, hVx, hCombEqSubMem, hxl⟩ :=
      derivative s F K ι (subst c P) x (x ∘ e) hP0 hind hPx
  have hNatDegreeEq : (subst c P).totalDegree ≤ G^[2] g := by
    refine le_trans ?_ hPb.1
    exact polynomialLeNatDegree _ (fun j => by
      rcases j with k | j
      · exact (totalDegree_C _).le.trans zero_le_one
      · exact (totalDegree_X j).le) P
  have hNatDegreeEq_7 : V.totalDegree ≤ G^[2] g := (totalDegreeBound_5 hP0 hVW).trans hNatDegreeEq
  have hs : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hcard : card (ι ⊕ Option (Fin s)) ≤ 2 * a + 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hLogEq_70 : ∀ α, ht ((subst c P).coeff α) ≤ G (G^[2] g) * (1 + S) := by
    intro α
    rw [mvPolyEq_64, mvPolyEqAeval_9]
    exact hquot _ F γ c _ ⟨_, 1, boundedDegreeSumAlgEquiv (boundedDegreeRename hPb Sum.swap) α,
        boundedDegreeMvPoly_2 _, by simp,
      by simp⟩
  have hHPdegEq := hRangeFilter (G^[2] g) F (ι ⊕ Option (Fin s)) (subst c P) V _ hcard hP0 hNatDegreeEq hLogEq_70 hVW hV1
  set germAux_16 : K := ∑ l, (μ l : K) * x l with hLeTransEq_21
  have hAevalEq_77 : ∀ R : MvPolynomial (ι ⊕ Option (Fin s)) F,
      aeval (fun o : Option (Fin s) => o.elim germAux_16 (x ∘ e)) (mvPolyAux_228 μ R) =
      aeval (elimAux_17 μ x (x ∘ e)) R := by
    intro R
    rw [mvPolyAux_228, ← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun f => aeval f R) (funext fun i => ?_)
    rcases i with l | (_ | i) <;> simp [elimAux_17, hLeTransEq_21]
  set V₁ := mvPolyAux_228 μ V with hV₁
  have hAevalEq_73 : aeval (fun o : Option (Fin s) => o.elim germAux_16 (x ∘ e)) V₁ = 0 := by
    rw [hV₁, hAevalEq_77]; exact hVx
  have hHmono : V₁ ≠ 0 := by
    intro h0
    apply hCombEqSubMem
    rw [← hAevalEq_77, ← pderivEqMvPoly_2, ← hV₁, h0, map_zero, map_zero]
  obtain ⟨V₂, hFactor_3, hFactor_2, hFactor_4, hd0Aux, hminAux⟩ := factor s F K V₁ germAux_16 (x ∘ e) hHmono hind hAevalEq_73
  have hTotalDegreeEq_4 : V₁.totalDegree ≤ G^[2] g := (mvPolyLeTotalDegree_3 μ V).trans hNatDegreeEq_7
  have hTotalDegreeEq_3 : V₂.totalDegree ≤ G^[2] g := (totalDegreeBound_5 hHmono hFactor_3).trans hTotalDegreeEq_4
  have h2 : 2 ≤ G^[2] g := by rw [hB 1]; exact (Nat.le_add_left 2 _).trans (addBound_9 hG _)
  have eqnsAux_3 : ∀ {τ : Type} (i : τ ⊕ (ι ⊕ Option (Fin s))), BddDegA (G^[2] g)
      ((Sum.elim (fun k => X (Sum.inl k))
          (Sum.elim (fun l => C (μ l : ℤ)) (fun o => X (Sum.inr o)))) i :
        MvPolynomial (τ ⊕ Option (Fin s)) ℤ) := by
    intro τ i
    rcases i with k | l | o
    · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
    · refine boundedDegreeMvPoly_4 ?_
      simpa using (hμ l).trans (hNatDegreeEq.trans Nat.lt_two_pow_self.le)
    · exact boundedDegree (by omega) (boundedDegreeMvPoly _)
  have hMvPolyBoundedDegree : ∀ {τ : Type} {m : ℕ} {R : MvPolynomial (τ ⊕ (ι ⊕ Option (Fin s))) ℤ}, BddDegA m R →
      BddDegA (m + m * G^[2] g) (mvPolyAux_198 μ R) := fun hR => aevalLeSupportCoeff hR _ eqnsAux_3
  have hCoeffLeTotalDegree : ∀ β, ht (V₁.coeff β) ≤ G ((V.totalDegree + 1 + V.support.card) +
      (V.totalDegree + 1 + V.support.card) * G^[2] g) * (1 + ∑ α : V.support, ht (V.coeff α)) := by
    intro β
    have hSupportEq_7 : V₁ = mvPolyAux_211 (fun α : V.support => V.coeff α) (mvPolyAux_198 μ (specIdentity V id)) := by
      rw [mvPolyEq_60, mvPolyEqQ V id _ (fun _ => rfl)]
    rw [hSupportEq_7, mvPolyEqAeval_9]
    exact hquot _ F V.support _ _ ⟨_, 1, boundedDegreeSumAlgEquiv
      (boundedDegreeRename (hMvPolyBoundedDegree (specEqBound V id)) Sum.swap) β, boundedDegreeMvPoly_2 _, by simp, by simp⟩
  have hcardCore : card (Option (Fin s)) ≤ 2 * a + 1 := by simp; omega
  obtain ⟨d, hd⟩ : ∃ d, V₂.degreeOf none = d := ⟨_, rfl⟩
  rw [hd] at hd0Aux hminAux
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero hd0Aux.ne'
  have hQ₂ : (optionEquivLeft F (Fin s) V₂).natDegree = d + 1 :=
      (natDegree_optionEquivLeft F V₂).trans hd
  set c' : γ ⊕ (V.support ⊕ V₂.support) → F :=
      Sum.elim c (Sum.elim (fun α => V.coeff α) (fun β => V₂.coeff β))
    with hc'
  obtain ⟨hMvPolySupport_2, hVh, hMvPolySupport⟩ : ∃ hMvPolySupport_2 : MvPolynomial
      ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ (ι ⊕ Option (Fin s))) ℤ,
      mvPolyAux_211 c' hMvPolySupport_2 = V ∧ BddDegA (V.totalDegree + 1 + V.support.card) hMvPolySupport_2 :=
    ⟨specIdentity V fun α => Sum.inr (Sum.inl α), mvPolyEqQ _ _ _ fun _ => rfl,
        specEqBound _ _⟩
  obtain ⟨W₂, hPolyMvPoly_10, hPolyMvPoly_11⟩ : ∃ W₂ : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      W₂.map (mvPolyAux_211 c').toRingHom = optionEquivLeft F (Fin s) V₂ ∧
        PolyDegreeBound (V₂.totalDegree + 1 + V₂.support.card) W₂ :=
    ⟨aevalEq_20 (specIdentity V₂ fun β => Sum.inr (Sum.inr β)), by
        rw [aevalEqEqOptionEquivLeft, mvPolyEqQ V₂ (fun β => Sum.inr (Sum.inr β)) c' fun _ => rfl],
      aevalEq_99 (specEqBound _ _)⟩
  have hℓ : mvPolyAux_211 c' (W₂.coeff (d + 1)) = (optionEquivLeft F (Fin s) V₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hQ₂, ← hPolyMvPoly_10, Polynomial.coeff_map]; rfl
  have hValueNonneg_25 : mvPolyAux_211 c' (W₂.coeff (d + 1)) ≠ 0 := by
    rw [hℓ, Ne, Polynomial.leadingCoeff_eq_zero, EmbeddingLike.map_eq_zero_iff]
    rintro rfl
    simp at hd
  obtain ⟨mvPolyAux_1023, hBmap, hBBound_6⟩ : ∃ mvPolyAux_1023 : Polynomial
      (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      mvPolyAux_1023.map (mvPolyAux_211 c').toRingHom =
          optionEquivLeft F (Fin s) (mvPolyAux_228 μ (pderiv (Sum.inr none) V)) ∧
        PolyDegreeBound (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) mvPolyAux_1023 :=
    ⟨aevalEq_20 (mvPolyAux_198 μ (pderiv (Sum.inr (Sum.inr none)) hMvPolySupport_2)),
      by rw [aevalEqEqOptionEquivLeft, mvPolyEq_60, ← pderivEqMvPoly, hVh],
      aevalEq_99 (hMvPolyBoundedDegree (boundedDegreeMvPoly_5 hMvPolySupport _))⟩
  have hA : ∀ l, ∃ localizationAwayAux_14 : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ),
      localizationAwayAux_14.map (mvPolyAux_211 c').toRingHom =
          optionEquivLeft F (Fin s) (mvPolyAux_228 μ (-pderiv (Sum.inl l) V)) ∧
        PolyDegreeBound (2 * (V.totalDegree + 1 + V.support.card) +
          2 * (V.totalDegree + 1 + V.support.card) * G^[2] g) localizationAwayAux_14 := fun l =>
    ⟨aevalEq_20 (mvPolyAux_198 μ (-pderiv (Sum.inr (Sum.inl l)) hMvPolySupport_2)),
      by rw [aevalEqEqOptionEquivLeft, mvPolyEq_60, map_neg, ← pderivEqMvPoly, hVh],
      aevalEq_99 (hMvPolyBoundedDegree (boundedDegree_5 (boundedDegreeMvPoly_5 hMvPolySupport _)))⟩
  choose localizationAwayAux_14 hMapRingHom hAb using hA
  have he := algebraMapEqAeval_4 c' (x ∘ e)
  have oneLeExpExp : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K),
      evalOver (algebraMap F K ∘ c') (x ∘ e) y q =
        (q.map (mvPolyAux_211 c').toRingHom).eval₂ (aeval (x ∘ e)).toRingHom y := by
    intro q y
    rw [evalOver, Polynomial.eval₂_map, ← he]
  have hsum : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ)) (y : K)
      (D : ℕ),
      (q.map (mvPolyAux_211 c').toRingHom).natDegree ≤ D →
        ∑ k ∈ Finset.range (D + 1), evalAt (algebraMap F K ∘ c') (x ∘ e) (q.coeff k) * y ^ k =
          evalOver (algebraMap F K ∘ c') (x ∘ e) y q := by
    intro q y D hD
    rw [oneLeExpExp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he, Polynomial.coeff_map]
    rfl
  have hIdealInclusionEqDifPos : evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ≠ 0 := by
    rw [he]
    exact fun h => hValueNonneg_25 (hind (h.trans (map_zero _).symm))
  have evalEqNatDegree : ∀ (q : Polynomial (MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ Fin s) ℤ))
      (D : ℕ),
      (q.map (mvPolyAux_211 c').toRingHom).natDegree ≤ D →
        evalOver (algebraMap F K ∘ c') (x ∘ e)
            (evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16)
          (evalIff (W₂.coeff (d + 1)) D q) =
        evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) ^ D * evalOver (algebraMap F K ∘ c')
            (x ∘ e) germAux_16 q := by
    intro q D hD
    rw [evalOver, evalIffEqRange, hsum q germAux_16 D hD]
  have hOneBound_30 : evalOver (algebraMap F K ∘ c') (x ∘ e) germAux_16 mvPolyAux_1023 =
      aeval (elimAux_17 μ x (x ∘ e)) (pderiv (Sum.inr none) V) := by
    rw [oneLeExpExp, hBmap, optionEquivLeftEqAeval_4, hAevalEq_77]
  have hAv : ∀ l, evalOver (algebraMap F K ∘ c') (x ∘ e) germAux_16 (localizationAwayAux_14 l) =
      -aeval (elimAux_17 μ x (x ∘ e)) (pderiv (Sum.inl l) V) := by
    intro l
    rw [oneLeExpExp, hMapRingHom, optionEquivLeftEqAeval_4, hAevalEq_77, map_neg]
  have hAlgebraMapEq_96 : evalOver (algebraMap F K ∘ c') (x ∘ e) germAux_16 W₂ = 0 := by
    rw [oneLeExpExp, hPolyMvPoly_10, optionEquivLeftEqAeval_4]
    exact hFactor_4
  have finiteIndexAux_27 : (evalIff (W₂.coeff (d + 1)) d W₂).degree < ↑(d + 1) :=
    Polynomial.degree_le_natDegree.trans_lt
        (by exact_mod_cast Nat.lt_succ_of_le (evalIffLeD _ d W₂))
  have hDegreeEqMinpoly : (Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂).degree = ↑(d + 1) := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
  have hAlgebraMapCoeff : evalOver (algebraMap F K ∘ c') (x ∘ e)
      (evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16)
      (Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂) = 0 := by
    have h1 := hsum W₂ germAux_16 (d + 1) (by rw [hPolyMvPoly_10, hQ₂])
    rw [hAlgebraMapEq_96, Finset.sum_range_succ] at h1
    rw [evalOver, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, evalIffEqRange]
    linear_combination (evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1))) ^ d * h1
  have hθ : evalAt (algebraMap F K ∘ c') x (rename (Sum.map id e) (W₂.coeff (d + 1)) *
      ∑ l, C (μ l : ℤ) * X (Sum.inr l)) =
          evalAt (algebraMap F K ∘ c') (x ∘ e) (W₂.coeff (d + 1)) * germAux_16 := by
    rw [map_mul, map_sum, hLeTransEq_21]
    congr 1
    · simp [evalAt, eval₂_rename, Sum.elim_comp_map]
    · simp [evalAt]
  have hBD : (mvPolyAux_1023.map (mvPolyAux_211 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    Polynomial.natDegree_map_le.trans (hBBound_6.1.trans (Nat.le_add_right _ _))
  have hAD : ∀ l, ((localizationAwayAux_14 l).map (mvPolyAux_211 c').toRingHom).natDegree ≤
      2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g + (V₂.totalDegree + 1 + V₂.support.card) :=
    fun l => Polynomial.natDegree_map_le.trans ((hAb l).1.trans (Nat.le_add_right _ _))
  have hg : ∀ {i j u v : ℕ}, i + 1 = j → u ≤ G^[i] g → v ≤ G^[i] g → u * v + u + v + 1 ≤ G^[j] g :=
    fun hij hu hvAux => hij ▸ (hB _).symm ▸ matEqPlace hG hu hvAux
  have hfin : ∀ {i u : ℕ}, u ≤ G^[i] g → i ≤ 9 → u ≤ G' g :=
      fun hu hi => (hu.trans (hmono hi)).trans (hstepA.2 g)
  have hValuationEqOne_4 : V.support.card ≤ G^[3] g := by
    refine (supportLeTotalDegree_2 V).trans ?_
    rw [hB 2]
    refine le_trans ?_ (powBoundAux_295 hG _)
    calc (V.totalDegree + 1) ^ card (ι ⊕ Option (Fin s)) ≤
          (G^[2] g + 2) ^ card (ι ⊕ Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hSupportEqBy_12 : V₂.support.card ≤ G^[3] g := by
    refine (supportLeTotalDegree_2 V₂).trans ?_
    rw [hB 2]
    refine le_trans ?_ (powBoundAux_295 hG _)
    calc (V₂.totalDegree + 1) ^ card (Option (Fin s)) ≤ (G^[2] g + 2) ^ card (Option (Fin s)) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (G^[2] g + 2) ^ (2 * a + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23 : G^[2] g ≤ G^[3] g := hmono (by norm_num)
  have zModCastHom_3 : G^[2] g ≤ G^[4] g := hmono (by norm_num)
  have hn₁ : V.totalDegree + 1 + V.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hNatDegreeEq_7.trans h23) hValuationEqOne_4
    omega
  have hn₂ : V₂.totalDegree + 1 + V₂.support.card ≤ G^[4] g := by
    have := hg (by norm_num : 3 + 1 = 4) (hTotalDegreeEq_3.trans h23) hSupportEqBy_12
    omega
  set n₁ := V.totalDegree + 1 + V.support.card with totalDegreeSupport
  set n₂ := V₂.totalDegree + 1 + V₂.support.card with totalDegreeSupport_2
  have hm₁ : 2 * n₁ + 2 * n₁ * G^[2] g ≤ G^[6] g := by
    have h5 := hg (by norm_num : 4 + 1 = 5) hn₁ hn₁
    have h6Aux := hg (by norm_num : 5 + 1 = 6) (u := 2 * n₁) (v := G^[2] g) (by omega)
        (hmono (by norm_num))
    omega
  have hD : 2 * n₁ + 2 * n₁ * G^[2] g + n₂ ≤ G^[7] g := by
    have := hg (by norm_num : 6 + 1 = 7) hm₁ (hn₂.trans (hmono (by norm_num)))
    omega
  set D := 2 * n₁ + 2 * n₁ * G^[2] g + n₂ with denAux_12
  have hAddEq_90 : D + D + D * D ≤ G' g := hfin (i := 8)
      (by have := hg (by norm_num : 7 + 1 = 8) hD hD; omega)
    (by norm_num)
  have hBoundedDegreeEq_5 : BddDegA D (W₂.coeff (d + 1)) := boundedDegree (by omega) (hPolyMvPoly_11.2 (d + 1))
  refine ⟨γ ⊕ (V.support ⊕ V₂.support), inferInstance, c', Sum.inl,
    rename (Sum.map id e) (W₂.coeff (d + 1)) * ∑ l, C (μ l : ℤ) * X (Sum.inr l),
    Polynomial.X ^ (d + 1) + evalIff (W₂.coeff (d + 1)) d W₂,
    evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) mvPolyAux_1023,
    fun l => evalIff (W₂.coeff (d + 1)) (2 * (V.totalDegree + 1 + V.support.card) +
      2 * (V.totalDegree + 1 + V.support.card) * G^[2] g +
          (V₂.totalDegree + 1 + V₂.support.card)) (localizationAwayAux_14 l),
    ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, Polynomial.monic_X_pow_add finiteIndexAux_27, ?_⟩
  rotate_left 6
  · dsimp only
    rw [hθ]
    refine ⟨hAlgebraMapCoeff, algebraMapDerivation c' (x ∘ e) germAux_16 _ (d + 1) _ hDegreeEqMinpoly hValueNonneg_25 hminAux, ?_, fun l => ?_⟩
    · rw [evalEqNatDegree mvPolyAux_1023 _ hBD, hOneBound_30]
      exact mul_ne_zero (pow_ne_zero _ hIdealInclusionEqDifPos) hCombEqSubMem
    · rw [evalEqNatDegree mvPolyAux_1023 _ hBD, evalEqNatDegree (localizationAwayAux_14 l) _ (hAD l), hOneBound_30, hAv l, ← hxl l]
      ring
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    have h4 := hg (by norm_num : 3 + 1 = 4) hValuationEqOne_4 hSupportEqBy_12
    have hPowBound_78 : g ≤ G^[4] g := hmono (i := 0) (by norm_num)
    have h5 := hg (by norm_num : 4 + 1 = 5) (hγ.trans hPowBound_78) (v := V.support.card + V₂.support.card)
        (le_trans (by omega) h4)
    exact hfin (i := 5) (le_trans (by omega) h5) (by norm_num)
  · have hX : (1 : ℝ) ≤ 1 + S := by linarith
    have hcast : ∀ {i j : ℕ}, i ≤ j → ((G^[i] g : ℕ) : ℝ) * (1 + S) ≤
        ((G^[j] g : ℕ) : ℝ) * (1 + S) :=
      fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast hmono h) (by linarith)
    have hV4 : ∀ α, ht (V.coeff α) ≤ (G^[4] g : ℝ) * (1 + S) := fun α =>
      (hHPdegEq α).trans ((addBound_138 (u := G (G^[2] g)) (v := G (G^[2] g)) hX le_rfl).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg (by norm_num : 3 + 1 = 4) (hB 2).ge
                                          (hB 2).ge)
          (by linarith)))
    have hSupportEqBy_5 : ∑ α : V.support, ht (V.coeff α) ≤
        ((V.support.card * G^[4] g : ℕ) : ℝ) * (1 + S) := by
      refine (Finset.sum_le_card_nsmul (Finset.univ : Finset V.support) (fun α => ht (V.coeff α)) _
        fun α _ => hV4 α).trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      ring
    have hCoeffEqBy_8 : ∀ β, ht (V₁.coeff β) ≤ (G^[7] g : ℝ) * (1 + S) := by
      intro β
      refine (hCoeffLeTotalDegree β).trans ((addBound_138 hX hSupportEqBy_5).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      have hu : G (n₁ + n₁ * G^[2] g) ≤ G^[6] g := by
        rw [hB 5]
        refine hG.1 ?_
        have := hg (by norm_num : 4 + 1 = 5) hn₁ zModCastHom_3
        omega
      have hvAux : V.support.card * G^[4] g ≤ G^[6] g := by
        have := hg (by norm_num : 4 + 1 = 5) (hValuationEqOne_4.trans (hmono (by norm_num))) (le_refl (G^[4] g))
        exact le_trans (by omega) (this.trans (hmono (by norm_num)))
      exact_mod_cast hg (by norm_num : 6 + 1 = 7) hu hvAux
    have hCoeffEqBy_6 : ∀ β, ht (V₂.coeff β) ≤ (G^[8] g : ℝ) * (1 + S) := by
      intro β
      refine (hRangeFilter (G^[2] g) F (Option (Fin s)) V₁ V₂ _ hcardCore hHmono hTotalDegreeEq_4 hCoeffEqBy_8 hFactor_3 hFactor_2
          β).trans
        ((addBound_138 (u := G (G^[2] g)) (v := G^[7] g) hX le_rfl).trans
          (mul_le_mul_of_nonneg_right ?_ (by linarith)))
      exact_mod_cast hg (by norm_num : 7 + 1 = 8) ((hB 2).ge.trans (hmono (by norm_num))) le_rfl
    have hPowEq_25 : ((G^[8] g : ℕ) : ℝ) * (1 + S) ≤ G' g * (1 + S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (hmono (by norm_num : 8 ≤ 9)).trans (hstepA.2 g))
          (by linarith)
    intro k
    rcases k with k | α | β
    · have h1 : ht (c k) ≤ S := Finset.single_le_sum (fun k _ => valNonneg2 (c k))
          (Finset.mem_univ k)
      have h2 : 1 ≤ G^[8] g := by
        rw [hB 7]
        exact le_trans (by omega) (addBound_9 hG (G^[7] g))
      have h2' : (1 : ℝ) ≤ G^[8] g := by exact_mod_cast h2
      refine le_trans ?_ hPowEq_25
      show ht (c k) ≤ _
      have := mul_le_mul_of_nonneg_right h2' (by linarith : (0 : ℝ) ≤ 1 + S)
      linarith
    · exact (hV4 α).trans ((hcast (by norm_num : 4 ≤ 8)).trans hPowEq_25)
    · exact (hCoeffEqBy_6 β).trans hPowEq_25
  · have htermA : ∀ l ∈ (Finset.univ : Finset ι), BddDegA (G^[2] g + 1)
        (C (μ l : ℤ) * X (Sum.inr l) : MvPolynomial ((γ ⊕ (V.support ⊕ V₂.support)) ⊕ ι) ℤ) :=
            fun l _ =>
      boundedDegree_3 (boundedDegreeMvPoly_4 (by simpa using (hμ l).trans (hNatDegreeEq.trans Nat.lt_two_pow_self.le)))
          (boundedDegreeMvPoly _)
    refine boundedDegree ?_ (boundedDegree_3 (boundedDegreeRename (hPolyMvPoly_11.2 (d + 1)) (Sum.map id e))
      (boundedDegreeMembership_2 Finset.univ _ htermA))
    rw [Finset.card_univ]
    have ha4 : card ι ≤ G^[4] g := hι.trans ((powBoundAux_50 hG g).trans (hmono (i := 1) (by norm_num)))
    have h5 := hg (by norm_num : 4 + 1 = 5) zModCastHom_3 ha4
    have h6Aux := hg (by norm_num : 5 + 1 = 6) (v := G^[2] g + 1 + card ι)
        (hn₂.trans (hmono (by norm_num))) (le_trans (by omega) h5)
    exact hfin (i := 6) (le_trans (by omega) h6Aux) (by norm_num)
  · have hdd : d + 1 ≤ G^[2] g := hd ▸ (degreeOf_le_totalDegree V₂ none).trans hTotalDegreeEq_3
    refine boundedDegree_7 (polynomialAux_20
        (evalIff_15 (D := d) hPolyMvPoly_11 (hPolyMvPoly_11.2 (d + 1)))
      (by omega)) ?_
    have h5 := hg (by norm_num : 4 + 1 = 5) (u := d) (by omega) hn₂
    exact hfin (i := 5) (by omega) (by norm_num)
  · exact boundedDegree_7 (evalIff_15 (boundedDegree_7 hBBound_6 (by omega)) hBoundedDegreeEq_5) hAddEq_90
  · exact fun l => boundedDegree_7 (evalIff_15
        (boundedDegree_7 (hAb l) (by omega)) hBoundedDegreeEq_5) hAddEq_90
end Arithmetic.V.SubIffFam
end
end
end

/- P.M55257 -/
/- 为消元与特化选取一致的次数界。 -/
section
namespace Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
open Arithmetic.V.SubIffFam
/-- 由bGt推出bGt。 -/
theorem bGtHeight (bGt : MonotoneCondCond) : BGtHeightRootFramesData where
  bGt := bGt
  height := addBoundIdLeIterateOfIdLe
  root := langCond_3
  kernel := aevalHspan
  inverse := hstepNatDegree
  parameters := hcardBoundedDegree
  factor := langCond_2
  generator := hstepHquot fractionRingMvPoly_2 charZeroCharZeroOfInjectiveAlgebra_4 aevalElim_4
  model := Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData.arithAux_32
end Arithmetic.VariantsCore.PrAxioms.ModelValRingFieldAdjoinData
end
