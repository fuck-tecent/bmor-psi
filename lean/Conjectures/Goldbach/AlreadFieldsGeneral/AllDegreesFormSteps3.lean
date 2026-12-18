import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations4
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm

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

/- P.M13151 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.SeparatedFamily
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 改写后证明SubmCond_14。 -/
theorem castAux_19 : SubmCond_14 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s hs
  obtain ⟨-, h2, hN⟩ := hs
  refine ⟨fun e => h2 (by simpa [atTopElim] using congrArg Prod.snd e), fun v => ?_⟩
  have hg : F.E.g v = matZ ℚ (PrimesMass.exMvIdeal (N v)) := by rw [F.E.cast v, F.exIsFac v]
  have hl := PrimesMass.mul160 F.E.toData hg s.1 s.2
  change F.E.toData.degNeEval v ((s.1 : ℚ), (s.2 : ℚ)) ≠ 0
  rw [hl]
  exact Int.cast_ne_zero.2 (sub_ne_zero.2 (hN v))
/-- 由castAux_19推出SubmCondCond_10。 -/
theorem castAux_25 : SubmCondCond_10 := fun _ _ _ => castAux_19
/-- 分情形证明sm42恒等式。 -/
theorem smEqZ {σ : Type} [DecidableEq σ] (Z : σ → sm16) (α γ : σ) : sm42 Z α γ 1 0 = Z := by
  funext β ω
  by_cases h : β = α
  · subst h; simp [sm42]
  · simp [sm42, Function.update_of_ne h]
/-- 分情形证明SubmInjectiveCond。 -/
theorem keySubgroupEquiv (hV : SubmCondZSubm) : SubmInjectiveCond := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, primesCond_5,
      botAux_3, hEx⟩ := hV
  intro A σ _ _ Z z α γ y ρ k H N π hC hαγ hinj hle hH hfin hint
  classical
  have key : ∀ v, ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (sm42 Z α γ 1 (N v))
      (2 * π + 2 * H * Real.exp (z γ - z α)) := by
    intro v
    have h1 := botAux_3 Z z π hC α γ hαγ (N v)
    have aevalAux_81 : |((N v : ℤ) : ℝ)| ≤ (H : ℝ) := by
      have := hle v
      exact_mod_cast this
    have hexpAux := Real.exp_pos (z γ - z α)
    have h2 := primesCond_5 _ z _ (π + 2 * H * Real.exp (z γ - z α)) h1
      (by nlinarith [mul_le_mul_of_nonneg_right aevalAux_81 hexpAux.le])
    obtain ⟨g, hg⟩ := hEx Z _ z π _ hC h2
    refine ⟨g, ?_⟩
    convert hg using 1
    ring
  choose g0A hg0 using key
  let g : Fin k → APF.Ultralimits.sgEquiv := fun v => if N v = 0 then 1 else g0A v
  have hb : ∀ v, (N v).natAbs ≤ H := fun v => by
    have := hle v
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  let E : AGG.SuppDeg A k :=
    { g := fun v => matZ ℚ (PrimesMass.exMvIdeal (N v))
      det := fun v => by simp [matZ, Matrix.det_fin_two]
      pairwise_point_ne := fun v w hvw e => hvw (hinj (by
        simp [matZ] at e
        first | exact_mod_cast e.symm | exact_mod_cast e))
      z := fun v => g v • y
      R := fun _ => ρ
      int := fun v => TransIsLtOne.mapTopBot (A := A.toGsGeo) hint (g v)
      exIsFac := fun v => PrimesMass.exMvIdeal (N v)
      cast := fun _ => rfl
      one := fun v => by simp [Matrix.det_fin_two]
      fin := fun v => hfin.valStrictBd (g v)
      H := H
      bound := fun v => by
        unfold maxAbs
        refine Finset.sup_le fun p _ => ?_
        have h1 := hb v
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [PrimesMass.exMvIdeal, Int.natAbs_neg] <;> omega }
  refine ⟨⟨g, fun v h => if_pos h, fun v => ?_, E, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl,
      hinj, hle⟩⟩
  by_cases h : N v = 0
  · have e : g v = 1 := if_pos h
    have h0 : 0 ≤ 2 * π + 2 * H * Real.exp (z γ - z α) :=
      le_trans (by simp only [eventProb]; exact MeasureTheory.measureReal_nonneg) (hg0 v)
    rw [e, h, smEqZ]
    change eventProb (fun ω => ∃ β, Z β ω ≠ Z β ω) ≤ _
    simpa [eventProb] using h0
  · have e : g v = g0A v := if_neg h
    rw [e]
    exact hg0 v
/-- 由hV推出SubmCondCond_5。 -/
theorem arithFilter_4 : SubmCondCond_5 := fun hV _ _ => keySubgroupEquiv hV
end Arithmetic.E.PminBigOperators.WinWt.SeparatedFamily
end
end

/- P.M07946 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
namespace Arithmetic.E.PminBigOperators
open Arithmetic.E.InlH
/-- 由argumentAux_79推出SubmCondCond。 -/
theorem offData_2 (hV : SubmCondZSubm) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond)
    (argumentAux_79 : SubmCondCond_5)
    (argumentAux_89 : SubmCondCond_10)
    (argumentAux_70 : SubmCondCond_19)
    (argumentAux_76 : SubmCondCond_24)
    (argumentAux_63 : SubmCondCond_13)
    (argumentAux_61 : SubmCondCond_4)
    (argumentAux_75 : SubmCondCond_18)
    (argumentAux_78 : SubmCondCond_3)
    (argumentAux_82 : SubmCondCond_6) :
    SubmCondCond := by
  have keySubgroupEquiv : SubmInjectiveCond := argumentAux_79 hV hW hR
  have castAux_19 : SubmCond_14 := argumentAux_89 hV hW hR
  have mulSubSumSubDistrib : ArithCond_65 := argumentAux_70 hV hW hR
  have offData : SubmSupportMonomialCond := argumentAux_76 hV hW hR castAux_19
  have hsDistNonneg : SubmCond_18 := argumentAux_63 hV hW hR castAux_19
  have kposIsCoprimeZeroLeft : SubmPrimesCond := argumentAux_61 hV hW hR castAux_19 offData hsDistNonneg
  have dsimpZMod : NumberFieldFinrankCond_14 := argumentAux_75 hV hW hR
  have resAux_2 : SubmPminCond := argumentAux_78 hV hW hR castAux_19 offData
  have hCastEq_2 : SubmLocCond_3 := argumentAux_82 hV hW hR castAux_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resAux_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
/-- 由argumentAux_65推出ArithCond_74。 -/
theorem arithAux_149 (hV : SubmCondZSubm) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond) (hF : SubmCondCond)
    (argumentAux_65 : ArithCond_112) : ArithCond_74 :=
  argumentAux_65 hV hW hR hF
end Arithmetic.E.PminBigOperators
end

/- P.M62913 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperators.WinWt.MassSqrtSq
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 由线性关系推出幂恒等式。 -/
theorem powEqRange_2 {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : SeparatedFamily Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.saMvP (atTopElim t)) :
    radius (F.fiber t).negShift ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.sumR), FMS.rank (F.E.sections (e + 1)) -
        (2 * F.E.sumR + 1) * ∑ v, (F.E.z v).mom1 - F.E.sumR * (F.E.sumR + 1) * A.M.mass -
        (∑ v, (F.E.z v).mom1) ^ 2 := by
  have a := BinFm.Data.rangeEqSum F.E.toData ht.1
  have b := BinFm.Data.sum3 F.E.toData ht.1
  rw [BinFm.Data.stepVarEq F.E.toData ht] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2F.pow3 hm, SeparatedFamily.fiber]
  rw [b]
  linarith
/-- 改写后证明SubmCond_18。 -/
theorem hsDistNonneg (oneInfty2 : SubmCond_14) : SubmCond_18 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ radius (F.fiber s).negShift := dist_nonneg
  have n2A : 0 ≤ radius (F.fiber s').negShift := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq n2A, powEqRange_2 F s (oneInfty2 F s hs),
      powEqRange_2 F s' (oneInfty2 F s' hs')]
/-- 由oneInfty2推出SubmCondCond_13。 -/
theorem arithFilter_5 : SubmCondCond_13 := fun _ _ _ oneInfty2 => hsDistNonneg oneInfty2
end Arithmetic.E.PminBigOperators.WinWt.MassSqrtSq
end
end

/- P.M82805 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperators.WinWt.CastNonnegBigOperators
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.PminBigOperators
/-- 由线性关系推出ArithCond_112。 -/
theorem arithCond_56 : ArithCond_112 := by
  intro _hV isAffineOpen_4 fibreAux_2 hF
  obtain ⟨-, -, -, -, onePtD, -, hunitAux_4, -, corollariesAux_535⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs htsAux
  obtain ⟨hk0Aux, zeroLeCardDistinct⟩ := hk
  have ht0Aux : (0 : ℝ) ≤ t := by
    have h1 := hB.hLe_6.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact HtsPmin.sEval F S b C J t t a e p m s hN hB ht0Aux le_rfl ha hk0Aux zeroLeCardDistinct hH hρ hD htsAux
    (corollariesAux_535 n S.κ _ _ S.hValueNonneg_3 hI).2
    (onePtD F S s hy hs).2.2.2
    (fun T hT hp => (hunitAux_4 F S s a e p m T hn hαγ hL hy hR hI hk0Aux hp hs hT).1)
end Arithmetic.E.PminBigOperators.WinWt.CastNonnegBigOperators
end

/- P.M60837 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
namespace Arithmetic.E.PminBigOperators.WinWt.SubmSupportMonomialCond
open Arithmetic.E.PminBigOperators Arithmetic.E.PminBigOperators.WinWt.CoeSumSumFilter
/-- 验证SubmCondCond_19。 -/
theorem arithFilter_8 : SubmCondCond_19 := fun _ _ _ => mulSubSumSubDistrib
/-- 由hoff推出SubmCondCond_24。 -/
theorem offData_3 : SubmCondCond_24 := fun _ _ _ hoff => offData hoff
end Arithmetic.E.PminBigOperators.WinWt.SubmSupportMonomialCond
end

/- P.M81860 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
namespace Arithmetic.E.PminBigOperators.WinWt.NumberFieldFinrankCond_14
open Arithmetic.E.PminBigOperators
/-- 由dsimpZMod推出SubmCondCond_18。 -/
theorem formMonic : SubmCondCond_18 := fun _ _ _ => WinWt.CoeIntIsUnitIffIsCoprimePrimeIff.dsimpZMod
end Arithmetic.E.PminBigOperators.WinWt.NumberFieldFinrankCond_14
end

/- P.M11885 -/
/- 考察剪切变换下的距离与算术次数。 -/
section
namespace Arithmetic.E.PminBigOperators
open Arithmetic.E.InlH
/-- 由offData_2推出SubmCondCond。 -/
theorem offDataArith : SubmCondCond :=
  offData_2 arithElimInr arithAux_83 arithFilter_2
    WinWt.SeparatedFamily.arithFilter_4
    WinWt.SeparatedFamily.castAux_25
    WinWt.SubmSupportMonomialCond.arithFilter_8
    WinWt.SubmSupportMonomialCond.offData_3
    WinWt.MassSqrtSq.arithFilter_5
    WinWt.SubmPrimesCond.arithFilter_7
    WinWt.NumberFieldFinrankCond_14.formMonic
    WinWt.SubmPminCond.completionEqGoodReduction
    WinWt.SubmLocCond_3.arithFilter_6
/-- 由arithAux_149推出ArithCond_74。 -/
theorem arithAux_71 : ArithCond_74 :=
  arithAux_149 arithElimInr arithAux_83 arithFilter_2 offDataArith WinWt.CastNonnegBigOperators.arithCond_56
end Arithmetic.E.PminBigOperators
end

/- P.M65696 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
namespace Arithmetic.E.UFRep
/-- 由arithElimInr推出var。 -/
theorem varArith : VarRepInlCondLiouvilleData where
  var := arithElimInr
  leAddRightGood := arithAux_83
  rep := InlH.arithFilter_2
  arithArithFilter := InlH.arithArithFilter
  fib := PminBigOperators.offDataArith
  arithAux_71 := PminBigOperators.arithAux_71
  steps :=
    let ⟨e1, e2, i1A, w1A, mk, isHomogeneousEqSum, prodEqMul, r1, r2, _, sumSm2⟩ := BoundCond.hUSupAtomDeg
    ⟨e1, e2, i1A, w1A, mk, isHomogeneousEqSum, prodEqMul, r1, r2, sumSm2⟩
  cardBd := UnivFilterH.indepTop arithElimInr arithAux_83 InlH.arithFilter_2
  exact := ValMvP.bGt
  unifEqRoot := AtomRulesTh.WinWt.rulesForAllData AtomRulesTh.cardDep AtomRulesTh.relativeInequalityAtDistCond AtomRulesTh.hokRelativeInequalityAt AtomRulesTh.ruleUnfold
      AtomRulesTh.WinWt.ruleForAllData
end Arithmetic.E.UFRep
end

/- P.M07491 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出ArithCondTypCond。 -/
theorem hyHi : ArithCondTypCond := by
  intro parAux_21 fderivAux_19 lamAux_85 hyAux_4 hyAux_3 A n K hK 𝒜 σ _ _ _ _ Z w a b y y' e e' i i' c c' hF hy hy'
    hi hi' hc
  have hμ := hK.valueNonneg_10
  have hByEq_2 := hK.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have hTraceIntermediateField : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
  have hTrdegEq := hK.oneBound_26
  have hcc : (c : ℝ) + c' + 1 ≤ (K.Q : ℝ) ^ 60 := by
    have h₁ : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have h₂ := hK.powLeF (i := 59) (j := 60) (by norm_num)
    have h₃ := hK.oneLeLam 59
    push_cast at h₁
    linarith
  have hAddLeFoldl : (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 < K.S.card := by
    refine hK.xLtCard ?_
    calc (c : ℝ) * K.μ + c' * K.μ + K.S.lamBinEntropy_2 ≤ ((c : ℝ) + c' + 1) * K.μ := by nlinarith
      _ ≤ (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hcc hμ
  have hPowEq_34 : c + c' ≤ K.Q ^ 200 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num))
  have hlowAux := (hyAux_3 K hK).low c y hy.1 (le_trans (Nat.le_add_right c c') hPowEq_34)
  have hLowEq_3 := (hyAux_3 K hK).low c' y' hy'.1 (le_trans (Nat.le_add_left c' c) hPowEq_34)
  have hπ := hK.arithmeticOrder.1
  have lower : ∀ (d : σ × Fin n → ℝ≥0) (x : A.M.F) (f : ℝ) (j m : ℕ), 10 ≤ j → K.ssrMvP Z w d x f j m →
      K.S.SmBd Z w d x f ((10 : ℕ) * K.π) (m * K.μ) := by
    intro d x f j m hj hx
    refine (parAux_21 K.S).mono hx.2 le_rfl fun P hP hR => (lamAux_85 K.S P Z w d x f _ hP hR).opTgt x f _
      (by simp) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hπ.le
  have hM := hyAux_4 K.S Z w a b y y' e e' _ _ _ hF hlowAux hLowEq_3 (lower a y e i c hi hy)
    (lower b y' e' i' c' hi' hy') hAddLeFoldl
  refine ⟨hM.1.trans (by linarith), hM.2.1.trans (by nlinarith), hM.2.2.1, hM.2.2.2.2,
    (fderivAux_19 K.S a b).2.2⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits
/-- 化简后证明saMvP。 -/
private theorem arithAllDegreesForm_14 {σ : Type} [Fintype σ] (Z : σ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 由prodSubms推出ResGeo.Loc。 -/
private theorem locAux_34 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16)
    (hZImpl : ∀ α, ResGeo.Loc (Z α)) (β : τ) : ResGeo.Loc (eNNRealId φ Z β) :=
  (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β
/-- 由线性关系推出HeightTransferCond_6。 -/
theorem varArithHComp : HeightTransferCond_6 := by
  intro X _ _ _ σ _ Z pt hZImpl
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -,
      liftCond_216, dvdTrans_2,
    -, -, -, -, -⟩ := E.UFRep.varArith.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact arithAllDegreesForm_14 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : saMvP (submAux_21 g (submAux_21 g' Z)) (submAux_21 g (eNNRealId φ' Z)) p' :=
        hHComp_2 _ _ _ g (fun α => (hZImpl α).locA g') (locAux_34 φ' Z hZImpl) hg'
      have h2 : saMvP (eNNRealId φ' (submAux_21 g Z)) (eNNRealId φ' (eNNRealId φ Z)) p :=
        hzAux_2 (submAux_21 g Z) (eNNRealId φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact dvdTrans_2 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
namespace SubmSubgroupEquivCond_3
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_151 (hK : K.LamLowDepData) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.tiA 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.tiA 60 / 3 := by
  obtain ⟨hLog18, -⟩ := hK.nodes
  obtain ⟨hPadicIntEqMul, hSizeLePow, -, hErrEqMulLeMulOfNonnegRight⟩ := hK.cardGt2
  have hQ := hK.leTransOnePosLe
  have hNodes := hK.powBd2 60
  have hPowEq_180 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast hLog18
  have hk1Aux : (1 : ℝ) ≤ K.k := (hK.oneLeLam 122).trans hPowEq_180
  have he := hK.valPos4 60
  have kAux : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.tiA 60 ^ 2 := by
    have h6Aux := Real.sq_sqrt kAux
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.hValuePos_2
  have hOneBound_22 := hK.levelLeOne
  have hAddLeLog : 0 ≤ K.k * K.tiA 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩, Real.sqrt_le_iff.2 ⟨hAddLeLog, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.tiA 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have hlam : K.lam = (K.Q : ℝ) ^ 60 * K.tiA 60 := by
      rw [hK.powEq_4 (a := 60) (i := 0) (j := 60) rfl, RealDep.LamLowDepData.lamEq_3]
    have hnk := hK.mulLeLam
    rw [hlam] at hnk
    have hPowEq_307 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have hQ2Aux : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have hE2Core : 0 ≤ ((K.Q : ℝ) ^ 60 * K.tiA 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.tiA 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.tiA 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.tiA 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.tiA 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.tiA 60 ^ 2 := by rw [hPowEq_307]
        _ ≤ K.k * K.tiA 60 ^ 2 := by gcongr
    have hk0Aux : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.tiA 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.tiA 60 / 3) ^ 2 := by ring
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_132 (hK : K.LamLowDepData) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, sqrtAux_22, -, -, -, -, -, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hMulEq_55 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast sqrtAux_22
  push_cast at hMulEq_55
  have hη := K.S.hValuePos_2
  have hOneBound_22 := hK.levelLeOne
  have hD := hK.valuePos_12
  have hValuationEqValuationLeOneIff := hK.low.2.2.1
  have hByEq_2 := hK.lamBinEntropy_2.2.2
  have hValRingNonneg_3 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.powLeF (i := 0) (j := 20) (by norm_num)
  have kAux : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.valueNonneg_10
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have hPowEqPowPos_7 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right hValRingNonneg_3 (mul_nonneg kAux hD.le)).trans hByEq_2
  have hMulEqMulLeOfLeOneLeft_4 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ hOneBound_22
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have hJA := hK.valuePos_3
      nlinarith
    nlinarith
  linarith
end SubmSubgroupEquivCond_3
open SubmSubgroupEquivCond_3 in
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出该结论。 -/
theorem fibreHframe : HeightTransferCond_24 := by
  intro algMapGt _ move_coordinatePartition fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc hNeA hilAux hinj hNle hFilterGt
    hrep hframe algMap147
  obtain ⟨hfin, hlab, hDy⟩ := hFilterGt
  obtain ⟨hLog18, sqrtAux_22, hAddBound_22, hPowEq_31, -, hAlgebraMapBound_9, hNodes_5, hAckBoundEqMulLeOfLeOneLeft⟩ := hK.nodes
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hLog18
  have hzDCore : ∀ v, A.D (g v • y) = A.D y := fun v => A.actAbsEq (g v) hfin
  obtain ⟨C⟩ := K.S.bGt.evalEqMap.cardAux_4 K.k K.ρ₀ K.k N (fun v => g v • y) hinj hNle hk1Aux
    fun v => ⟨hfin.valStrictBd (g v), TransIsLtOne.mapTopBot hlab (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [hzDCore]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have hJA := hK.oneBound_6
  have hFacE := hK.valuePos_12
  have hValuationEqValuationLeOneIff := hK.low.2.2.1
  have algMap148 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.matrixZModEqPow
  have hMulEq_55 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast sqrtAux_22
  have hMulEq_134 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have hPowEqPowLePowLeft_5 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left hDy (Nat.cast_nonneg _)).trans hAddBound_22
  have hFinrankEqBy_14 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨hPadicIntEqMul, hSizeLePow, -⟩ := hK.cardGt2
      exact_mod_cast le_trans hSizeLePow (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hPadicIntEqMul)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.bGt.evalEqMap.height C s hsN
    refine ⟨hf, hl.mono (sqrtAux_22.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * localHeight s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ hMulEq_134 hMulEq_55 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * logFinrank_2 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have hMinLeLeftEq : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have hJ0Aux : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right hMinLeLeftEq hJ0Aux]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (algMap148.trans hMinLeLeftEq) hJ0Aux]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have hallAux : K.S.EvalGtNcard ((1 : ℕ) * K.μ) fun P => MatrixCond_2 P w' ∧ ∀ v, K.S.MatrixCondZModCond P Z
        (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w') a (g v • y) (K.tiA 60)
          ((99 : ℕ) * K.π) :=
      (algMapGt K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (move_coordinatePartition K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (algMap147 v).1 (algMap147 v).2⟩
    have hinj2 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h hNeA
      · exact absurd h.symm hNeA
      · rfl
    have hENNRealGt : ∑ _β : Unit, (eNNRealLeMetric n K.S.κ (fun j => a (α, j)) - eNNRealLeMetric n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (Arithmetic.E.PminBigOperators.offDataArith.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.hValueNonneg_3 hilAux).2
    have hX : ∑ v, A.D (g v • y) + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : localHeight s + K.k + 1 ≤ 5 * K.J := by linarith
    have hFibreEq := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.tiA 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) hinj2 (fun _ => hilAux) hENNRealGt hsN hPowEq_31 hX hT
      hallAux
    obtain ⟨hη₁, hη₂⟩ := mulBoundAux_151 hK
    have hm := addBound_132 hK
    refine (algMapGt K.S).mono hFibreEq ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.tiA 60 := mul_nonneg (Nat.cast_nonneg _) (hK.valPos4 60).le
      linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits APF.ResGeo
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
namespace SubmSubgroupEquivCond_2
/-- 整理多项式得valLtOne恒等式。 -/
private theorem inlInrEqMul {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    valLtOne S (inlInr_5 a a) 0 = √2 * valLtOne S a 0 := by
  unfold valLtOne sections
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, inlInr_5, cardEqT]
  ring
end SubmSubgroupEquivCond_2
/-- 由多项式不等式推出该结论。 -/
theorem transferArith : HeightTransferDepCondCond_6 := by
  intro finishAux transfer finishAux_3 finishAux_5 arithCond A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c hZImpl hy hc
  obtain ⟨hSubmCondEq, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, uXYAux, hArith_4, -, -, -, hArith_3, -⟩ := Arithmetic.E.arithElimInr
  choose I hI using hZImpl.1
  obtain ⟨V, I', hdisj, hV⟩ := uXYAux (Finset.univ.biUnion I) z
  have elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := hArith_4 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      hZImpl (fun _ => le_rfl) (by simp [eventProb])
    simpa using h
  have hLocEqInr : ∀ β, Loc (V β) := fun β => elimAux_171.1 (.inr β)
  obtain ⟨g, hoff⟩ := hArith_3 Z V 0 hZImpl.1 hLocEqInr (by rw [hV.2]; exact hZImpl.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have relIndexAux_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    omega
  have bGt := arithCond K hK
  have hSubmCondEqBGt : K.SubmCond_8 c (g • y) := (bGt.mv g y hSubmCondEq.1).2.2.1 c hSubmCondEq
  have ht := transfer K.S y (g • y) (bGt.low c y hSubmCondEq hQ) (bGt.low c (g • y) hSubmCondEqBGt hQ)
  refine ⟨g, V, elimAux_171, ⟨?_, ?_⟩, SubmSubgroupEquivCond_2.inlInrEqMul K.S a⟩
  · have h := bGt.box c c y (g • y) hSubmCondEq hSubmCondEqBGt (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (finishAux K.S).mono ((finishAux K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.leMulOfOneLeLeftMulLeMulOfNonnegLe, hK.valueNonneg_10]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.MatrixCondZModCond P V w a (g • y) e (i * K.π) := by
        simpa using (finishAux_3 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 hZImpl.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := finishAux_5 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.algIndepEqZero hP hZImpl.1 hLocEqInr hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.oneBound_26])⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
/-- 由整数约束推出所需的i存在。 -/
private theorem rangeInclusionEqDep (hR : RangeInclusionDepDepData K dep τ) (β : InrD dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), rangeInc K τ (G.InrD.submatId β) = (i : ℕ) + 1 ∧
      algMap K dep τ (β, false) = .inl (β, i) := by
  refine ⟨Fin.ofNat _ ⌈(τ (G.InrD.submatId β) : ℝ) * (K.Q : ℝ) ^ 13⌉₊, ?_, rfl⟩
  have h := (hR.ringHomMembership_2 (G.InrD.submatId β)).2.1
  unfold rangeInc at h ⊢
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
omit [Fintype ι] in
/-- 改写后证明depAux_8恒等式。 -/
private theorem depEqRange_3 (u : ℤ) (β : InrD dep) {i : Fin (K.Q ^ 13 + 1)}
    (hrrCore : rangeInc K τ (G.InrD.submatId β) = (i : ℕ) + 1) (hb : algMap K dep τ (β, false) = .inl (β, i))
    (w : toLexA K dep → ℤ) :
    depAux_8 K dep τ u w (algMap K dep τ (β, false)) =
      (∑ k ∈ Finset.range ((i : ℕ) + 1),
        u ^ ((i : ℕ) + 1 - (k + 1)) * w (zModGtSub K dep β (k + 1))) +
        u ^ ((i : ℕ) + 1) * w (.inr (β, false)) := by
  simp only [hb, depAux_8, hrrCore, le_refl, ↓reduceIte]
  rw [show (i : ℕ) + 2 = (i : ℕ) + 1 + 1 from rfl, Finset.sum_range_succ']
  simp only [zModGtSub, Nat.sub_zero]
section REqIsGalois
variable [DecidableEq ι]
/-- 化简后证明depAux_21恒等式。 -/
private theorem depEqInl (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ) (x : DepMatrixCarrier K dep)
    (c : K.C) :
    depAux_21 K dep y v (.inl x, c) = v (.inl x, c) := by
  simp [depAux_21, topBot_2]
/-- 化简后证明depAux_21恒等式。 -/
private theorem depEqInr (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ)
    (β : InrD dep) (c : K.C) :
    depAux_21 K dep y v (.inr (β, false), c) =
      v (.inr (β, false), c) + y (G.InrD.submatId β) c * v (.inr (β, true), ∅) := by
  simp [depAux_21, topBot_2]
/-- 化简后证明depAux_21恒等式。 -/
private theorem depEqInr_2 (y : ι → K.C → ℤ) (v : toLexA K dep × K.C → ℤ)
    (β : InrD dep) (c : K.C) :
    depAux_21 K dep y v (.inr (β, true), c) = v (.inr (β, true), c) := by
  simp [depAux_21, topBot_2]
/-- 逐点验证dep11恒等式。 -/
private theorem depEq_42 (hR : RangeInclusionDepDepData K dep τ) (z : ι → K.C → ℤ)
    (v : toLexA K dep × K.C → ℤ) :
    dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id) := by
  funext ⟨α, c⟩
  simp only [Function.comp_apply, Prod.map, id, dep11, matrixDep_3, topBot_2, hR.injectiveAux_2.eq_iff]
  rfl
/-- 逐点验证powNeZero恒等式。 -/
private theorem depEq_31 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (y : ι → K.C → ℤ)
    (v : toLexA K dep × K.C → ℤ) :
    powNeZero (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep (fun l I => y l I * u ^ rangeInc K τ l)
        (powNeZero (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id) := by
  funext ⟨⟨β, b⟩, c⟩
  cases b with
  | false =>
    obtain ⟨i, hrrCore, hb⟩ := rangeInclusionEqDep hR β
    have hsum : ∀ β' : InrD dep, ((β', false) : mat2 dep) = (β, false) ↔ β' = β := fun β' => by simp
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, hsum]
    rw [depEqRange_3 u β hrrCore hb, depEqRange_3 u β hrrCore hb]
    simp only [zModGtSub, depEqInl, depEqInr, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hrrCore]
    simp only [algMap, depAux_8]
    ring
  | true =>
    simp only [Function.comp_apply, Prod.map, id, powNeZero, matrixDep_3, topBot_2, algMap, depAux_8, depEqInr_2]
    simp
end REqIsGalois
/-- 改写后证明所需的f存在。 -/
private theorem depEqInl_4 (hR : RangeInclusionDepDepData K dep τ) (u : ℤ) (β : InrD dep) :
    ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false)) := by
  obtain ⟨i, hrrCore, hb⟩ := rangeInclusionEqDep hR β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  rw [depEqRange_3 u β hrrCore hb, hrrCore]
  rfl
/-- 由hR推出该结论。 -/
theorem depDepEq_2 : DepCondHeightTransferCond_6 := by
  intro hR A n ι _ _ K dep τ hN hS
  have h : RangeInclusionDepDepData K dep τ := hR K dep τ hN hS
  exact ⟨depEq_42 h, fun y v x c => depEqInl y v x c, depEq_31 h,
    depEqInl_4 h⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M57641 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 atomSupEq)
namespace StdOrderReductionHypothesesCond
/-- 用归纳法证明求值恒等式。 -/
theorem evalEq_133 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)
/-- 改写后证明IsUnit。 -/
theorem isUnitAux_11 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hNeA : q ≠ p) :
    IsUnit ((q : ℕ) : WittField p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (ResGeo.PFC p) p q).1 h
  exact hNeA ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm
end StdOrderReductionHypothesesCond
open StdOrderReductionHypothesesCond in
/-- 逐点验证该结论。 -/
theorem congruenceLiouville : DepCondLiouvilleCond_7 := by
  intro liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22 liouvilleAux_23 liouvilleAux_27 congruence
    liouville reduction liouvilleAux_24 A T K s m Q' hK hT hOne hQ hQ' M hM hlpAux
  have hN : K.LamLowDepData := hK.num
  obtain ⟨hsh, hlen, hcard, -, equivFin2, hEquivFinIff, hHcardEquivFin_2, hHcardEquivFin⟩ := liouvilleAux_28 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.subsetAdjoinInlMem
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeIntermediateField : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have logAux_165 : normFinrank M ≤ K.Q * K.J :=
    hlpAux.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le)
  obtain ⟨a, haM, rulesAux_11⟩ := hPointRepEq K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM logAux_165
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := othersAux T a Q' M equivFin2 y e hK hQ' hEquivFinIff hcard hy
  obtain ⟨V⟩ := liouvilleAux_22 a hK hsh
  have hslCore : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω := fun r hr =>
    ⟨hHcardEquivFin_2 r hr, rulesAux_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := liouvilleAux_24 T a V s m Q' M m₀ equivFin2 y e c hN hT hOne hQ hM haM hy hslCore hc
    (liouvilleAux_23 a hN hsh V) (liouvilleAux_27 a hN hsh V) (congruence a hN hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := Arithmetic.E.UFRep.varArith.unifEqRoot T s m hT
  let g : E.AtomRulesTh.RelativeAt T → G.DepTight T.dep (T.ι → K.C → ℤ) :=
    G.DepTight.map fun v : E.AtomRulesTh.Pt T => c v.1
  have hok : ∀ x ∈ (E.AtomRulesTh.unifEqRoot T s).map (fun x => x.map g), x.ForAllA a.SrLam := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact sm6.ForAllA.accCard (q := fun i => a.SrLam (g i)) (fun i hi => (sm6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have htLeRk : (((E.AtomRulesTh.unifEqRoot T s).map fun x => x.map g).map saMvP2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (saMvP2 ∘ fun x : sm6 (E.AtomRulesTh.RelativeAt T) => x.map g) = saMvP2 :=
      funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realAux_31, hPowBound_76, hSubringGtMvPoly, E', hEImpl, hred⟩ :=
    reduction a hN hsh V ((E.AtomRulesTh.unifEqRoot T s).map fun x => x.map g) M hok htLeRk hM logAux_165 m₀ hc.ne.1
      hc.ne.2
  have hLogBound_46 : IsUnit (((a.q : ℕ) : ℕ) : WittField P.1) :=
    isUnitAux_11 a.q.2 fun h => realAux_31 (Subtype.ext h.symm)
  obtain ⟨w, withZeroAux, hvalAux⟩ :=
    liouvilleAux_25 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : WittField P.1) ^ a.PrimrecConstCond l) hPW hEImpl fun l =>
      hSubringGtMvPoly.mul (hLogBound_46.pow _)
  have hσ := hN.lamLeSig
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.rkBd P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, mat2 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => realAux_31 (Subtype.ext h), hPowBound_76,
    ?_, hEImpl, withZeroAux, ?_, ?_, ?_⟩
  · rw [RealDep.LamLowDepData.sigEq_2]
    exact K.S.cont P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.powLeF (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.powBd15
    linarith [hσ.1, hN.starPos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.sigPosAux.le (by linarith [hσ.2, hN.lamStrictBd]) 3
      _ ≤ _ := (hN.subA P hPW).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ equivFin2, ∀ l, P.2 m₀ * ((a.q : ℕ) : WittField P.1) ^ a.PrimrecConstCond l * y' v l =
        P.2 (K.val (c v l)) := by
      intro v hvAux l
      rw [hc.val v hvAux l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l,
        ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realAux_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powBd2 4) (by positivity), negYAux]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left realAux_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomSupEq] at h1
    have h2 : (x.map g).eval (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.DepTight.map fun v : E.AtomRulesTh.Pt T => y' v.1)).eval
          (subAux_29 (K.S.ξ P.1) E' w K.sig) := by
      rw [sm6.eval17, sm6.eval17]
      exact evalEq_133 (hHcardEquivFin x hx) fun i hi => (hvalAux (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M98711 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
namespace OrderReductionHypothesesDepCond
/-- 由整数约束推出l.length的上界。 -/
private theorem sumBound_81 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sumBound_81 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
/-- 定义encodeBd的取值规则。 -/
private def encodeBd {α : Type} : sm6 α → List α
  | .atom a => [a]
  | .sup x y => encodeBd x ++ encodeBd y
  | .inf x y => encodeBd x ++ encodeBd y
/-- 用归纳法证明encodeBd恒等式。 -/
private theorem encodeBoundEq_3 {α : Type} (x : sm6 α) : (encodeBd x).length = saMvP2 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [encodeBd, saMvP2, ih, ih']
  | inf x y ih ih' => simp [encodeBd, saMvP2, ih, ih']
/-- 用归纳法证明x.ForAllA。 -/
private theorem encodeBoundForAllData {α : Type} (q : α → Prop) (x : sm6 α) :
    (∀ a ∈ encodeBd x, q a) → x.ForAllA q := by
  induction x with
  | atom a => intro h; exact h a (by simp [encodeBd])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBd, ha]),
      ih' fun a ha => h a (by simp [encodeBd, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBd, ha]),
      ih' fun a ha => h a (by simp [encodeBd, ha])⟩
end OrderReductionHypothesesDepCond
open OrderReductionHypothesesDepCond in
/-- 由线性关系推出该结论。 -/
theorem cardLtOfLtOfLe : DepCondLiouvilleCond_9 := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeIntermediateField : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hLog18 : T.k ≤ K.Q := h.k.trans hMLeIntermediateField
  have hOneBound_44 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => saMvP2 (r.K T.o)).sum :=
          sumBound_81 _ _ fun r _ => oneBd17 _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have hWordsEq := (E.UFRep.varArith.unifEqRoot T s m h).2.1
  set equivFin2 : List T.V := ((E.AtomRulesTh.unifEqRoot T s).flatMap fun x => (encodeBd x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hEquivFinIff
  have hlen : equivFin2.length ≤ K.Q := by
    have h1 : ((E.AtomRulesTh.unifEqRoot T s).flatMap fun x => (encodeBd x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.AtomRulesTh.unifEqRoot T s).map fun x => ((encodeBd x).map fun i => i.y.1).length).sum
          = ((E.AtomRulesTh.unifEqRoot T s).map saMvP2).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, encodeBoundEq_3]
        _ ≤ 35 * m ^ 3 := hWordsEq
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hEquivFinIff, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans hMLeIntermediateField, fun r hr => ?_,
    equivFin2, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (Arithmetic.G.InrD T.dep) ≤ Fintype.card T.ι * T.n :=
          E.AtomRulesTh.cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact hOneBound_44.trans hMLeIntermediateField
  · have hrule := h.wf.rule r hr
    have hK := hrule.2.1
    unfold Arithmetic.SmRules.K at hK
    rw [sm6.forAllD] at hK
    have hc : (Arithmetic.IhCases.c r.ω r.γ : Arithmetic.IhCases T.ι T.V).SrLam T.k := ((sm6.atomIff _ _).1 hK.1).1
    have hS : (Arithmetic.IhCases.t r.z r.T r.θ : Arithmetic.IhCases T.ι T.V).SrLam T.k := by
      have h1 := hrule.1
      unfold Arithmetic.SmRules.S at h1
      exact (sm6.atomIff _ _).1 h1
    simp only [Arithmetic.IhCases.SrLam] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBd := hrule.2.2 f hf
    have ht : (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k :=
      (E.AtomRulesTh.ruleUnfold T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic.IhCases.SrLam] at ht
    have hN : 0 < s.N := s.valPos7
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLog18
      linarith [hS.2.1, ht.2.2]
    refine ⟨hOverBd.1, mul_nonneg hOverBd.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hOverBd.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine encodeBoundForAllData _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M55057 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA.StrongSwap
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)
section Cone
variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 由多项式不等式推出距离非正。 -/
theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h ((APF.RMA.box (c • z) (V))) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h ((APF.RMA.box (c • z) (V)))
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h ((APF.RMA.box (c • z) (V))) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) (V)))]
/-- 改写后证明距离恒等式。 -/
theorem distEqMul_6 {z V : X} {κ : ℝ}
    (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf
/-- 改写后证明距离的上界。 -/
theorem distBound_163 (z V : X) (c : ℝ≥0) :
    dist ((APF.RMA.box (c • z) (V))) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)
/-- 逐步推得距离的上界。 -/
theorem distLeMul_47 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h ((APF.RMA.box (c • z) (V))) + dist ((APF.RMA.box (c • z) (V))) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        (add_le_add) (distNonpos_2 botAux_2 hDistLeMul hzV) (distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, distEqMul_6 hVV]
omit [CAT0 X] in
/-- 整理多项式得距离恒等式。 -/
theorem distEqMul_4 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring
end Cone
section Strong
variable {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p)
/-- 改写后证明和式恒等式。 -/
theorem consAux_34 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box (a) (b)) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvAux
    rcases hvAux with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hvAux hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl
/-- 改写后证明距离的上界。 -/
theorem distBound_164 {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]
/-- 逐步推得距离的上界。 -/
theorem distLeSucc (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : WittField p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) ((APF.RMA.box (u 0) (u 1))) ≤
      ∑ v : Fin k, radius (u v.succ.succ) := by
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := consAux_34 W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) ((APF.RMA.box (u 0) (u 1)))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]
end Strong
section TruncCarrier
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]
/-- 改写后证明matrixAux_31恒等式。 -/
theorem topEq_36 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    matrixAux_31 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [matrixAux_31]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp
/-- 化简后证明matrixAux_31恒等式。 -/
theorem topEq_33 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : matrixAux_31 top bot c w α l = w α l := by
  simp [matrixAux_31, h]
omit [CommRing R] [Fintype B] [DecidableEq σ] in
/-- 分情形证明两项恒等式。 -/
theorem fEqG_17 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hotherCore : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hotherCore α h h'
omit [Fintype B] [DecidableEq σ] in
/-- 逐点定义extendBot。 -/
def extendBot (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1
omit [Fintype B] [DecidableEq σ] in
/-- 由hb.extend_apply推出extendBot恒等式。 -/
theorem extendBotEqD {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    extendBot bot d (bot β) = d :=
  hb.extend_apply _ _ β
omit [Fintype B] [DecidableEq σ] in
/-- 由extend_apply'推出extendBot为一。 -/
theorem extendBotEqOne {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    extendBot bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e
/-- 逐点定义botTop。 -/
def botTop (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  matrixAux_31 bot top (fun _ => 1) (submEqCard (extendBot bot (y - x)) (matrixAux_31 top bot (fun _ => x) w))
/-- 改写后证明botTop恒等式。 -/
theorem botTopEq {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : botTop top bot x y w α l = w α l := by
  rw [botTop, topEq_33 _ _ _ h', submEqCard, extendBotEqOne _ h',
    one_mul, topEq_33 _ _ _ h]
variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disjointSpan : ∀ β β', top β ≠ bot β')
include ht disjointSpan
/-- 改写后证明botTop恒等式。 -/
theorem botTopEqTop (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [botTop, topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm), submEqCard,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), one_mul, topEq_36 ht]
include hb in
/-- 整理多项式得botTop恒等式。 -/
theorem botTopEqTop_2 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [botTop, topEq_36 hb, submEqCard, submEqCard, extendBotEqD hb,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), topEq_36 ht,
    topEq_33 _ _ _ (fun β' => disjointSpan β' β)]
  ring
end TruncCarrier
section Swap
variable {σ B : Type} {top bot : B → σ}
/-- 由Function.extend构造extendTop。 -/
def extendTop (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)
/-- 由ht.extend_apply推出extendTop恒等式。 -/
theorem extendTopEqBot (ht : Function.Injective top) (β : B) :
    extendTop top bot (top β) = bot β :=
  ht.extend_apply _ _ β
/-- 改写后证明extendTop恒等式。 -/
theorem extendTopEqTop (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (β : B) : extendTop top bot (bot β) = top β := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjointSpan β' β e, hb.extend_apply]
/-- 改写后证明extendTop恒等式。 -/
theorem extendTopEq {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    extendTop top bot α = α := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]
/-- 分情形证明Function.Involutive。 -/
theorem involutiveExtendTop (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjointSpan : ∀ β β', top β ≠ bot β') : Function.Involutive (extendTop top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [extendTopEqBot ht, extendTopEqTop hb disjointSpan]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [extendTopEqTop hb disjointSpan, extendTopEqBot ht]
  simp only [not_exists] at h h'
  rw [extendTopEq h h', extendTopEq h h']
/-- 逐点验证botTop恒等式。 -/
theorem botTopEq_2 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    botTop top bot x y w ∘ extendTop top bot = botTop top bot y x w := by
  refine fEqG_17 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, extendTopEqBot ht, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEqTop hb disjointSpan, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEq h h', botTopEq _ _ _ h h']
end Swap
section Frames
variable {A : SmMask} {𝒜 σ : Type} (P : A.prodMes)
/-- 逐点验证MatrixCond_2。 -/
theorem isUnitCoeff_2 {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submEqCard u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := ResGeo.PFC P.1))
  unfold MatrixCond_2 OrthonormalCond at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [submEqCard, WittVector.mul_coeff_zero, Units.smul_def]
/-- 分情形证明IsUnit。 -/
theorem isUnitExtendBot {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.psIdl}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (extendBot bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [extendBotEqD hb]
  · rw [extendBotEqOne _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one
/-- 分情形证明matrixAux_83恒等式。 -/
theorem matrixEq_499 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.psIdl) (Q c : A.psIdl)
    (t : WittField P.1) (h : P.2 Q * t = P.2 c) :
    matrixAux_83 top bot t (Matrix.of fun α l => P.2 (submEqCard (extendBot bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (submEqCard (extendBot bot Q) (matrixAux_31 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixAux_83, matrixAux_31, submEqCard, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]
variable {n : ℕ} (S : SubRead A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 化简后证明S.mvPEqEval恒等式。 -/
theorem contUnitEq {P : A.prodMes} (hP : P ∈ S.W) {E : FilterPrimesPrimes A n P 𝒜}
    (valE2 : LocU fun ω α => E α ω) {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.mvPEqEval (submEqCard u w) a P E = S.mvPEqEval w a P E := by
  have e := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) valE2
    hw hu
  simp only [SubRead.mvPEqEval, submEqCard, map_mul]
  exact e
end Frames
/-- 改写后证明IsUnit。 -/
theorem isUnitAux_20 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittField p) - (b : WittField p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) =
      algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA.StrongSwap
end
end

/- P.M20667 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA StrongSwap
section Pair
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.prodMes} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.psIdl} {E : FilterPrimesPrimes A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由β'推出Function.Injective。 -/
private theorem InjectiveElimCond.injectiveTop_2 (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由β'推出Function.Injective。 -/
private theorem InjectiveElimCond.injectiveBot (ackGt_2 : InjectiveElimCond top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (ackGt_2.1 (a₁ := .inr β) (a₂ := .inr β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由Sum.inl_ne_inr推出top不等。 -/
private theorem InjectiveElimCond.topNeBot (ackGt_2 : InjectiveElimCond top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') e)
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由injectiveTop_2推出Function.Involutive。 -/
private theorem InjectiveElimCond.involutiveExtendTop_2 (ackGt_2 : InjectiveElimCond top bot o) :
    Function.Involutive (extendTop top bot) :=
  involutiveExtendTop ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot
omit [DecidableEq σ] in
/-- 分情形证明和式恒等式。 -/
private theorem minEqSum_2 (ackGt_2 : InjectiveElimCond top bot o) :
    ∑ α, min (o α) (o (extendTop top bot α)) + univFilter_9 top o = ∑ α, o α := by
  classical
  have ht := ackGt_2.injectiveTop_2
  have key : ∀ α, min (o α) (o (extendTop top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [extendTopEqBot ht, ackGt_2.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [extendTopEqTop ackGt_2.injectiveBot ackGt_2.topNeBot, ackGt_2.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [ackGt_2.topNeBot β' β])]
      omega
    simp only [not_exists] at h h'
    rw [extendTopEq h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = univFilter_9 top o := by
    rw [Finset.sum_comm, univFilter_9, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α
omit [Fintype σ] [DecidableEq σ] [Fintype B] in
/-- 由整数约束推出subMemL的上界。 -/
private theorem subMembershipBound_9 (ackGt_2 : InjectiveElimCond top bot o)
    (hlev : ∀ α l, subMemL (fun j : Fin n => cardIffValuationEq o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    subMemL (fun j : Fin n => cardIffValuationEq o (bot β, j)) l ≤
      subMemL (fun j : Fin n => cardIffValuationEq o (top β, j)) l := by
  rw [hlev, hlev, ackGt_2.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
/-- 化简后证明和式恒等式。 -/
private theorem addEq_547 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    sections S f (fun q => g q + h q) = sections S f g + sections S f h := by
  simp only [sections, mul_add, Finset.sum_add_distrib]
/-- 化简后证明和式恒等式。 -/
private theorem addEq_589 (S : SubRead A n) (f g h : σ × Fin n → ℝ) :
    sections S (fun q => f q + g q) h = sections S f h + sections S g h := by
  simp only [sections, add_mul, Finset.sum_add_distrib]
omit [Fintype B] in
/-- 改写后证明sections恒等式。 -/
private theorem powEq_398 (order : RankInjOnCond) (S : SubRead A n) (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq o q : ℝ)) (fun q => (cardIffValuationEq o q : ℝ)) = valLtOne S (cardIffValuationEq o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp
/-- 整理多项式得sections恒等式。 -/
private theorem extendTopEqTop_2 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq o q : ℝ)) (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ)) =
      valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ extendTop top bot) (fun α => ho _), (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply]
  ring
/-- 整理多项式得sections恒等式。 -/
private theorem extendTopEqTop_3 (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ)) (fun q => (cardIffValuationEq o q : ℝ)) =
      valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring
omit [Fintype B] in
/-- 改写后证明sections恒等式。 -/
private theorem extendTopEqPow (order : RankInjOnCond) (S : SubRead A n) (ackGt_2 : InjectiveElimCond top bot o)
    (ho : ∀ α, o α ≤ n) :
    sections S (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ))
      (fun q => (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ)) = valLtOne S (cardIffValuationEq o) 0 ^ 2 := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 (o ∘ extendTop top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (ackGt_2.involutiveExtendTop_2.toPerm _) o
variable (point : TypCond_2) (order : RankInjOnCond) (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω)
  (ackGt_2 : InjectiveElimCond top bot o) (ho : ∀ α, o α ≤ n)
omit [Fintype σ] in
include point hP valE2 ackGt_2 in
/-- 由ofFinite推出MatrixCond_2。 -/
private theorem topBot_4 [Finite σ] (frame : MatrixCond_2 P w) (t : A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame valE2).mvPDvdEval top bot (fun _ => t)
    ⟨ackGt_2.injectiveTop_2, ackGt_2.topNeBot⟩).1
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明MatrixCond_2等条件同时成立。 -/
private theorem botTopEq_5 (frame : MatrixCond_2 P w) (x y : A.psIdl)
    (hd : IsUnit (P.2 (y - x))) :
    MatrixCond_2 P (botTop top bot x y w) ∧ S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValuationEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValuationEq o) P E := by
  have f1 := topBot_4 point hP valE2 ackGt_2 frame x
  have hu := isUnitExtendBot P ackGt_2.injectiveBot hd
  have f2 := isUnitCoeff_2 P f1 hu
  obtain ⟨f3A, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => 1)
    ⟨ackGt_2.injectiveBot, fun β β' e => ackGt_2.topNeBot β' β e.symm⟩
  refine ⟨f3A, ?_⟩
  rw [botTop, e3A _ fun β => .inr (subMembershipBound_9 ackGt_2 (order S o ho).2.2.1 β),
    contUnitEq S hP valE2 f1 hu]
include point hP valE2 ackGt_2 in
/-- 改写后证明S.mvPEqEval恒等式。 -/
private theorem botTopEq_4 (x y : A.psIdl) (f : MatrixCond_2 P (botTop top bot x y w)) :
    S.mvPEqEval (botTop top bot y x w) (cardIffValuationEq o) P E =
      S.mvPEqEval (botTop top bot x y w) (cardIffValuationEq (o ∘ extendTop top bot)) P E := by
  have inv := ackGt_2.involutiveExtendTop_2
  obtain ⟨-, e⟩ := (point S P _ E hP f valE2).sub (extendTop top bot)
    (cardIffValuationEq (o ∘ extendTop top bot))
    (cardIffValuationEq o) inv.injective (fun β j => by simp [cardIffValuationEq, inv β])
    (fun q hq => absurd ⟨extendTop top bot q.1, inv q.1⟩ hq)
  rw [e, botTopEq_2 ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot]
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明cPair恒等式。 -/
private theorem matrixEqTop_5 (frame : MatrixCond_2 P w) (x y : A.psIdl) (hd : IsUnit (P.2 (y - x))) :
    cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValuationEq o) P E)
      (S.mvPEqEval (matrixAux_31 top bot (fun _ => y) w) (cardIffValuationEq o) P E) =
      valLtOne S (cardIffValuationEq o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  obtain ⟨f, ex⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame x y hd
  obtain ⟨-, eyA⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eyA, botTopEq_4 point hP valE2 ackGt_2 x y f,
    ((point S P _ E hP f valE2).metric _ _).2.2.2, extendTopEqTop_2 order S ackGt_2 ho]
include point hP valE2 ackGt_2 in
/-- 逐点验证和式恒等式。 -/
private theorem botTopEq_3 (x y s : A.psIdl) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : MatrixCond_2 P (botTop top bot x y w)) (f' : MatrixCond_2 P (botTop top bot x s w)) :
    S.mvPEqEval (botTop top bot x y w) (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot)) P E =
      S.mvPEqEval (botTop top bot x s w) (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot)) P E := by
  have ht := ackGt_2.injectiveTop_2
  have hb := ackGt_2.injectiveBot
  have disjointSpan := ackGt_2.topNeBot
  have hu := isUnitExtendBot P hb he
  have f2 := isUnitCoeff_2 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, cardIffValuationEq, Function.comp_apply, extendTopEqBot ht, extendTopEqTop hb disjointSpan]
    exact add_comm _ _
  obtain ⟨-, e3A⟩ := (point S P _ E hP f2 valE2).mvPDvdEval bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjointSpan β' β e.symm⟩
  have key : matrixAux_31 bot top (fun _ => (y - x) - (s - x))
      (submEqCard (extendBot bot (s - x)) (botTop top bot x y w)) =
      submEqCard (extendBot bot (y - x)) (botTop top bot x s w) := by
    refine fEqG_17 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm)]
      simp only [submEqCard, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan]
    · rw [topEq_36 hb]
      simp only [submEqCard, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan, botTopEqTop_2 ht hb disjointSpan]
      ring
    · rw [topEq_33 _ _ _ h']
      simp only [submEqCard, extendBotEqOne _ h', botTopEq _ _ _ h h']
  rw [← contUnitEq S hP valE2 f hu, ← e3A _ fun β => .inr fun l => (congrArg (subMemL · l) (sym β)).le,
    key, contUnitEq S hP valE2 f' (isUnitExtendBot P hb hd)]
include point order hP valE2 ackGt_2 ho in
/-- 改写后证明和式的上界。 -/
private theorem distLeMatrix_13 (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittField P.1) (hQ : IsUnit (Q : WittField P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittField P.1))) :
    ∑ v, valLtOne S (cardIffValuationEq o) 0 * (valLtOne S (cardIffValuationEq o) 0 -
        dist (u v) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)) -
      univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t))
        (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.psIdl)) := by rwa [map_natCast]
  have hq := isUnitExtendBot P ackGt_2.injectiveBot hQ'
  have ptsImage := isUnitCoeff_2 P frame hq
  have node : ∀ (c : A.psIdl) (t' : WittField P.1), P.2 (Q : A.psIdl) * t' = P.2 c →
      S.ξ P.1 E (matrixAux_83 top bot t'
        (Matrix.of fun α l => P.2 (submEqCard (extendBot bot (Q : A.psIdl)) w α l)))
        (cardIffValuationEq o) = S.mvPEqEval (matrixAux_31 top bot (fun _ => c) w) (cardIffValuationEq o) P E := fun c t' h => by
    rw [matrixEq_499 P ackGt_2.injectiveBot ackGt_2.topNeBot w _ c t' h]
    exact contUnitEq S hP valE2 (topBot_4 point hP valE2 ackGt_2 frame c) hq _
  have elimNode : ∀ v, S.ξ P.1 E (matrixAux_83 top bot (N v : WittField P.1)
      (Matrix.of fun α l => P.2 (submEqCard (extendBot bot (Q : A.psIdl)) w α l))) (cardIffValuationEq o) =
      S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact htsAux)
  have h0 : RMA.radius
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (submEqCard (extendBot bot (Q : A.psIdl)) w α l))
      (cardIffValuationEq o)) = valLtOne S (cardIffValuationEq o) 0 := by
    rw [← ((point S P w E hP frame valE2).metric (cardIffValuationEq o) (cardIffValuationEq o)).2.1]
    exact congrArg RMA.radius (contUnitEq S hP valE2 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot ackGt_2
  have law := (S.cont P hP).evalEqMap E _ (cardIffValuationEq o) top bot k N u t valE2 ptsImage ackGt_2.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [elimNode, h0] using law
include point order hP valE2 ackGt_2 ho in
/-- 逐点验证和式的上界。 -/
private theorem distLeTop (frame : MatrixCond_2 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittField P.1) (hQ : IsUnit (Q : WittField P.1))
    (htsAux : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittField P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (cardLeM : ∀ v, c v ≤ 1) :
    dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)
        (onePointSubfield_2 t))
      ((∑ v, c v) • S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ≤
      √(2 * (univFilter_9 top o * S.κ)) := by
  have hr : ∀ x : A.psIdl, RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => x) w) (cardIffValuationEq o) P E) =
      valLtOne S (cardIffValuationEq o) 0 := fun x =>
    ((point S P _ E hP (topBot_4 point hP valE2 ackGt_2 frame x) valE2).metric (cardIffValuationEq o)
      (cardIffValuationEq o)).2.1
  have hc := distLeMatrix_13 point order hP valE2 ackGt_2 ho frame (k + 2) Q N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E) s t hQ htsAux
    hN hu
  simp only [distEqMul_4 (cardLeM _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hPolyMembership : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ^ 2 -
      univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)
        (onePointSubfield_2 t)) (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := by
    have e : ∑ v, valLtOne S (cardIffValuationEq o) 0 * (valLtOne S (cardIffValuationEq o) 0 - (1 - (c v : ℝ)) * valLtOne S (cardIffValuationEq o) 0) =
        (∑ v, (c v : ℝ)) * valLtOne S (cardIffValuationEq o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hMinEqCard] at hc
    rw [hr]
    exact hc
  have hNeA : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hmapAux : ∀ v, P.2 ((N v : A.psIdl) * Q) = (Q : WittField P.1) * (N v : WittField P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.psIdl) * Q - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, hmapAux, ← mul_sub]
    exact hQ.mul (isUnitAux_20 hNeA)
  have hyx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - (N 1 : A.psIdl) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.psIdl) * Q)) := by
    rw [map_sub, hmapAux, ← htsAux, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.psIdl) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hspecHineq := distLeSucc (A.rkBd P) k N
    (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E) t hN
  simp only [c0, c1, one_smul, val3, hr] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  obtain ⟨fxy, hSubNeSubNeZero_7⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxy
  obtain ⟨-, hSubNeSubNeZero_8⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hyx
  obtain ⟨lieSubalgebra, -⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hxs
  obtain ⟨-, hPointOrder⟩ := botTopEq_5 point order hP valE2 ackGt_2 ho frame _ _ hsx
  have hV : (APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E)) =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w)
        (cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot)) P E := by
    rw [← botTopEq_3 point hP valE2 ackGt_2 _ _ s hxy hxs fxy lieSubalgebra, hSubNeSubNeZero_7, hSubNeSubNeZero_8,
      botTopEq_4 point hP valE2 ackGt_2 _ _ fxy]
    exact ((S.cont P hP).matNeZero.add E _ _ _ valE2 fxy).symm
  have hzs : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E =
      S.mvPEqEval (botTop top bot ((N 0 : A.psIdl) * Q) s w) (cardIffValuationEq (o ∘ extendTop top bot)) P E := by
    rw [hPointOrder, botTopEq_4 point hP valE2 ackGt_2 _ _ lieSubalgebra]
  have chartAtEq := (point S P _ E hP lieSubalgebra valE2).metric
  have coe : (fun q => ((cardIffValuationEq o + cardIffValuationEq (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (cardIffValuationEq o q : ℝ) + (cardIffValuationEq (o ∘ extendTop top bot) q : ℝ) := by
    funext q
    simp
  have hzV : cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E)
      ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) =
      2 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ^ 2 -
        univFilter_9 top o * S.κ := by
    rw [hr, hV, hzs, (chartAtEq _ _).2.2.2, coe, addEq_547, extendTopEqTop_3 order S ackGt_2 ho,
      extendTopEqPow order S ackGt_2 ho]
    ring
  have hVV : cPair ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E)))
      ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) +
      4 * RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) ^ 2 -
      4 * cPair (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E)
        ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) =
      2 * (univFilter_9 top o * S.κ) := by
    rw [hzV, hr, hV, (chartAtEq _ _).2.2.2, coe, addEq_547, addEq_589, addEq_589,
      extendTopEqTop_3 order S ackGt_2 ho, extendTopEqPow order S ackGt_2 ho, extendTopEqTop_2 order S ackGt_2 ho,
      powEq_398 order S ho]
    ring
  have hdist : dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl) * Q) w) (cardIffValuationEq o) P E)
        (onePointSubfield_2 t))
      ((APF.RMA.box (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 0 : A.psIdl) * Q) w) (cardIffValuationEq o) P E) (S.mvPEqEval (matrixAux_31 top bot (fun _ => (N 1 : A.psIdl) * Q) w) (cardIffValuationEq o) P E))) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        RMA.radius (S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) (cardIffValuationEq o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hspecHineq
  rw [hsum]
  exact distLeMul_47 hPolyMembership hdist hzV hVV
end Pair
/-- 改写后证明TypCondCond_8。 -/
theorem pointOrder : TypCondCond_8 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame valE2 ackGt_2 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ htsAux hN hu => ?_,
    fun k Q N c s t hQ htsAux hN hu c0 c1 cardLeM => ?_⟩
  · exact matrixEqTop_5 point order hP valE2 ackGt_2 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact distLeMatrix_13 point order hP valE2 ackGt_2 ho frame k Q N u s t hQ htsAux hN hu
  · exact distLeTop point order hP valE2 ackGt_2 ho frame k Q N c s t hQ htsAux hN hu c0 c1 cardLeM
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M17792 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
/-- 要求E'等条件同时成立。 -/
def DataResCond_3 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (π : A.prodMes),
    2 * H < (π.1 : ℕ) → (∃ E' : BinFm.Data (A.A₀.res π.1).M k, C.E.ResH π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))
/-- 要求FMS.rank等条件同时成立。 -/
def PrimesDataCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittField P))
    (E' : (A.psIdl →+* WittField P) → BinFm.Data (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ResH ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FMS.rank (E.sections e) ≤ FMS.rank ((E' τ).sections e)) ∧
    ∑ τ ∈ s, (FMS.rank ((E' τ).sections e) - FMS.rank (E.sections e)) ≤
      A.dim * (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
        ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal
/-- 要求距离的上界。 -/
def DataResCond : Prop :=
  ∀ (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k) (π : A.prodMes) (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), E.ResH π E' →
    E'.saMvP (Pair.rkBd π s, 1) →
    dist (A.reduceFil π (E.rHBd ((s : A.F), 1))) (E'.rHBd (Pair.rkBd π s, 1)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E'.sections (j + 1))) - FMS.rank (E.sections (j + 1)))
/-- 要求evalE7恒等式。 -/
def DataResCond_2 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (π : A.prodMes)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (s : A.psIdl), C.E.ResH π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.saMvP (Pair.rkBd π s, 1) →
    evalE7 π.1 (fun v => oneCl (N v : ZMod π.1)) (fun v => A.reduceFil π (z v)) (onePointSubfield_2 (π.2 s)) =
      E'.rHBd (Pair.rkBd π s, 1)
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M05300 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm SMS.Sub
namespace DegLamCond
variable (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ]
/-- 改写后证明A.dg.deg恒等式。 -/
theorem deg8 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toGsGeo.StepGen S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aEqB fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy
/-- 由线性关系推出A.dg.deg为零。 -/
theorem degEqZero3 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toGsGeo.StepGen S := eq S ▸ SMS.GeneratedBy.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (SMS.GeneratedBy.dirSubmodules hS hS)
  rw [eq (SMS.Sub.map _ _), ← eq S, A.dg.directSum S S hS hS] at h
  linarith
/-- 改写后证明A.dg.deg恒等式。 -/
theorem subEqDeg (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toGsGeo.StepGen (S j)) →
    A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toGsGeo.StepGen (S j)) → A.dg.deg (SMS.Sub.pi S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg8 A ((Equiv.refl ι).prodCongr e) (SMS.GeneratedBy.prodSubms fun j => hS (e j)) fun x => ?_
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (degEqZero3 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toGsGeo.StepGen (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.directSum _ _ (hS none) (SMS.GeneratedBy.prodSubms hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg8 A e (SMS.GeneratedBy.dirSubmodules (hS none) (SMS.GeneratedBy.prodSubms hS')) fun x => ?_
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl
/-- 改写后证明A.dg.deg恒等式。 -/
theorem deg3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toGsGeo.StepGen (U j)) :
    A.dg.deg (BinFm.piSp U) = ∑ j, A.dg.deg (U j) := by
  rw [← subEqDeg A ι U h]
  refine deg8 A (Equiv.uniqueProd ι Unit) (SMS.GeneratedBy.prodSubms h) fun x => ?_
  rw [smsIff, BinFm.iffEquiv]
  rfl
/-- 改写后证明A.D恒等式。 -/
theorem iocEq_5 (y : A.M.F) {R : ℕ} (hy : IntStep y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.idlEqP (y.step ((R : ℝ) - j)) := by
  rw [SmMask.D, hy.stepEqIoc A.idlEqP A.degEqZero A.degEqZero2,
    RedEmptyLeft.iocEqRange R fun a => A.idlEqP (y.step a)]
end DegLamCond
open DegLamCond in
/-- 改写后证明DegLamCond。 -/
theorem lamDegEq : DegLamCond := by
  intro A k E
  rw [RedEmptyLeft.lam, deg3 A (U :=
      fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [iocEq_5 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace LogFinrankLogCond
/-- 用反证法证明maxAbs至少为一。 -/
theorem oneBound_219 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ maxAbs t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold maxAbs at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h
/-- 改写后证明C.E.saMvP。 -/
theorem exMvPEval {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z)
    {s : A.psIdl}
    (hs : ∀ v, s ≠ N v) : C.E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.degNeEval v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))
/-- 用归纳法证明属于Finset.range。 -/
theorem rangeLeDeg_2 (step : SubBigOperators.DegLogCond) (zero : SubBigOperators.SubDegCond_2) {A : SmMask} {k : ℕ}
    (E : A.B.SuppDeg k)
    (s : A.psIdl) (hp : E.saMvP ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.idlEqP ((E.sections (j + 1)).map (monomialRow ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (SubBigOperators.subAux_80 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith
/-- 由线性关系推出对数的上界。 -/
theorem logBd31 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith
end LogFinrankLogCond
open LogFinrankLogCond in
/-- 用反证法证明LogFinrankLogCond。 -/
theorem fiberSumMap : SubBigOperators.SupportMonomialCond_3 → SubBigOperators.RangeMatrixCond → SubBigOperators.SubDegCond_2 →
    SubBigOperators.DegLogCond →
    SubBigOperators.SubDegCond_3 → SubBigOperators.PrimesLogCond_2 → LogFinrankLogCond := by
  intro fiber sum zero step taylor gam A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := exMvPEval C hs
  have hR : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]
  have hx : (C.E.sumR : ℝ) = k * R := by exact_mod_cast hR
  rw [SmMask.SaturatedFil.fiber, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.valNonneg4 (C.lab v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.sumR with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, logAux_6, hk]
    simpa using hD
  · have rangeEqSub := rangeLeDeg_2 step zero C.E s hp (2 * C.E.sumR)
    have hw : A.B.toGsGeo.StepGen (C.E.sections (2 * C.E.sumR)) :=
      (C.E.submSys2 (fun v => (C.E.fin v).2) (2 * C.E.sumR) (2 * C.E.sumR)).2
    have aevalId6L := taylor A s (2 * C.E.sumR) (C.E.sections (2 * C.E.sumR)) hw
    have idealIdentity := gam A C.E (2 * C.E.sumR) ∅ h1 (by omega)
    simp only [C.lab, C.diteEqLeftConstEq, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at idealIdentity
    unfold SubBigOperators.subAux_80 at rangeEqSub
    push_cast at rangeEqSub aevalId6L idealIdentity
    rw [hx] at rangeEqSub aevalId6L idealIdentity
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra hNeA
      rw [not_nonempty_iff] at hNeA
      simp [BinFm.Data.sumR] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (oneBound_219 (C.E.one v)).trans (C.diteEqLeftConstEq ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have hl2Aux := Real.log_two_gt_d9
    have diffExp := logBd31 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold logAux_6
    nlinarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace DataResCond_3
/-- 由线性关系推出该结论。 -/
theorem subDivisibility_11 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]
/-- 用反证法证明Function.Injective。 -/
theorem injectiveGtZMod_9 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine subDivisibility_11 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h
end DataResCond_3
open DataResCond_3 in
/-- 改写后证明DataResCond_3。 -/
theorem pairwiseSubDivisibility : DataResCond_3 := by
  intro A k R H N z C π hP
  have hNeA : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    subDivisibility_11 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => matZ _ (C.E.exIsFac v), fun v => ?_, fun v w hvw e => hNeA hvw ?_,
    fun v => A.reduceFil π (C.E.z v), C.E.R, fun v => A.suppRes π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    injectiveGtZMod_9 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgClosZMod π.1) (π.1 : ℕ)]
    simp only [matZ, Matrix.map_apply, C.exIsFac, PrimesMass.exMvIdeal] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace DataResCond
variable {A : SmMask}
/-- 改写后证明A.B.red的上界。 -/
theorem redBd (π : A.prodMes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.psIdl)
    (S : A.M.Sub κ) :
    A.B.red π (S.comap (mvPolyFractionRing t)) ≤ (A.B.red π S).comap (t.map π.rkBd) := by
  rw [← SMS.Sub.comapSmIff3]
  exact (A.B.pairMatrix π t _).trans ((A.B.red π).monotone (SMS.Sub.comapLeB _ _))
/-- 分情形证明A.B.red的上界。 -/
theorem redLeLam (π : A.prodMes) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (RedEmptyLeft.lam z R) ≤ RedEmptyLeft.lam (fun v => A.reduceFil π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := redBd π (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : mvPolyFractionRing (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [mvPolyFractionRing, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.psIdl) else 0) π.rkBd =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr
/-- 逐点验证A.B.red的上界。 -/
theorem resBd {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E') (e : ℕ) :
    A.B.red π (E.sections e) ≤ E'.sections e := by
  rw [RedEmptyLeft.lam7 E.toData E.cast E.one, RedEmptyLeft.lam7 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := redBd π (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have e₁ : mvPolyFractionRing (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)) =
      matZ A.F (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [mvPolyFractionRing, matZ]
  have e₂ : (matZ A.psIdl (RedEmptyLeft.co E.exIsFac E.R e)).map π.rkBd =
      matZ _ (RedEmptyLeft.co E.exIsFac E.R e) := by
    ext i j
    simp [matZ]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SMS.Sub.monotoneSetoid _ (redLeLam π E.z E.R))
/-- 改写后证明RLat.rel的上界。 -/
theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E') (s : A.psIdl)
    (e : ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, 1) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), 1) e))) ≤
          FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, 1) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69, map_one, map_one] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.rank_red π (E.sections e), ← FMS.relEqSub (resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)
/-- 化简后证明E.saMvP。 -/
theorem exMvPEval {k : ℕ} (E : A.B.SuppDeg k) {π : A.prodMes} {E' : BinFm.Data (A.rkBd π).M k} (h : E.ResH π E')
    {s : A.psIdl}
    (hs : E'.saMvP (π.rkBd s, 1)) : E.saMvP ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int
end DataResCond
open DataResCond in
/-- 由多项式不等式推出DataResCond。 -/
theorem distLeRange : DataResCond := by
  intro A k E π E' s h hs'
  have hp := exMvPEval E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, 1)) 1 E.sumR :=
    suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), 1))) 1 E.sumR :=
    suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, 1)).mom1 = (A.reduceFil π (E.rHBd ((s : A.F), 1))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _
      fun a => RLat.rel ((E'.rHBd (π.rkBd s, 1)).step a) ((A.reduceFil π (E.rHBd ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR,
        RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace DataResCond_2
/-- 化简后证明homCoords恒等式。 -/
theorem pairEq_8 {A : SmMask} (π : A.prodMes) (s : A.psIdl) : homCoords (onePointSubfield_2 (π.2 s)) =
    (Pair.rkBd π s, 1) := by
  simp [onePointSubfield_2, homCoords, Pair.rkBd, WittVector.constantCoeff_apply]
end DataResCond_2
open DataResCond_2 in
/-- 改写后证明DataResCond_2。 -/
theorem injInjective_2 : DataResCond_2 := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => oneCl (N v : ZMod π.1)) :=
    Ultralimits.PrimesMass.injGtMod.comp hinj
  unfold evalE7
  rw [ResGeo.singleLeZeroLeEq π.1 _ _ _ E' (fun v => oneCl (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), pairEq_8, E'.stepVarEq hoff]
  · simp [BinFm.Data.degNeEval, hred.1 v, C.exIsFac v, matZ, oneCl, homCoords]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end
end

/- P.M53998 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesBelowCond
variable {A : SmMask} {k : ℕ}
open Classical in
/-- 按条件分段定义intCoeff。 -/
def intCoeff (E : A.B.SuppDeg k) (π : A.prodMes) : ℝ :=
  if h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E' then
    ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1)))
  else 0
/-- 由A.B.localReal构造nNeValuation。 -/
def nNeValuation (E : A.B.SuppDeg k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).directSum (RedEmptyLeft.lam E.z E.R))).toReal
/-- 以求和定义imageSubsetLhs。 -/
def imageSubsetLhs (E : A.B.SuppDeg k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.sumR), nNeValuation E P j
/-- 由E.submSys2推出A.B.toGsGeo.StepGen。 -/
theorem finAux_5 (E : A.B.SuppDeg k) (e : ℕ) : A.B.toGsGeo.StepGen (E.sections e) :=
  (E.submSys2 (fun v => (E.fin v).2) e e).2
/-- 改写后证明intCoeff恒等式。 -/
theorem rangeEq_46 (E : A.B.SuppDeg k) {π : A.prodMes} (h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E') :
    intCoeff E π = ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (h.choose.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  rw [intCoeff, dif_pos h]
/-- 分情形证明intCoeff非负。 -/
theorem valNonneg65 (length : SubBigOperators.PrimesDataCond) (E : A.B.SuppDeg k) (π : A.prodMes) : 0 ≤ intCoeff E π := by
  by_cases h : ∃ E' : BinFm.Data (A.A₀.res π.1).M k, E.ResH π E'
  · rw [rangeEq_46 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [intCoeff, dif_neg h]
/-- 由sum_nonneg推出imageSubsetLhs非负。 -/
theorem valueNonneg_130 (E : A.B.SuppDeg k) (P : Nat.Primes) : 0 ≤ imageSubsetLhs E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
/-- 用反证法证明属于intCoeff。 -/
theorem sumLeDim (length : SubBigOperators.PrimesDataCond) (E : A.B.SuppDeg k) (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittField P)) : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ ≤ A.dim * imageSubsetLhs E P := by
  classical
  set t := s.filter fun τ => ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, intCoeff E ⟨P, τ⟩ = ∑ τ ∈ t, intCoeff E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hNeA => ?_).symm
    by_contra h
    exact hNeA (by rw [intCoeff, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, isSymmAux_32⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (valueNonneg_130 E P)
  have h₀ := (Finset.mem_filter.1 isSymmAux_32).2
  let E' : (A.psIdl →+* WittField P) → BinFm.Data (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : BinFm.Data (A.A₀.res P).M k, E.ResH ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.ResH ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have powNeZero : ∀ τ ∈ t, intCoeff E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank ((E' τ).sections (j + 1)) - FMS.rank (E.sections (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [rangeEq_46 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl powNeZero, Finset.sum_comm, imageSubsetLhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2
/-- 由线性关系推出属于imageSubsetLhs。 -/
theorem logBound_128 (gam : SubBigOperators.PrimesLogCond_2) (E : A.B.SuppDeg k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ) ≤
      2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
  · simp [imageSubsetLhs, h0]
  have powNeZero : ∀ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeValuation E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.sumR + 1 := by have := Finset.mem_range.1 hj; omega
    have low := gam A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (finAux_5 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold nNeValuation
    linarith
  calc ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeValuation E P j := by
        simp only [imageSubsetLhs, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.sumR), (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) :=
        Finset.sum_le_sum powNeZero
    _ = 2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
/-- 化简后证明C.E.sumR恒等式。 -/
theorem rangeInclusionCast {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) : C.E.sumR = k * R := by
  simp [Data.sumR, C.range]
/-- 改写后证明E'.saMvP。 -/
theorem pairFinrankBound {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFil k R H N z) (π : A.prodMes)
    (E' : BinFm.Data (A.A₀.res π.1).M k) (hE : C.E.ResH π E') (s : A.psIdl)
    (unit : ∀ v, IsUnit (π.2 s - (N v : WittField π.1))) : E'.saMvP (Pair.rkBd π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, Pair.rkBd, sub_eq_add_neg] using hu
end PrimesBelowCond
open PrimesBelowCond in
/-- 由多项式不等式推出PrimesBelowCond。 -/
theorem valueNonnegUnit (data : SubBigOperators.DataResCond_3) (length : SubBigOperators.PrimesDataCond) (fiber : SubBigOperators.DataResCond)
    (powLeDist : SubBigOperators.DataResCond_2) (gam : SubBigOperators.PrimesLogCond_2) : PrimesBelowCond := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast rangeInclusionCast C
  refine ⟨intCoeff C.E, imageSubsetLhs C.E, ⟨valNonneg65 length C.E, sumLeDim length C.E⟩,
    ⟨valueNonneg_130 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (logBound_128 gam C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := pairFinrankBound C P hex.choose hex.choose_spec s unit
    rw [powLeDist A C P hex.choose s hex.choose_spec inj off, rangeEq_46 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M68176 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam APF.BinFm
namespace PrimesDataCond
section Over
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
omit [NumberField F] [Fintype ι] [Fintype κ] in
/-- 用外延性验证matZ恒等式。 -/
theorem finrankBoundEq_10 (π : Pair F) (t : Matrix κ ι ℤ) : (matZ (𝓞 F) t).map π.rkBd = matZ (AlgClosZMod π.1) t := by
  ext i j
  simp [matZ]
omit [NumberField F] [Fintype ι] [Fintype κ] in
/-- 用外延性验证mvPolyFractionRing恒等式。 -/
theorem matrixEq_108 (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext i j
  simp [matZ, mvPolyFractionRing]
/-- 化简后证明B.red的上界。 -/
theorem redBd2 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (matZ _ t) ≤ B.red π (S.map (matZ F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using B.pairMatrix π (matZ (𝓞 F) t) S
/-- 改写后证明B.red恒等式。 -/
theorem redEqTop (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FMS.aEqB4 le_top (by rw [B.rank_red, FMS.rankmass, FMS.rankmass, B.mass, (A₀.res π.1).mass])
omit [Fintype ι] [Fintype κ] in
/-- 由matE112推出matZ恒等式。 -/
private theorem castTransposeEq (R : Type) [CommRing R] (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明matZ恒等式。 -/
private theorem transpose2 (R : Type) [CommRing R] (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castTransposeEq R]
  rfl
/-- 由symm推出BinFm.piSp恒等式。 -/
private theorem equiv4 {K : Type} [Field K] {M : FMS.{0} K} (U : ι → M.Sub Unit) :
    BinFm.piSp U = Finset.univ.inf fun j => (U j).comap (mat76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm
open SMS.Sub in
/-- 改写后证明B.red恒等式。 -/
theorem redEqMonomial (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (BinFm.piSp U) = BinFm.piSp fun j => B.red π (U j) := by
  classical
  rw [equiv4, equiv4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matEqOne16 _ ι) fun j => ?_)
  · rw [← castTransposeEq]
    exact comapSmIff3.1 ((redBd2 B π (mat76 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (comapSmIff3.2 (castTransposeEq F _ ▸ Finset.inf_le hj))))
  · rw [← transpose2]
    exact (redBd2 B π (mat76 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (transpose2 F _ ▸ matLeUniv U j))
/-- 改写后证明B.red恒等式。 -/
theorem redEqLam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (RedEmptyLeft.lam z R) = RedEmptyLeft.lam (fun v => B.reduceFil π (z v)) R := by
  rw [RedEmptyLeft.lam, RedEmptyLeft.lam, redEqMonomial]
  rfl
end Over
variable (A : SmMask) {k : ℕ} (E : A.B.SuppDeg k)
/-- 改写后证明A.B.StepGen。 -/
theorem subDirectSumSubms_3 (e : ℕ) : A.B.StepGen ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) :=
  SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (by
    rw [RedEmptyLeft.lam, equiv4]
    exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _)
/-- 逐点验证秩恒等式。 -/
theorem subEqRes (π : A.prodMes) (E' : BinFm.Data (A.A₀.res π.1).M k) (h : E.ResH π E') (e : ℕ) :
    FMS.rank (E'.sections e) - FMS.rank (E.sections e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)).map
          (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).map
          (matZ _ (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))))).toReal := by
  have hΓ := RedEmptyLeft.lam7 E.toData E.cast E.one e
  have hLe_67 : E'.sections e = (A.B.red π (RedEmptyLeft.lam E.z E.R)).comap (matZ _ (RedEmptyLeft.co E.exIsFac E.R e)) := by
    rw [RedEmptyLeft.lam7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]
  have g₁ := RedEmptyLeft.selLeRfl (matZ A.F (RedEmptyLeft.co E.exIsFac E.R e)) (RedEmptyLeft.lam E.z E.R)
  have g₂ := RedEmptyLeft.selLeRfl (matZ (AlgClosZMod π.1) (RedEmptyLeft.co E.exIsFac E.R e))
    (A.B.red π (RedEmptyLeft.lam E.z E.R))
  unfold RedEmptyLeft.evalNeEqSm at g₁ g₂
  rw [← RedEmptyLeft.oneApplyEq] at g₁ g₂
  have below := FMS.rankMapKer (matZ A.F (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  have above := FMS.rankMapKer (matZ (AlgClosZMod π.1) (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).directSum (A.B.red π (RedEmptyLeft.lam E.z E.R)) := by
    rw [A.B.red_directSum, redEqTop]
  rw [FMS.relEqSub (redBd2 A.B π _ _), A.B.rank_red, hΓ, hLe_67, ← g₁, ← g₂]
  rw [A.B.rank_red] at above
  rw [sum] at above
  rw [sum]
  linarith
end PrimesDataCond
open PrimesDataCond in
/-- 改写后证明PrimesDataCond。 -/
theorem subNonnegTransGe : PrimesDataCond := by
  intro A k E P s E' e h
  have powNeZero := fun τ (hτ : τ ∈ s) => subEqRes A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((powNeZero τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.polyIdBd P s (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))
  rw [← NumberFieldPrimesPlaceDegData.localReal] at bound
  have fin : A.B.localReal P (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e)) _ (subDirectSumSubms_3 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl powNeZero, SmMask.dim]
  exact real
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators
end
end

/- P.M15526 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
namespace Arithmetic.VariantsCore.PrAxioms.MatFld
open Arithmetic.V.SubIffFam Arithmetic.One
namespace ArithVariantsCond_3
/-- 由hB推出幂的上界。 -/
theorem spanBd2 {B m n : ℕ} (hB : 1 ≤ B) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  Nat.pow_le_pow_right hB h
/-- 由hc.trans推出幂的上界。 -/
theorem xLePow_9 {B c : ℕ} (k : ℕ) (hB : 2 ≤ B) (hc : c ≤ 2 ^ k) : c ≤ B ^ k :=
  hc.trans (Nat.pow_le_pow_left hB k)
/-- 化简后证明幂的上界。 -/
theorem powBoundAux_45 {B k : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) : B ≤ B ^ k := by
  simpa using spanBd2 hB hk
/-- 由整数约束推出幂的上界。 -/
theorem cardLeAnalyticAt {a B : ℕ} (h : a + 2 ≤ B) : a ^ 3 + 12 * a + 8 ≤ B ^ 3 := by
  have h3 : (a + 2) ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have e3A : (a + 2) ^ 3 = a ^ 3 + 6 * a ^ 2 + 12 * a + 8 := by ring
  omega
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_377 {a B : ℕ} (h : a + 2 ≤ B) : 2 * a ^ 3 + 2 * a + 2 ≤ B ^ 4 := by
  have h3 := cardLeAnalyticAt h
  have e : B ^ 4 = B * B ^ 3 := by ring
  have h2 : 2 * B ^ 3 ≤ B * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega
/-- 由整数约束推出arithVariants_3的上界。 -/
theorem powBoundAux_479 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    arithVariants_3 N s' W ≤ B ^ (6 * a + 4) := by
  unfold arithVariants_3
  have hB1 : 1 ≤ B := by omega
  have hPowEqPowBound_12 : 2 * W + 1 ≤ B ^ 4 := by have := powBoundAux_377 hB; omega
  have h1 : (2 * W + 1) ^ N ≤ B ^ (4 * a) :=
    calc (2 * W + 1) ^ N ≤ (B ^ 4) ^ N := Nat.pow_le_pow_left hPowEqPowBound_12 N
      _ = B ^ (4 * N) := by rw [← pow_mul]
      _ ≤ B ^ (4 * a) := spanBd2 hB1 (by omega)
  have h2 : (N + 1) ^ (N + s' + 1) ≤ B ^ (2 * a + 1) :=
    calc (N + 1) ^ (N + s' + 1) ≤ B ^ (N + s' + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ B ^ (2 * a + 1) := spanBd2 hB1 (by omega)
  have h6Aux : 6 ≤ B ^ 3 := xLePow_9 3 (by omega) (by norm_num)
  calc 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) ≤ B ^ 3 * B ^ (4 * a) * B ^ (2 * a + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h6Aux h1) h2
    _ = B ^ (6 * a + 4) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 由整数约束推出arithVariants_5的上界。 -/
theorem powBoundAux_491 {a B N s' W : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hs : s' ≤ a)
    (hW : W ≤ a ^ 3) :
    arithVariants_5 N s' W ≤ B ^ (6 * a + 10) := by
  unfold arithVariants_5
  have hc := powBoundAux_479 hB hN hs hW
  have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : arithVariants_3 N s' W + 1 ≤ 2 * B ^ (6 * a + 4) := by
    have := Nat.one_le_pow (6 * a + 4) B (by omega)
    omega
  have exp148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 8 * (N + 1) ^ 2 * (arithVariants_3 N s' W + 1) ≤ 8 * B ^ 2 * (2 * B ^ (6 * a + 4)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
    _ = 16 * (B ^ 2 * B ^ (6 * a + 4)) := by ring
    _ ≤ B ^ 4 * (B ^ 2 * B ^ (6 * a + 4)) := Nat.mul_le_mul_right _ exp148
    _ = B ^ (6 * a + 10) := by rw [← pow_add, ← pow_add]; ring_nf
/-- 由整数约束推出l'的上界。 -/
theorem sizeLeTower_2 {a B N W D l' : ℕ} (hB : a + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3) (hD : D ≤ W)
    (hl : l' ≤ D) : arithAbelianHeights_6 N W D l' ≤ B ^ 8 := by
  unfold arithAbelianHeights_6
  have h2 : W + N + 2 ≤ B ^ 3 := by have := cardLeAnalyticAt hB; omega
  have h3 : D + l' + 2 ≤ B ^ 4 := by have := powBoundAux_377 hB; omega
  calc (N + 2) * (W + N + 2) * (D + l' + 2) ≤ B * B ^ 3 * B ^ 4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h2) h3
    _ = B ^ 8 := by ring
/-- 由整数约束推出arithVariants_2的上界。 -/
theorem powBoundAux_456 {a g B N : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) : arithVariants_2 N g ≤
    B ^ 3 := by
  unfold arithVariants_2
  calc (N + 1) * (2 * g + N + 2) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * B * B := by ring
    _ ≤ B * B * B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = B ^ 3 := by ring
/-- 由整数约束推出arithVariants的上界。 -/
theorem powBoundAux_366 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : arithVariants N g W D l' ≤ B ^ 12 := by
  unfold arithVariants
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsAux := powBoundAux_456 hB hN
  have hNN : N * N ≤ B ^ 2 := by
    calc N * N ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
      _ = B ^ 2 := by ring
  have coreCond_54 : B ^ 3 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have pointsAux_14 : B ^ 2 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have zMod_269 : 4 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have exp148 : 16 ≤ B ^ 4 := xLePow_9 4 (by omega) (by norm_num)
  calc 4 * (arithAbelianHeights_6 N W D l' + arithVariants_2 N g + N * N + 4) ≤ 16 * B ^ 8 := by omega
    _ ≤ B ^ 4 * B ^ 8 := Nat.mul_le_mul_right _ exp148
    _ = B ^ 12 := by ring
/-- 由整数约束推出arithVariants_4的上界。 -/
theorem powBoundAux_486 {a g B N W D l' : ℕ} (hB : a + g + 2 ≤ B) (hN : N ≤ a) (hW : W ≤ a ^ 3)
    (hD : D ≤ W)
    (hl : l' ≤ D) : arithVariants_4 N g W D l' ≤ B ^ 23 := by
  unfold arithVariants_4
  have hB1 : 1 ≤ B := by omega
  have hcs := sizeLeTower_2 (by omega : a + 2 ≤ B) hN hW hD hl
  have htsAux := powBoundAux_456 hB hN
  have coreCond_54 : B ^ 3 ≤ B ^ 8 := spanBd2 hB1 (by norm_num)
  have zMod_269 : 3 ≤ B ^ 8 := xLePow_9 8 (by omega) (by norm_num)
  have h1 : arithAbelianHeights_6 N W D l' + arithVariants_2 N g + 3 ≤ 3 * B ^ 8 := by omega
  have h2 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : arithVariants_2 N g + g + 2 ≤ 2 * B ^ 3 := by
    have := powBoundAux_45 hB1 (by norm_num : 1 ≤ 3)
    omega
  have hPowEqPowLePowRight_10 : 600 ≤ B ^ 10 := xLePow_9 10 (by omega) (by norm_num)
  calc 100 * (arithAbelianHeights_6 N W D l' + arithVariants_2 N g + 3) * (N + 1) ^ 2 * (arithVariants_2 N g + g + 2)
      ≤ 100 * (3 * B ^ 8) * B ^ 2 * (2 * B ^ 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 h1) h2) h3
    _ = 600 * B ^ 13 := by ring
    _ ≤ B ^ 10 * B ^ 13 := Nat.mul_le_mul_right _ hPowEqPowLePowRight_10
    _ = B ^ 23 := by ring
end ArithVariantsCond_3
open ArithVariantsCond_3 in
/-- 由多项式不等式推出ArithVariantsCond_3。 -/
theorem unfoldHBdef : ArithVariantsCond_3 := by
  intro a g N s' W D l' hN hs hW hD hl
  unfold arithVariants_6 arithAux
  obtain ⟨B, hBdefCore⟩ : ∃ B, a + g + 2 = B := ⟨_, rfl⟩
  rw [hBdefCore]
  have hB : a + g + 2 ≤ B := hBdefCore.le
  have hALeB : a + 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hB2 : 2 ≤ B := by omega
  have hvc := powBoundAux_491 hALeB hN hs hW
  have hvs := powBoundAux_486 hB hN hW hD hl
  have elimSym_2 := powBoundAux_366 hB hN hW hD hl
  have hcc := powBoundAux_479 hALeB hN hs hW
  have hpos : ∀ k, 1 ≤ B ^ k := fun k => Nat.one_le_pow k B (by omega)
  have h8Aux : 8 ≤ B ^ 3 := xLePow_9 3 hB2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : B ^ (6 * a + 10) ≤ B ^ (6 * a + 49) := spanBd2 hB1 (by omega)
    have h2 : 2 * B ^ (6 * a + 49) ≤ B ^ (6 * a + 50) :=
      calc 2 * B ^ (6 * a + 49) ≤ B * B ^ (6 * a + 49) := Nat.mul_le_mul_right _ hB2
        _ = B ^ (6 * a + 50) := by rw [← pow_succ']
    have h3 : 2 * B ≤ B ^ (6 * a + 49) :=
      calc 2 * B ≤ B * B := Nat.mul_le_mul_right _ hB2
        _ = B ^ 2 := by ring
        _ ≤ B ^ (6 * a + 49) := spanBd2 hB1 (by omega)
    omega
  · exact hvs.trans (spanBd2 hB1 (by omega))
  ·
    have h1 : arithVariants N g W D l' + 1 ≤ 2 * B ^ 12 := by have := hpos 12; omega
    have h2 : arithVariants_5 N s' W * arithVariants_4 N g W D l' + 1 ≤ 2 * (B ^ (6 * a + 10) * B ^ 23) := by
      have h := Nat.mul_le_mul hvc hvs
      have := Nat.mul_le_mul (hpos (6 * a + 10)) (hpos 23)
      omega
    calc 2 * (arithVariants N g W D l' + 1) * (arithVariants_5 N s' W * arithVariants_4 N g W D l' + 1)
        ≤ 2 * (2 * B ^ 12) * (2 * (B ^ (6 * a + 10) * B ^ 23)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      _ = 8 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := by ring
      _ ≤ B ^ 3 * (B ^ 12 * (B ^ (6 * a + 10) * B ^ 23)) := Nat.mul_le_mul_right _ h8Aux
      _ = B ^ (6 * a + 48) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    have h1 : (N + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : B ^ 2 ≤ B ^ (6 * a + 4) := spanBd2 hB1 (by omega)
    have := hpos 2
    calc arithVariants_3 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ 8 * B ^ (6 * a + 4) := by omega
      _ ≤ B ^ 3 * B ^ (6 * a + 4) := Nat.mul_le_mul_right _ h8Aux
      _ = B ^ (6 * a + 7) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    have hc := cardLeAnalyticAt hALeB
    have ht := powBoundAux_377 hALeB
    have hW3 : W + 1 ≤ B ^ 3 := by omega
    have h1 : D + l' + N + 2 ≤ B ^ 4 := by omega
    have h4 : 4 ≤ B ^ 2 := xLePow_9 2 hB2 (by norm_num)
    calc 4 * (W + 1) * (D + l' + N + 2) ≤ B ^ 2 * B ^ 3 * B ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 hW3) h1
      _ = B ^ 9 := by ring
      _ ≤ B ^ (6 * a + 50) := spanBd2 hB1 (by omega)
  ·
    exact spanBd2 hB1 (by nlinarith)
end Arithmetic.VariantsCore.PrAxioms.MatFld
end
end
