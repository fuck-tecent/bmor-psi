import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ModuleRealizations5
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants3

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

/- P.M04602 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 ZModCond)
/-- 逐点验证OrthonormalCond的等价刻画。 -/
private theorem matrixIff_25 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (WittField p)) (c : σ → WittField p) (hc : ∀ α, IsUnit (c α)) :
    OrthonormalCond (Matrix.of fun α l => c α * w α l) ↔ OrthonormalCond w := by
  let v : σ → (ResGeo.PFC p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold OrthonormalCond
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold OrthonormalCond
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]
variable {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.prodMes) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
/-- 化简后证明MatrixCond_2的等价刻画。 -/
private theorem matrixCondIff_2 (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submEqCard u w) ↔ MatrixCond_2 P w := by
  have h := matrixIff_25 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [MatrixCond_2, submEqCard, map_mul] using h
omit [DecidableEq σ] in
/-- 改写后证明S.MatrixCondZModCond的等价刻画。 -/
private theorem iffMatrixCondZModCond (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (u : σ → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.MatrixCondZModCond P Z (submEqCard u w) a y e p ↔ S.MatrixCondZModCond P Z w a y e p := by
  have hptAux : MatrixCond_2 P w → ∀ E : FilterPrimesPrimes A n P 𝒜, ZModCond ((P.1 : ℕ) ^ n) Z E p →
      S.mvPEqEval (submEqCard u w) a P E = S.mvPEqEval w a P E := by
    intro hw E hE
    have h := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [SubRead.mvPEqEval, submEqCard, map_mul] using h
  rw [SubRead.MatrixCondZModCond, SubRead.MatrixCondZModCond, matrixCondIff_2 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hptAux hw E hE]
    exact h E hE
  · rw [hptAux hw E hE]
    exact h E hE
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
/-- 化简后证明系数恒等式。 -/
private theorem matrixEqCoeff_7 (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) (α γ β : σ) (l : 𝒜) :
    (P.2 (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [matrixAux_31, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
/-- 分情形证明MatrixCond_2。 -/
private theorem topBot_4 [Finite σ] (w : σ → 𝒜 → A.psIdl) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hw : MatrixCond_2 P w) : MatrixCond_2 P (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [MatrixCond_2, OrthonormalCond, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, matrixEqCoeff_7,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β
/-- 由定义得S.MatrixCondZModCond。 -/
private theorem equivGt_3 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'
/-- 改写后证明S.MatrixCondZModCond。 -/
private theorem matrixGt_47 (hPK : TypCond_2) (hP : P ∈ S.W) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.psIdl) {α γ : σ} (hαγ : α ≠ γ)
    (hlev : ∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l)
    (h : S.MatrixCondZModCond P Z w a y e p) :
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨topBot_4 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).mvPDvdEval _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hlev]
  exact h E hE
/-- 分情形证明TypCondCond_3。 -/
theorem isUnitCastMul : TypCondCond_3 := by
  intro hPK hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => iffMatrixCondZModCond S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hMemInsertSelfEq hM boundedDegree_139 h
  have aevalAux_81 : IsUnit ((N : WittField P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact boundedDegree_139
  have hN : IsUnit (P.2 (-(N : A.psIdl))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left aevalAux_81).neg
  have hvAux : IsUnit (P.2 (v : A.psIdl)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right aevalAux_81
  have hlev : ∀ l, subMemL (fun j => cardIffValuationEq (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      subMemL (fun j => cardIffValuationEq (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hAdjoinEqBy_2 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hMemInsertSelfEq) h2
    · exact zero_le
    · exact le_rfl
  have h2 := equivGt_3 S P hPK hP Z _ _ y e p α γ h
  have h3 := (iffMatrixCondZModCond S P hP Z _ (Function.update 1 α (-(N : A.psIdl)))
    (cardIffValuationEq (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := matrixGt_47 S P hPK hP Z _ _ y e p 1 hαγ hlev h3
  have h5 := (iffMatrixCondZModCond S P hP Z _ (Function.update 1 γ (v : A.psIdl))
    (cardIffValuationEq (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hvAux
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMaxEqMax'Mem : ((M : ℤ) : A.psIdl) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [matrixAux_31, submEqCard, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hNeAux_8 : β = γ
    · subst hNeAux_8
      simp [hαγ, hβα, Equiv.swap_apply_right, hMaxEqMax'Mem]
      ring
    · simp [hβα, hNeAux_8, Ne.symm hβα, Ne.symm hNeAux_8, Equiv.swap_apply_of_ne_of_ne hβα hNeAux_8]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace TopBotCond_3
variable {𝒜 𝒜' : Type} [Fintype 𝒜']
/-- 以求和定义shift。 -/
private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0
/-- 逐点验证和式恒等式。 -/
private theorem shiftEq_14 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]
/-- 逐点验证shift为零。 -/
private theorem shiftEqZero_2 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]
/-- 改写后证明shift。 -/
private theorem gEqInl (F : 𝒜' → 𝒜 → ℤ) : ValFinty fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shiftEq_14]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shiftEq_14 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shiftEqZero_2, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]
/-- 改写后证明DependsOn。 -/
private theorem dependsOnGtShift (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' hvAux
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [hvAux (.inr b) (by simp)]
  | inr b => rfl
/-- 由定义得shift为零。 -/
private theorem shiftEqZero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl
/-- 借助单调性证明shift的上界。 -/
private theorem shiftLeAdd {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (hvAux : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have htermA : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using hvAux (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => htermA b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring
/-- 整理多项式得TopBotCond。 -/
private theorem shiftGt_2 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, natDeg w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    TopBotCond (fun v => v + shift F v) (inlInr_4 w w')
      (matrixAux_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (inlInr_4 w w')) := by
  refine ⟨gEqInl F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [natDeg, matrixAux_31, Fintype.sum_sum_type, inlInr_4, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [natDeg, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [natDeg, matrixAux_31, Fintype.sum_sum_type, inlInr_4, shift]
/-- 由多项式不等式推出L.N的上界。 -/
private theorem cardBound_57 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, primrecSuccPoly, hIsProbabilityMeasureEqUnfold, hValueNonneg_30, -, -⟩ := hL.arithmeticOrder
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hLogEq_149 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hValueNonneg_30])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) := by
          gcongr
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _
end TopBotCond_3
open TopBotCond_3 in
/-- 分情形证明TypCondCond_4。 -/
theorem topBot_8 : TypCondCond_4 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z hZImpl
  obtain ⟨isIntegralAux_183, hByEq_110⟩ := cardBound_57 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans isIntegralAux_183
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ hByEq_110
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : APF.Ultralimits.sgEquiv, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submAux_21 g Z) (eNNRealId φ Z) L.π ∧
      TopBotCond φ (inlInr_4 w w')
        (matrixAux_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.psIdl)) (inlInr_4 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F depAux_134 hContinuousEq using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x hZImpl).2 (Set.range Sum.inl) (shift F)
        (dependsOnGtShift F) (shiftEqZero F) (shiftLeAdd F depAux_134 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, shiftGt_2 w w' top bot _ F hContinuousEq⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
namespace BoundedDegreeCond_5
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 清分母后证明幂的上界。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.TrdegOverCondition ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.logA / 2 := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, hLeTransEq_7⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, lamBinEnt, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Core : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Core hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Core
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := x1.trans hLeTransEq_7
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have coeffIffRange : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨coeffIffRange, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Core (by norm_num))
      (h0.trans hT)) TrdegOverCondition, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (zero_le_one.trans (one 15))]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
    have realAux_37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
    have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have c0 := L.S.bGt.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.ratFuncSubmodule) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) R1A]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans R1A) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have hJA : L.J ≤ L.h := by
      rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Core (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
    have err : log7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [log7]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * logFinrank_5 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left impCastHomEq (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [LiftData.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [LiftData.logA]; ring)
end BoundedDegreeCond_5
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
/-- 由线性关系推出TypCondCond_6。 -/
theorem lawClose : TypCondCond_6 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu opTgt close algebraMapPrimrecSucc
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have tendstoGtAtTop : 0 ≤ r := hr ▸ valNN _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.natNeEval2 q).b (t • x) n = t * (A.natNeEval2 q).b x n :=
      fun t x n => by
    rw [← (A.natNeEval2 q).natAbsEqMul t 0, L2F.natAbsEqX]
  have evalBd : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.natNeEval2 q).b x ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - (A.natNeEval2 q).b x' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.natNeEval2 q).intgIdL x x').2.2.2.2 _ L2Pt.o
        ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • y) x).2.1 (A.natNeEval2 q).intEqZero
    rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((L2F.distBd2 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := fun i => by
    have norm : radius (g i • y).negShift = r := by
      rw [← hr, ← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, show (A.natNeEval2 q).isUnitIffEval (g i • y) =
          g i • (A.natNeEval2 q).isUnitIffEval y from
        (A.placeEq q (g i) y y L2Pt.o).1, ← dist_smul (g i) ((A.natNeEval2 q).isUnitIffEval y),
            (A.intE3 q (g i) L2Pt.o).2]
    have own := ((A.natNeEval2 q).matEqDist (g i • y) ((m : ℝ≥0) • g i • y)).1
    have exMatFull := (abs_le.1 (E.ValMvP.subLeDist_10 (A.natNeEval2 q) (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))
      ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)))).1
    rw [L2F.eqNeSimpEq, matE2, matEqPow, norm, NNReal.coe_natCast] at own
    rw [norm] at exMatFull
    have low : m * (r ^ 2 - δ * r) ≤ (A.natNeEval2 q).b (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (opTgt i) tendstoGtAtTop]
    have := (abs_le.1 (evalBd _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have oneInf := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at oneInf
  have fibre := (abs_le.1 (evalBd _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.natNeEval2 q).b h ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - ∑ i,
      (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left algebraMapPrimrecSucc (∑ i, c i).coe_nonneg]
  simp only [SmMask.logAux_2, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M87676 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA CAT0
open NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
namespace SubmTopCond_2
/-- 用反证法证明所需的q存在。 -/
theorem oneStrictBound_7 {g : Nat.Primes → ℝ} {X : ℝ} {𝒬 : Finset Nat.Primes}
    (sum : ∑ q ∈ 𝒬, g q * Real.log (q : ℕ) ≤ X)
    (h : 2 * X < 𝒬.card) : ∃ q ∈ 𝒬, g q < 1 := by
  by_contra! all
  have := Finset.card_nsmul_le_sum 𝒬 (fun q => g q * Real.log (q : ℕ)) (1 / 2) fun q hq =>
    le_trans (le_trans (by linarith [Real.log_two_gt_d9])
        (Real.log_le_log two_pos (by exact_mod_cast q.2.two_le)))
      (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (all q hq))
  rw [nsmul_eq_mul] at this
  linarith
/-- 改写后证明IsCoprime。 -/
theorem isCoprimeAux_8 {F : Type} [Field F] [NumberField F] {s : 𝓞 F} (hs : s ≠ 0)
    {q : Nat.Primes}
    (h : (padicValInt q (Algebra.norm ℤ s) : ℝ) < 1) : IsCoprime s ((q : ℕ) : 𝓞 F) := by
  have zero : padicValInt q (Algebra.norm ℤ s) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast h)
  have not : ¬ (q : ℕ) ∣ (Algebra.norm ℤ s).natAbs :=
      ((padicValNat.eq_zero_iff.1 zero).resolve_left q.2.ne_one).resolve_left
    (Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hs))
  refine ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q.2).2 not)).cast
      (R := 𝓞 F)).of_isCoprime_of_dvd_left ?_
  rw [← Ideal.mem_span_singleton, ← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_mem _
/-- 分情形证明乘积恒等式。 -/
theorem botEqTop_2 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (inj : Function.Injective (Sum.elim top bot)) (w : σ → 𝒜 → R) (t N : R) :
    submEqCard (fun α => if ∃ β, bot β = α then t else 1) (matrixAux_31 top bot (fun _ => t * N) w) =
      matrixAux_31 top bot (fun _ => N) (submEqCard (fun α => if ∃ β, bot β = α then t else 1) w) := by
  funext α l
  simp only [submEqCard, matrixAux_31, mul_add, Finset.mul_sum, add_right_inj]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h : top β = α
  · rw [if_pos h, if_pos h, if_neg fun ⟨β', e⟩ =>
        Sum.inl_ne_inr (inj (a₁ := .inl β) (a₂ := .inr β') (h.trans e.symm)),
      if_pos ⟨β, rfl⟩]
    ring
  · rw [if_neg h, if_neg h, mul_zero]
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : (2 * L.U + 2) * L.μ₁ < L.S.card ∧ 12 * L.ρ + 8 ≤ L.ε ^ 2 ∧
    (1 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 ∧
    12 * ((L.U : ℝ) ^ 6 * L.top + (L.U : ℝ) ^ 32 * L.top + L.S.c₀ * (L.U ^ 6 * L.ρ : ℕ) * Real.log
        (2 * (L.U ^ 6 * L.ρ : ℕ)) +
      (L.U : ℝ) ^ 13 * ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ
          (L.U ^ 13))) ≤ L.μ₁ ∧
    0 ≤ logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) := by
  have un := TopBotCond_2.addLtCard h
  obtain ⟨coeffIffRange, -, hPowEq_41, -⟩ := BoundedDegreeCond_5.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  obtain ⟨⟨u, -, -⟩, ⟨lam, -⟩, -, lamBinEnt, ⟨-, -, -, l₄⟩, -, -, ⟨-, -, TrdegOverCondition, hOneBd26⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Core : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Core hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Core
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have facBd : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
  have realAux_37 : (1 : ℝ) ≤ L.ρ := facBd.trans (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have c0 := L.S.bGt.nonneg
  have pSL := h0.trans hT
  have sq : (L.U : ℝ) ^ 30 * L.S.lam ≤ (L.S.lam : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right lam (by positivity)).trans_eq (sq _).symm
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) l₄, ?_,
      ?_, ?_, ?_⟩
  · rw [LiftData.ε, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (show 12 * (L.ρ : ℝ) + 8 ≤
        40 * ((L.U : ℝ) ^ 9 * L.S.lam) by linarith)
      (show 0 ≤ ((L.U : ℝ) ^ 5) ^ 2 by positivity)
    linarith [w (zero_le_one.trans lamEqInl) (show 19 < 30 by norm_num),
        mul_nonneg (zero_le_one.trans (one 19)) (zero_le_one.trans lamEqInl)]
  · rw [le_div_iff₀ two_pos, le_div_iff₀ (by positivity)]
    linarith [w zero_le_one (show 3 < 30 by norm_num),
        le_mul_of_one_le_right (zero_le_one.trans (one 30)) lamEqInl, one 3]
  · have hMulEq_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have hPowEq_252 : (L.U : ℝ) ^ 6 * L.ρ ≤ L.S.ratFuncSubmodule :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀         U1Core (by norm_num)) (by positivity)).trans hMulEq_17
    have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
    have SubmInrInlCond : L.J ≤ L.top := by
      rw [LiftData.top]
      exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le U1Core (one_le_pow₀ lamEqInl))
    have t₁ : L.S.c₀ * ((L.U : ℝ) ^ 6 * L.ρ) * Real.log      (2 * ((L.U : ℝ) ^ 6 * L.ρ)) ≤
        2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) :=
      ((mul_le_mul_of_nonneg_left ((Real.log_le_self         (by positivity)).trans
          (show _ ≤ 2 * (L.S.ratFuncSubmodule : ℝ) ^ 2 by
        linarith [le_self_pow₀ R1A two_ne_zero])) (by    positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowEq_252 c0) (by positivity))).trans_eq (by ring)
    have t₂ : logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U             ^ 13) ≤
        2 * ((L.U : ℝ) ^ 13 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ)    ^ 3)) := by
      rw [logAux_6]
      push_cast
      exact ((mul_le_mul_of_nonneg_left ((Real.log_le_self   (by positivity)).trans
          (mul_le_mul_of_nonneg_left hMulEq_17
        (by positivity))) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulEq_17 2) c0)     (by positivity))).trans_eq (by ring)
    have t₃ := mul_le_mul_of_nonneg_left t₂ (zero_le_one.trans (one 13))
    have lamBinEntropy_2 : 12 * L.S.TrdegOverCondition ≤ L.S.lamBinEntropy_2 := by
      have D0Aux : 0 ≤ L.S.TrdegOverCondition := le_trans (by positivity) TrdegOverCondition
      rw [SubRead.lamBinEntropy_2, le_div_iff₀ L.S.hValuePos_2, SubRead.lamBinEnt]
      linarith [mul_le_of_le_one_right D0Aux hOneBd26, show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 by positivity]
    push_cast
    linarith [w xNeZeroIsHomogeneousXNotMem (show 0 < 60 by norm_num), w xNeZeroIsHomogeneousXNotMem (show 26 < 60 by norm_num),
        w pSL (show 0 < 50 by norm_num),
      w pSL (show 6 < 50 by norm_num), w pSL (show 26 < 50 by norm_num),
          w pSL (show 32 < 50 by norm_num)]
  · rw [logAux_6]
    push_cast
    exact mul_nonneg (by positivity) (Real.log_nonneg
        (one_le_mul_of_one_le_of_one_le (by linarith [one 13])
      (one_le_mul_of_one_le_of_one_le (one 13) realAux_37)))
end SubmTopCond_2
open SubmTopCond_2
/-- 逐点验证TypCondCond_9。 -/
theorem houseMove_2 : TypCondCond_9 := by
  intro algMapGt house move boxFrame metric gram swap full A n L hN 𝒜 σ _ _ _ _ B ι _ _ Z z w o top bot y
      y' g t s Y c hElimGt logBd cUA
    ackGt_2 obj rep nullH hY ackGtObj ht obj' norm sne hs
  classical
  obtain ⟨K, k, un⟩ : ∃ K k, TopBotCond_2.NumHt L K k := ⟨_, _, TopBotCond_2.addLtCard hN⟩
  obtain ⟨coeffIffRange, TrdegOverCondition, hPowEq_41, -⟩ := BoundedDegreeCond_5.addLtCard hN
  obtain ⟨space, root, one, total, powLeAdd⟩ := addLtCard hN
  obtain ⟨𝒬, offAux, many⟩ := hN.aux
  have M := algMapGt L.S
  obtain ⟨h0, -, hT, -, -, -, -, ArithActionSpanBoundCond⟩ := un.height
  obtain ⟨-, -, -, x1, hLeTransEq_7⟩ := un.range
  have hObj := un.lamBinEntropy_2.2.2.1
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have hMulLeftCancel := un.placeForm.1
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
  have hAddEqAddMul : c * L.ε ≤ L.U * L.ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have twoAux : c * L.μ₁ ≤ L.U * L.μ₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 cUA) (by linarith)
  have evalEqZero_3 : L.S.GradedFam Z (95 * L.π) := fun P hP =>
      ((boxFrame Z _ L.x hElimGt).1 L.S logBd.exists_ne_zero_ne_one P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_of_add_le_left logBd.card))
      zero_le_two) (Real.exp_pos _).le).trans un.arithmeticOrder).trans (by linarith))⟩
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have K2 : 2 ≤ L.U ^ 13 := le_trans (by omega) un.weight.2.2.1
  have K1 : (1 : ℝ) ≤ (L.U ^ 13 : ℕ) := by exact_mod_cast one_le_two.trans K2
  have Kne : ((L.U ^ 13 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have int := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1
  have scale : ∀ (N : ℕ) (x : A.M.F), A.D ((N : ℝ≥0) • x) = N * A.D x := fun N x => by
    rw [← A.natAbs5 _ 0, A.natAbsEqMul2, NNReal.coe_natCast]
  have exMatFull : ∀ a : sgEquiv, A.D (a • y) = A.D y := fun a => A.actAbsEq a obj.1
  have steps : ∀ i, ∃ f : Nat.Primes → ℝ,
      PrimePadicValNatCond f ((L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13)) ∧
      ∀ (q : Nat.Primes) (m : ℕ), 0 < m → f q ≤ 1 → |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
          Real.exp Y → dist
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
            m * (5 * (L.U * L.ε)) := fun i => by
    have t0 : t i ≠ 0 := ne_zero_of_dvd_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (ht i).1
    have t1 : (1 : ℝ) ≤ |(t i : ℝ)| := by exact_mod_cast Int.one_le_abs t0
    obtain ⟨u, hu⟩ : ∃ u : σ → A.psIdl, u = fun α => if ∃ β, bot β = α then (t i : A.psIdl) else 1 :=
        ⟨_, rfl⟩
    have good := M.mono (M.and rep (M.unit (t i : A.psIdl) (2 * L.J) (by exact_mod_cast t0)
        ((house _ 0).2.1.trans
      (int _ _ (by linarith) (((le_mul_of_one_le_right (abs_nonneg _)
          (one_le_pow₀ (by linarith))).trans (ht i).2).trans
        (Real.exp_le_exp.2 hY)))))) le_rfl
      (q' := fun P => L.S.MatrixCondZModCond P Z (submEqCard u w) (cardIffValuationEq o) y (c * L.ε) (95 * L.π) ∧ ∀ N :
          ℤ, |(t i : ℝ)| * |(N : ℝ)| ≤
        Real.exp Y → L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N) (submEqCard u w)) (cardIffValuationEq o)
            (g (t i * N) • y) (c * L.ε)
          (95 * L.π)) fun P hP ⟨h, unit⟩ => by
      have units : ∀ α, IsUnit (P.2 (u α)) := fun α => by
        rw [hu]
        simp only
        split_ifs
        exacts [unit, map_one P.2 ▸ isUnit_one]
      refine ⟨((swap L.S P Z w o y _ _ hP logBd.order).1 u units).2
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩, fun N hN' => ?_⟩
      obtain ⟨φ, o₁, o₂⟩ := nullH (t i * N) (by rwa [Int.cast_mul, abs_mul])
      have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g (t i * N)) _ hElimGt.1 o₁ o₂
      rw [hu, ← botEqTop_2 ackGt_2.1, ← hu, ← Int.cast_mul]
      exact ((swap L.S P Z _ o _ _ _ hP logBd.order).1 u units).2
        ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
    obtain ⟨C, hC⟩ := full L hN Z (submEqCard u w) o top bot y
        (fun v => g (t i * -((v : ℕ) + 1))) c _ logBd.order
      (le_of_add_le_left logBd.sum) ackGt_2 obj
          (M.mono good le_rfl fun P _ h => ⟨h.1.1, fun v => h.2 _
        ((mul_le_mul_of_nonneg_left (by
          rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
          exact_mod_cast v.2) (abs_nonneg _)).trans (ht i).2)⟩)
    have close : ∀ (N : ℕ) (a : sgEquiv), (N : ℝ) ≤ Real.exp Y →
        L.S.SmBd Z (matrixAux_31 top bot (fun _ => (N : A.psIdl)) (submEqCard u w))
        (cardIffValuationEq o) (a • y) (c * L.ε) (95 * L.π) (c * L.μ₁ + 2 * (2 * L.J)) →
            ∀ (q : Nat.Primes) (m : ℕ),
        dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • ((L.U ^ 13 : ℕ) : ℝ≥0)⁻¹ • C.fiber N))
            ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • a • y)) ≤
          m * (2 * (L.U * L.ε) + 2 * L.ε) := fun N a hN' r q m => by
      obtain ⟨hHouse_15, hHouse_12⟩ := hC N (by simpa using int N _ (by linarith) (by
        simpa using hN'.trans (Real.exp_le_exp.2 hY))) fun v _ h => by
          have : (N : ℤ) = -((v : ℤ) + 1) := by exact_mod_cast h
          omega
      have mat15 := (abs_le.1 (metric L.S Z _ _ _ _ (((L.U ^ 13 : ℕ) : ℝ≥0) • a • y) _ _ _ _ _ evalEqZero_3
        ⟨hHouse_15.1, hHouse_15.2.1.mono coeffIffRange, hHouse_15.2.2.trans TrdegOverCondition⟩
        ⟨(obj.1.valStrictBd a).smul _, ((TransIsLtOne.mapTopBot obj.2.1 a).smul _).mono coeffIffRange, by
          rw [scale, exMatFull]
          refine ((mul_le_mul_of_nonneg_left
              (obj.2.2.trans (show _ ≤ (L.U : ℝ) ^ 32 * L.top by linarith))
            (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)).trans TrdegOverCondition⟩ hHouse_12
        (M.mono r le_rfl fun P hP h => (move L.S P Z _ _ _ _ _ hP h).smul _) (by linarith)).1).2
      rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast, ← Nat.cast_pow] at mat15
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans ((L2F.distBd2 hm _ _).trans ?_)
      rw [RMA.distE, NNReal.coe_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ (one_pos.trans_le K1))
          (Nat.cast_nonneg _)
      rw [← NNReal.coe_natCast, ← RMA.distE, ← mul_smul, mul_inv_cancel₀ Kne, one_smul,
          NNReal.coe_natCast]
      refine mat15.trans ?_
      linarith [hN.low.2.2.1, mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + c * L.ε + 1 ≤ 2 * (L.U * L.ε) + 2 * L.ε by
        linarith) (zero_le_one.trans K1)]
    obtain ⟨f, sum, step⟩ := L.S.bGt.evalEqMap.step C K2 fun v => by omega
    refine ⟨f, ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (add_le_add ?_ le_rfl)⟩, fun q m m0 small mulEqCard => ?_⟩
    · rw [Finset.sum_congr rfl (g := fun _ => A.D y) fun v _ => exMatFull _, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left obj.2.2 (by positivity)
    · have d₀ := close 0 1 (by simpa using (Real.exp_pos Y).le) (M.mono good le_rfl fun P _ h => by
        rw [one_smul, show matrixAux_31 top bot (fun _ => ((0 : ℕ) : A.psIdl)) (submEqCard u w) =
            submEqCard u w by
          funext α l; simp [matrixAux_31]]
        exact h.1) q m
      have d₁ := close ((q : ℕ) ^ m) (g (t i * (q : ℕ) ^ m)) (by
        rw [Nat.cast_pow]
        exact (le_mul_of_one_le_left (by positivity) t1).trans mulEqCard)
            (M.mono good le_rfl fun P _ h => by
          have := h.2 ((q : ℕ) ^ m) (by rwa [Int.cast_pow, Int.cast_natCast,
                                          abs_of_nonneg (a := _ ^ _) (by positivity)])
          rwa [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow (q : ℕ) m (α := A.psIdl)] at this) q m
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
      have d₂ := (step q m).trans (add_le_add le_rfl
          (show _ ≤ m * L.ε from Real.sqrt_le_iff.2 ⟨by positivity, by
        have a := (div_le_self (mul_nonneg (by positivity) (sum.1 q)) K1).trans
          (mul_le_of_le_one_right (show 0 ≤ 4 * (m : ℝ) * (L.ρ + 1) by positivity) small)
        have b := mul_le_mul_of_nonneg_right (le_self_pow₀ m1 two_ne_zero)
            (show 0 ≤ (L.ρ : ℝ) + 1 by positivity)
        linarith [mul_le_mul_of_nonneg_left root (sq_nonneg (m : ℝ))]⟩))
      rw [one_smul, Nat.cast_zero, dist_comm] at d₀
      rw [Nat.cast_pow (q : ℕ) m] at d₁
      refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add d₀ d₂) d₁).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (show 2 + 5 * L.ε ≤ L.U * L.ε by nlinarith)
          (zero_le_one.trans m1)]
  choose f sumsA opTgt using steps
  have primrecAux_3 : 0 < L.U ^ 6 := pow_pos (by have := hN.arithAllDegreesFormLe.1; omega) 6
  have hObjEq := obj.1.smul ((L.U ^ 6 : ℕ) : ℝ≥0)
  have col := (L.S.bGt.box.box _ y' (L.U ^ 6 * L.ρ)
      (Nat.mul_pos primrecAux_3 (by have := un.weight.2.2.2; omega)) hObjEq obj'.1
    (obj.2.1.smul _) (obj'.2.1.mono (Nat.le_mul_of_pos_left _ primrecAux_3))).1
  have d1 := A.one_le_dim
  obtain ⟨q, hq, small⟩ := oneStrictBound_7 (𝒬 := 𝒬) (X := L.μ₁ / 12 + A.dim * (2 * L.J))
      (g := fun q =>
    A.B.scalarIm q (((L.U ^ 6 : ℕ) : ℝ≥0) • y) y' + ∑ i, f i q + padicValInt q (Algebra.norm ℤ s)) (by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      refine add_le_add ?_ ?_
      · have a := col.2 𝒬
        have b := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (sumsA i).2 𝒬
        rw [scale, Nat.cast_pow (α := ℝ)] at a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm] at b
        have pSL := h0.trans hT
        linarith [A.valNonneg4 (hObjEq.box obj'.1), obj'.2.2,
            mul_le_mul_of_nonneg_left obj.2.2 (show 0 ≤ (L.U : ℝ) ^ 6 by positivity),
          mul_le_mul_of_nonneg_right (show (Fintype.card ι : ℝ) ≤
              (L.U : ℝ) ^ 13 by exact_mod_cast ackGtObj)
            (show 0 ≤ (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ
                (L.U ^ 13) by positivity)]
      · have a := sum_le_hasSum 𝒬 (fun q _ =>
            mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
          (hasInt (Algebra.norm ℤ s))
        have b := (div_le_iff₀' (one_pos.trans_le d1)).1 ((house s 0).2.1.trans hs)
        simp only [mul_comm (Real.log _)] at a
        exact a.trans ((Real.log_le_log (abs_pos.2
            (by exact_mod_cast Algebra.norm_ne_zero_iff.2 sne))
          (le_max_right 1 _)).trans b)) (lt_of_le_of_lt (by
      linarith [mul_le_mul_of_nonneg_left hPowEq_41 (zero_le_one.trans d1),
        le_mul_of_one_le_left (show 0 ≤ L.μ₁ by linarith) d1]) many)
  have s₁ := col.1 q
  have s₂ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (sumsA i).1 q
  have s₃ := Nat.cast_nonneg (α := ℝ) (padicValInt q (Algebra.norm ℤ s))
  refine ⟨q, (offAux q hq).1, (offAux q hq).2, isCoprimeAux_8 sne (by linarith), fun m m0 =>
      ⟨?_, fun i =>
    opTgt i q m m0 (by linarith [Finset.single_le_sum (fun i _ => (sumsA i).1 q)
                           (Finset.mem_univ i)])⟩⟩
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have cross : (A.natNeEval2 q).b ((m : ℝ≥0) • y') ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - cPair ((m : ℝ≥0) • y).negShift
      ((m : ℝ≥0) • y').negShift ≤ _ :=
    L.S.bGt.twist.cross q y y' L.ρ (L.U ^ 6) m obj.1 obj'.1 obj.2.1 obj'.2.1 primrecAux_3
  rw [← L2F.natAbsEqX ((m : ℝ≥0) • y'), (A.natNeEval2 q).natAbsEqMul, L2F.natAbsEqX, L2F.eqNeSimpEq,
      L2F.eqNeSimpEq, mat9, mul_assoc,
    ← mul_sub, NNReal.coe_natCast, mul_div_assoc] at cross
  have bound : radius y'.negShift ^ 2 / (2 * (L.U ^ 6 : ℕ)) ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 / 2 := by
    rw [div_div, Nat.cast_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (valNN _) norm 2)
        (show 0 ≤ (L.U : ℝ) ^ 3 * 2 by positivity)
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1 : ℝ) ≤ L.U by linarith)
        (show 5 ≤ 6 by norm_num))
      (sq_nonneg (L.S.lam : ℝ))]
  linarith [le_of_mul_le_mul_left cross (one_pos.trans_le m1),
      mul_le_mul_of_nonneg_left bound (zero_le_one.trans m1),
    one_le_mul_of_one_le_of_one_le m1 one]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace StdLogCond
/-- 改写后证明距离的上界。 -/
theorem distBound_98 {A : SmMask} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one x y) (Nat.cast_nonneg m)
/-- 改写后证明距离恒等式。 -/
theorem distEq_82 {A : SmMask} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RMA.distE, NNReal.coe_inv, NNReal.coe_natCast]
/-- 由多项式不等式推出距离的上界。 -/
theorem distLeMul_26 {A : SmMask} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distEq_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Aux he zero_le_one (by linarith : (0 : ℝ) ≤ k)]
/-- 由多项式不等式推出幂的上界。 -/
theorem coeffLeCard {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.tiA 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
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
open StdLogCond in
set_option maxRecDepth 4096 in
/-- 逐点验证该结论。 -/
theorem varArithVar : HeightTransferDepCondCond_2 := by
  intro finishAux arithAllDegreesForm_7 liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 liouvilleAux_29 A n K hK σ _ _ _ Z z α γ a y hc
    maxNonnegative_9 hcard hNeA hSubalgebraMemArith hMatBd hFilterGt hrp hilAux
  have hM := finishAux K.S
  have mulLeAdd := (liouvilleAux_6 K).1 σ
  have prodMulDistribHprod := (liouvilleAux_5 K hK).2 Z z hc hcard
  have hL := liouvilleAux_2 K hK Z (K.mvPIffEval σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hNodes_4, -, -⟩ := arithAllDegreesForm_7 (F := A.F) 0 0
  have hk1Aux : 1 ≤ K.k := le_trans (hK.oneLePow 122) hK.nodes.1
  have hk2Aux : 2 ≤ K.k := by
    have := hK.powBoundAux_13 (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hk1Aux
  have he1 : 1 ≤ K.tiA 60 := hK.oneBound_7 le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.arithmeticOrder.1.le (hK.oneLeLam 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have saturatedFam : K.S.GradedFam Z ((10 : ℕ) * K.π) := prodMulDistribHprod.1 maxNonnegative_9 10 (by norm_num)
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
  choose g hg using fun v => prodMulDistribHprod.2.1 α γ (N v) hNeA (hExpEq_41 v)
  obtain ⟨C, hDEqRange, hSLeUniv⟩ := liouvilleAux_29 K hK Z (K.mvPIffEval σ) (K.mvPIffEval σ) α γ a y N g
    (fun v => powNeZero (updateTop α γ (N v))) hloc hNeA hilAux hInjectiveEq_13 hNle hFilterGt hrp mulLeAdd.frame
    fun v => ⟨le_trans (hg v) hπ, mulLeAdd.add α γ (N v) hNeA hSubalgebraMemArith⟩
  obtain ⟨G, hRangeEqBy_4, hBGtStep⟩ := K.S.bGt.evalEqMap.step C hk2Aux hCasesm
  rw [hDEqRange] at hRangeEqBy_4
  have hOneBound_25 : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.cardGt2.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.oneLePow 45)) hK.cardGt2.1)
    exact_mod_cast this
  have hDivPosEq_2 : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hDepGtEq := hM.of_prime hRangeEqBy_4 hDivPosEq_2
  have hX :
      2 * (K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hFacE := hK.valuePos_12
    have h1 : K.k * A.D y + logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hFilterGt.2.2 hValueEqZero_15.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have sqrtAux_22 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have memComplSingletonIff : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.powLeF (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.lamBinEntropy_2.2.2
      have hη := hK.levelLeOne
      have hμ := hK.valueNonneg_10
      have hPowEqPowPos_7 : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at memComplSingletonIff
      nlinarith [mul_le_mul_of_nonneg_right sqrtAux_22 hFacE.le]
    rw [div_le_iff₀ hDivPosEq_2, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hk1' : (1 : ℝ) ≤ K.k := by exact_mod_cast hk1Aux
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.valueNonneg_10 hk1'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hDepGtEq hX fun P _ hP m hm hIsLocalRingEqIdeal => ?_
  have hq1Aux : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have diffExp : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1Aux.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hExpEqBy_35 : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := prodMulDistribHprod.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNeA hExpEqBy_35
  refine ⟨g', hg', ?_⟩
  have hy : K.ssrMvP Z (K.mvPIffEval σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.tiA 60) 100 1 :=
    hL.cardGt2 a y (K.tiA 60) 100 hFilterGt hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.psIdl) ≠ (N v : A.psIdl) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hCasesm v]
  have hUnfoldEq_3 : localHeight (0 : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.valuePos_3]
  have h0 := hSLeUniv 0 hUnfoldEq_3 (by simpa using hsN 0 le_rfl)
  have hAddNonneg :
      matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.psIdl)) (K.mvPIffEval σ) = K.mvPIffEval σ := by
    funext β l
    simp [matrixAux_31]
  rw [hAddNonneg] at h0
  have d0 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 100 99 1 2 saturatedFam hy h0 (by norm_num) (by norm_num) hcc
  have A0A : dist y ((K.k : ℝ≥0)⁻¹ • C.fiber 0) ≤ 4 * K.tiA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hLogEqBy_29 : localHeight (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl) ≤ 3 * K.J := by
    have := hNodes_4 _ _ diffExp hu.le
    linarith [hK.valuePos_3]
  have hU := hSLeUniv _ hLogEqBy_29 (hsN _ (by positivity))
  have hgy := hL.carry Z (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (mulLeAdd.add α γ _ hNeA hSubalgebraMemArith) hy
  have d1 := liouvilleAux_3 K hK Z _ _ _ _ _ _ _ 99 99 1 2 saturatedFam hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toGsGeo.sgAbsEq g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.fiber (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.psIdl)) ≤ 4 * K.tiA 60 := by
    refine distLeMul_26 hk1Aux he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuCore : g' • (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (g' • y)) := by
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
  have hme : 0 ≤ (m : ℝ) * K.tiA 60 := mul_nonneg (Nat.cast_nonneg m) (hK.valPos4 60).le
  rw [hnuCore]
  calc _ ≤ _ := dist_triangle4 _
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.fiber (((P.1 : ℕ) : A.psIdl) ^ m)))
        ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.fiber 0)) _
    _ ≤ m * (4 * K.tiA 60) + m * K.tiA 60 + m * (4 * K.tiA 60) := add_le_add (add_le_add e1 hstepA) e3A
    _ ≤ m * K.tiA 59 := by linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end
