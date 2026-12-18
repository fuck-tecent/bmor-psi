import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations4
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

/- P.M37565 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH dep3)
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
omit [DecidableEq ι] in
/-- 由β'推出SmLiftH。 -/
private theorem depGtInr (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injectiveAux_2 h), fun β β' => ?_⟩
  change zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)) ≠ _
  exact hR.hDepNeInr β β' _
omit [DecidableEq ι] in
/-- 逐点验证和式恒等式。 -/
private theorem depEq_29 (hR : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (β : InrD dep)
    (h : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)) :
    (fun j => (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (algMap K dep τ (β, false), j)) =
      fun j => (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : depAux_19 K dep τ ω (algMap K dep τ (β, false), j) = 0 := (hR.hDepEq ω).1 (β, false) j
  change aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) + depAux_19 K dep τ ω (algMap K dep τ (β, false), j) =
    0 + polyMvP K dep τ ω ((β, true), j)
  rw [h₁, hR.hDepEqTop β j]
  simp [polyMvP, h]
set_option maxRecDepth 4096 in
/-- 分情形证明DepCondCond_8。 -/
theorem depLeTrans : DepCondCond_8 := by
  intro liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := liouvilleAux K dep τ hK hS
  have L := liouvilleAux_2 K hK R.Z (K.mvPIffEval (toLexA K dep))
  have mulLeAdd := (liouvilleAux_6 K).1 (toLexA K dep)
  have hloc := R.hElimGt.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have h6Aux : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  set top : InrD dep → toLexA K dep := fun β => algMap K dep τ (β, false)
  set bot : InrD dep → toLexA K dep := fun β => Sum.inr (β, true)
  have hsep : SmLiftH top bot := depGtInr hR
  have hSubalgebraMemArith : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have subringAux_507 : K.ssrMvP R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) ((APF.RMA.box (R.y₀) (R.Θ ω)))
      (K.tiA 60 + K.tiA 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.depAux_9 (R.depAux_16 ω) h2
  have hTopGtDep : K.ssrMvP R.Z (matrixAux_31 top bot (fun _ => (0 : A.psIdl)) (K.mvPIffEval _)) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω)
      ((APF.RMA.box (R.y₀) (R.Θ ω))) (K.tiA 60 + K.tiA 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.mvPDvdEval top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 subringAux_507
  have hpullCore := (mulLeAdd.mvPDvdEval top bot (fun β => z (G.InrD.submatId β)) hsep).2.2 hSubalgebraMemArith fun _ => 0
  have hoff' : saMvP (submAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := liouvilleAux_2 K hK R.Z (matrixAux_31 top bot (fun _ => (0 : A.psIdl)) (K.mvPIffEval (toLexA K dep)))
  have sm2 := L₀.carry R.Z (dep11 K dep τ z) _ g _ _ _ 99 1 _ hloc hoff' hpullCore hTopGtDep
  have algebraMapEqSingle : K.ssrMvP R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (g • ((APF.RMA.box (R.y₀) (R.Θ ω))))
      (K.tiA 60 + K.tiA 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.mvPDvdEval top bot _ _ _ _ _ _ hsep fun β => ?_).1 sm2
    by_cases h : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => subMemL f l) (depEq_29 hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, RealDep.val]
  have evalEqZero_3 : K.S.GradedFam R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep) R.hElimGt hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := liouvilleAux_3 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ evalEqZero_3 algebraMapEqSingle subringAux_507 (by norm_num) (by norm_num) h6Aux
  have one_le := hK.oneBound_7 (i := 60) (by norm_num)
  have hDistBound_9 : dist (g • ((APF.RMA.box (R.y₀) (R.Θ ω)))) ((APF.RMA.box (R.y₀) (R.Θ ω))) ≤ 7 * K.tiA 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ m * (7 * K.tiA 60) := by
    unfold DepSmDep.sub19
    rw [← (A.placeEq q g ((m : ℝ≥0) • ((APF.RMA.box (R.y₀) (R.Θ ω)))) 0 L2Pt.o).1]
    refine ((A.natNeEval2 q).distBd26 _ _).trans ?_
    rw [GsGeo.sgAbsEq, ← GsGeo.arLeftMat, RMA.distE, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hDistBound_9 (Nat.cast_nonneg m)
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.logDetEqMax.1])
  have hfin : K.L * (7 * K.tiA 60) ≤ K.tiA 10 * K.J := by
    have e₁ := hK.mulBoundAux_6 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.valPos4 73
    have e₃ := RealDep.LamLowDepData.mulEqAdd_2 (K := K) 60
    have hJA := hK.valuePos_3
    calc K.L * (7 * K.tiA 60) = 7 * (K.tiA 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.tiA 73 * K.J := by nlinarith
      _ ≤ K.tiA 10 * K.J := mul_le_mul_of_nonneg_right e₁ hJA.le
  calc Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.tiA 60)) := mul_le_mul_of_nonneg_left hν diffExp
    _ = (m * Real.log (q : ℕ)) * (7 * K.tiA 60) := by ring
    _ ≤ K.L * (7 * K.tiA 60) := mul_le_mul_of_nonneg_right hLogLeL (by linarith)
    _ ≤ K.tiA 10 * K.J := hfin
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLeRangeInclusion (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) (hR : RangeInclusionDepDepData K dep τ)
    {R : DepSmDep K dep τ} {q : Nat.Primes} {m : ℕ} (hg : ValH R q m) (l : ι) :
    τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ringHomMembership_2 l
  have hcast : ((m * rangeInc K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (rangeInc K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have maxNonnegative_9 := hN.logDetEqMax.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.powLeF (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.powEq_14
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.powEq_15 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.powBoundAux_20 hN.valuePos_3.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powBd2 60).le
  have hL0Aux : 0 ≤ K.L := hN.valuePos_8.le
  have ht0Aux : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have ht1Aux : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRrNonneg : (0 : ℝ) ≤ rangeInc K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (rangeInc K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hb0Aux : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have lamAux_78 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hRrNonneg, mul_le_mul_of_nonneg_right h3 lamAux_78,
      mul_le_of_le_one_left hb0Aux ht1Aux]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) ht1Aux
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRrNonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0Aux,
      mul_le_mul_of_nonneg_right hp hL0Aux]
omit [DecidableEq ι] in
/-- 由β'推出SmLiftH。 -/
private theorem depGtInr_2 (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injectiveAux_2 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injectiveAux_2
    (show algMap K dep τ (β, false) = algMap K dep τ (β', true) from h))).2
/-- 由线性关系推出指数的上界。 -/
private theorem expDep (hN : K.LamLowDepData) (hR : RangeInclusionDepDepData K dep τ) {R : DepSmDep K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : ValH R q m) {z : ι → K.C → ℤ}
    (hz : ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z) (β : InrD dep) (I : K.C) :
    |(z (G.InrD.submatId β) I : ℝ)| * Real.exp (logLeRk2 K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.realAux_2) ≤
      Real.exp (logLeRk2 K dep (algMap K dep τ (β, false))) := by
  have hX : logLeRk2 K dep (Sum.inr (β, true)) = K.realAux_2 := rfl
  have hW : logLeRk2 K dep (algMap K dep τ (β, false)) = K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L :=
    hR.hDepEqAdd β _ (hR.ringHomMembership_2 _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have maxNonnegative_9 := hN.logDetEqMax.1
  have hzs := hN.logDetEqMax.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (rangeInc K τ (G.InrD.submatId β) : ℕ) := Nat.cast_nonneg _
  have hpowA : ((q : ℕ) : ℝ) ^ (m * rangeInc K τ (G.InrD.submatId β)) ≤
      Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rangeInc K τ (G.InrD.submatId β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.InrD.submatId β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * rangeInc K τ (G.InrD.submatId β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.InrD.submatId β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.realAux_2 := by linarith [Real.add_one_le_exp K.realAux_2]
  calc |(z (G.InrD.submatId β) I : ℝ)| * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2)
      ≤ Real.exp K.realAux_2 * (Real.exp ((rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.realAux_2 + 2 * K.x * K.r + K.realAux_2) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hpowA (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.realAux_2 + (rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.realAux_2 + 2 * K.x * K.r + K.realAux_2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)
/-- 逐点验证saMvP。 -/
private theorem submDep_14 (hN : K.LamLowDepData) (Z : toLexA K dep × K.C → sm16) :
    saMvP (submAux_21 1 Z) (eNNRealId (dep11 K dep τ 0) Z) K.π := by
  have e1 : submAux_21 1 Z = Z := rfl
  have e2 : eNNRealId (dep11 K dep τ 0) Z = Z := by
    funext x ω
    simp [eNNRealId, dep11, topBot_2]
  rw [e1, e2]
  simp [saMvP, APF.ResGeo.eventProb, hN.arithmeticOrder.1.le]
/-- 逐点验证saMvP。 -/
private theorem submMatrixDep_2 (depAux_133 : DepFinrankEqInlDepData K dep τ) {R : DepSmDep K dep τ} {g : APF.Ultralimits.sgEquiv}
    {z : ι → K.C → ℤ} {p : ℝ} (h : saMvP (submAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) p) :
    saMvP (submAux_21 g R.F) (eNNRealId (matrixDep_3 K dep z) R.F) p := by
  have hmapAux := Arithmetic.E.arithElimInr.2.2.2.2.1 _ _ _ h
    (fun (α : mat2 dep × K.C) v => v (Prod.map (algMap K dep τ) id α))
  have e : eNNRealId (matrixDep_3 K dep z) R.F =
      fun α ω => eNNRealId (dep11 K dep τ z) R.Z (Prod.map (algMap K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (depAux_133.hDepEqFinrankEq z fun x => R.Z x ω) α).symm
  rw [e]
  exact hmapAux
/-- 分情形证明DepCondCond_3。 -/
theorem varArithDep : DepCondCond_3 := by
  intro injectiveAlgebraMap_26 modMonomialAux hMBound_8 A n ι _ _ K dep τ hN hS R q m hg
  have hR := injectiveAlgebraMap_26 K dep τ hN hS
  have depAux_133 := modMonomialAux K dep τ hN hS
  refine ⟨fun l => mulLeRangeInclusion hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : APF.Ultralimits.sgEquiv, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z →
      saMvP (submAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hMBound_8 K hN).2 R.Z (logLeRk2 K dep) R.hElimGt hR.card.1).2.2
        (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.InrD.submatId β)) (depGtInr_2 hR) (expDep hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold saMvP at hg' ⊢
      exact hg'.trans (by linarith [hN.arithmeticOrder.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : saMvP (submAux_21 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact submDep_14 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, submMatrixDep_2 depAux_133 key⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
/-- 用归纳法证明DepCondCond_14。 -/
theorem hframeDep : DepCondCond_14 := by
  intro hptAux mulLeAdd A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hptAux K.S P (matrixDep_4 K dep z) E hP (((mulLeAdd K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.rkBd P).act.hom h).app Unit ((K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
    rw [← GsGeo.stepEqAct, ← GsGeo.arLeftMat, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.rkBd P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SMS.Hom.appE3, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.rkBd P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SMS.Hom.appE, ihx, ihy]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
/-- 由线性关系推出DepCondCond_13。 -/
theorem depMvPoly : DepCondCond_13 := by
  intro finishAux_2 liouvilleAux liouvilleAux_4 arithCond _ liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hSphereMem := a.mvP4 N s t y hN hst hrp
  have hmid : K.SubmSubmCondCond y := (arithCond K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hLevelFrame := (finishAux_2 K.S a.F).rep _ _ y _ _ _ hrp.2
  have hPowEqBy_143 : K.S.NatDegreeBoundedDegreeCond_2 a.F y (N * K.tiA 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hLevelFrame
    exact hLevelFrame
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have subNeZero := hK.valPos4 10
  have hSubmZModEq_2 := hK.valPos4 40
  have hZeroLeEq_3 := hK.valPos4 50
  have he0 : 0 ≤ (N : ℝ) * K.tiA 50 := mul_nonneg (Nat.cast_nonneg N) hZeroLeEq_3.le
  have htop := a.top y (N * K.tiA 50) hmid he0 hPowEqBy_143
  unfold SmMask.logAux_2 at htop
  have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt (liouvilleAux K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (show 10 <        59 by norm_num)
  have sqrtLog_7 := (liouvilleAux_3 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : radius y.negShift ≤ N * (9 / 10 * K.Q * K.lam) + N * K.tiA 50 := by
    have hw := ((liouvilleAux_4 K dep τ hK hS).depAux_13 N s t hst).1
    have := (abs_le.1 sqrtLog_7).2
    linarith
  have hQe : (K.Q : ℝ) * K.tiA 10 = K.tiA 9 := hK.addEq_58 9
  have pointsAux_15 : (K.Q : ℝ) ^ 11 * K.tiA 50 = K.tiA 39 := hK.powEq_4 (by norm_num)
  have hLamEqZeroLe : K.tiA 50 ≤ K.lam := by
    have := hK.powLeLeOneInvPosLe (show 0 ≤ 50 by norm_num)
    rwa [RealDep.LamLowDepData.lamEq_3] at this
  have valuePosOneNeZero := hK.mulBoundAux_6 (show 9 < 10 by norm_num)
  have hMulBoundEq_4 := hK.mulBoundAux_6 (show 9 < 39 by norm_num)
  have hMulBoundEq_3 := hK.mulBoundAux_6 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJA.le) (zero_le_one.trans hlam)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hlam
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJA.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.tiA 10 * K.J * radius y.negShift ≤
      K.tiA 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.tiA 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg subNeZero.le hJA.le)
  have a2 : K.tiA 10 * K.J * (N * K.tiA 50) ≤ K.tiA 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.tiA 10 * K.J * (N * K.tiA 50) = (K.tiA 10 * K.J * N) * K.tiA 50 := by ring
      _ ≤ (K.tiA 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hLamEqZeroLe (mul_nonneg (mul_nonneg subNeZero.le hJA.le) (Nat.cast_nonneg N))
      _ = K.tiA 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.tiA 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.tiA 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4A : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.tiA 50) =
      K.tiA 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← pointsAux_15]; ring
  have ackBd2 : K.tiA 40 * K.J ≤ K.tiA 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 hSubmZModEq_2.le
  have hMulEqMulLeMul_2 := mul_le_mul_of_nonneg_right valuePosOneNeZero hP0
  have hMulLeMulOfNonnegRightEq_23 := mul_le_mul_of_nonneg_right hMulBoundEq_4 hP0
  have hMulLeMulOfNonnegRightEq_25 := mul_le_mul_of_nonneg_right hMulBoundEq_3 hP0
  have reindexFromBlocks := mul_nonneg (hK.valPos4 9).le hP0
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
set_option maxRecDepth 4096 in
/-- 用反证法证明DepCondCond_12。 -/
theorem varArithDep_7 : DepCondCond_12 := by
  intro levelAux submCondFilter residueEqZero A n ι _ _ K dep τ a hK _ w x b hx sqrtLog_7 hD
  have ExpSpanBoundCond := submCondFilter K hK
  have matrixAux_72 := residueEqZero K hK a.F (K.mvPIffEval (mat2 dep))
  have SL := levelAux K.S a.F
  obtain ⟨hLe, hL2, hAbsPosEq, hLinearCombinationEq_3⟩ := hK.mulBoundAux_13
  set L : ℕ := ⌈K.tiA 4⌉₊
  have hx1 : K.SubmCond_8 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨⟨hrf, hrlCore, hRangeEq_4⟩, hrn, -, c, hc1, hc2Core, hCutEqMin⟩ :=
    K.S.bGt.twist.logPos a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.intE hfin hlab hAbsPosEq
  set r := Ultralimits.AMAlg.sumSm2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2Aux : K.SubmCond_8 2 r := by
    unfold RealDep.SubmCond_8
    refine ⟨hrf, hrlCore.mono (by omega), ?_⟩
    have h0 := hK.valuePos_12
    push_cast at hDx ⊢
    linarith
  have hMulLeQ_2 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have separableAux_20 : K.SubmSubmCondCond r := ExpSpanBoundCond.mid 2 r hr2Aux hMulLeQ_2
  have hMatrixEq_47 := matrixAux_72.levelAux w x (K.tiA 60) 100 1 hx
  have computableAux_145 := SL.comp x (K.tiA 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (AMAlg.maxMin9 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (AMAlg.maxMin8 _ _) (AMAlg.lipschitzMaxMin _ _) hMatrixEq_47
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hAevalNeZero_4 := hK.oneLeLam 10
  have hPowEq_198 : K.S.NatDegreeBoundedDegreeCond_2 a.F r (K.tiA 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ computableAux_145 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.tiA 60) separableAux_20 (hK.valPos4 60).le hPowEq_198
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have hLamEqDivEqMulInv : 0 ≤ K.lam * K.J := by positivity
  have intermediateFieldIndepCondMap : (K.Q : ℝ) * K.tiA 10 = K.tiA 9 := hK.addEq_58 9
  have hPowEqPowEq_3 : (K.Q : ℝ) ^ 11 * K.tiA 60 = K.tiA 49 := hK.powEq_4 (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.tiA 4 * K.tiA 4 = K.tiA 8 * K.lam := RealDep.LamLowDepData.mulEqLam (K := K) 4 4
  have addLePow_15 := hK.mulBoundAux_6 (i := 9) (j := 40) (by norm_num)
  have hMulBoundEq_5 := hK.mulBoundAux_6 (i := 9) (j := 49) (by norm_num)
  have modelAux_5 := hK.mulBoundAux_6 (i := 8) (j := 9) (by norm_num)
  have primrecGtPair := hK.valPos4 4
  have hLowerEq := hK.valPos4 10
  have hValuePosEq_3 := hK.valPos4 40
  have t1 : K.tiA 10 * K.J * radius r.negShift ≤ K.tiA 9 * (K.lam * K.J) := by
    calc K.tiA 10 * K.J * radius r.negShift ≤ K.tiA 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans sqrtLog_7) (by positivity)
      _ = (K.Q * K.tiA 10) * (K.lam * K.J) := by ring
      _ = K.tiA 9 * (K.lam * K.J) := by rw [intermediateFieldIndepCondMap]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.tiA 60 = K.tiA 49 * (K.lam * K.J) := by
    rw [← hPowEqPowEq_3]; ring
  have t3A : K.tiA 40 * K.J ≤ K.tiA 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg hValuePosEq_3.le hJA.le)
    nlinarith
  have univPiFinset : K.tiA 49 * (K.lam * K.J) + K.tiA 40 * (K.lam * K.J) ≤ K.tiA 9 * (K.lam * K.J) := by
    nlinarith
  have ltOfLeOfNeSubAddCancel : 4 * (K.tiA 9 * (K.lam * K.J)) ≤ K.tiA 8 * (K.lam * K.J) := by nlinarith
  have hAddLePow : -A.logAux_2 a.q a.Λ r + A.logAux_2 a.q a.Λ x ≤ K.tiA 8 * (K.lam * K.J) := by
    have hD' : A.logAux_2 a.q a.Λ x ≤ 2 * (K.tiA 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2Core
    linarith [Int.floor_le b]
  · by_contra! hlt
    have hHComp : (0 : ℝ) < L := by exact_mod_cast hAbsPosEq
    have h1 : (L : ℝ) * A.poly2 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.tiA 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt hHComp
    have h2 : (L : ℝ) * (-(K.tiA 4 * K.J)) ≤ K.tiA 4 * (-(K.tiA 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.tiA 4 * (-(K.tiA 4 * K.J)) = -(K.tiA 8 * (K.lam * K.J)) := by
      rw [show K.tiA 4 * (-(K.tiA 4 * K.J)) = -((K.tiA 4 * K.tiA 4) * K.J) by ring, e8]; ring
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M03710 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (DepCond_2)
open Arithmetic.G (InrD mat2)
/-- 由线性关系推出对数的上界。 -/
private theorem polynomialBound_10 {A : SmMask} {c : ℝ} (hL : ColumnAxioms A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.natNeEval2 q).intE p = 0) {T T' : A.M.Sub Unit} (hdegAux : A.idlEqP T' = A.idlEqP T) :
    A.poly2 q p T - Real.log (q : ℕ) * (√(RLat.rkDist T T') * dist p L2Pt.o) ≤ A.poly2 q p T' := by
  have h := (hL.twist.evalBd q p p hp hp).2.2 T T'
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 diffExp
  rw [mul_sub] at hb
  simp only [SmMask.poly2, hdegAux]
  linarith
/-- 清分母后证明对数的上界。 -/
private theorem logLeMul_7 {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.tiA 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.powBd2 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h8Aux : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have hPowEqOnePow := (hN.powBd2 8).ne'
  have hMulLeMulOfNonnegLeftEq := (hN.powBd2 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg diffExp hr0) (by have := hN.powBd2 15; positivity)
    _ = K.tiA 7 * K.J := by
        rw [RealDep.tiA, RealDep.lam, h8Aux]
        field_simp
/-- 由线性关系推出RLat.rkDist的上界。 -/
private theorem powBoundAux_258 (domDeg : DepSubCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hN : K.LamLowDepData)
    (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep}
    (h : a.submAux_47 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.submAux_47 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    RLat.rkDist T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundAux_13 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (domDeg a hN hS).2 T T' U _ _ 3 3 h h' hc
  have relIndexAux_2 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.powBd2 32) (hN.relLe (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.powBoundAux_20 zero_le_one (by norm_num)
  have hPowBound_74 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.powBd2 30) (hN.relLe (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.powBd2 32)).le
  linarith
/-- 由线性关系推出乘积的上界。 -/
private theorem addLeMul_7 {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) :
    K.tiA 4 * K.J + K.tiA 7 * K.J + K.tiA 10 * K.J ≤ K.tiA 2 * K.J := by
  have h1 := hN.powLeLeOneInvPosLe (i := 4) (j := 7) (by norm_num)
  have h2 := hN.powLeLeOneInvPosLe (i := 7) (j := 10) (by norm_num)
  have h3 := hN.mulBoundAux_6 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.valPos4 4
  have h := mul_le_mul_of_nonneg_right (show K.tiA 4 + K.tiA 7 + K.tiA 10 ≤ K.tiA 2 by linarith)
    hN.valuePos_3.le
  rw [add_mul, add_mul] at h
  exact h
/-- 由多项式不等式推出该结论。 -/
theorem varArithDep_5 : DepCondLiouvilleCond_3 := by
  intro _ domDeg fderivEqAdd A n ι _ _ K dep τ a hN hS V z x hz hx hcaseA
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.bGt
  set l := V.subMemL x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have depCond_7 : -(K.tiA 4 * K.J) ≤ A.poly2 a.q a.Λ T₀ := V.valuationPrimesMulVecLin _ _ _ hb
  have hadm : ∀ w, a.UnifDiff w → ExpLogCond K a.q a.PrimrecConstCond 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have hadm0 : a.UnifDiff 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := fderivEqAdd a hN hS V
  have honeA : ∀ T, A.cardPos2 (a.mv 0) T = T := fun T => by
    rw [a.exFilter]
    exact A.arActA.one Unit T
  have injectiveWord : A.StepGen T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submMatrixDep 0 (hadm 0 hadm0))).1.1
    rwa [honeA] at this
  have hinv : ∀ g : APF.Ultralimits.sgEquiv, A.poly2 a.q (g • a.Λ) (A.cardPos2 g T₀) = A.poly2 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ injectiveWord
  have hdegAux : ∀ g : APF.Ultralimits.sgEquiv, A.idlEqP (A.cardPos2 g T₀) = A.idlEqP T₀ := fun g => A.cardPosEq g injectiveWord
  have hvol : ∀ g : APF.Ultralimits.sgEquiv, (A.natNeEval2 a.q).intE (g • a.Λ) = 0 :=
    fun g => (A.intE3 a.q g a.Λ).1.trans a.intE
  have hsum := addLeMul_7 hN
  have hJA := hN.valuePos_3
  have hValueNonneg_56 := hN.valPos4 7
  have hMulLeMulOfNonnegLeftEq_6 := hN.valPos4 10
  have hMulPosEq_5 := mul_pos hMulLeMulOfNonnegLeftEq_6 hJA
  change -(K.tiA 2 * K.J) ≤ A.poly2 a.q (a.mv z • a.Λ) (A.cardPos2 (a.mv x.y) T₀)
  rcases hcaseA with hy | ⟨hy, hst⟩ | ⟨hz0Aux, hsmCore⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, honeA]
    have coefficientNormAux := (hv1 (a.mv z) z x.s x.t l hW (a.submMatrixDep z (hadm z hz))).2 hst
    have hT0Aux := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submMatrixDep 0 (hadm 0 hadm0))).2 hst
    rw [honeA] at hT0Aux
    have hd : RLat.rkDist (A.cardPos2 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      powBoundAux_258 domDeg a hN hS coefficientNormAux hT0Aux
    have hc := polynomialBound_10 hL (hvol (a.mv z)) (T := A.cardPos2 (a.mv z) T₀) (T' := T₀)
      (hdegAux (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) L2Pt.o = dist a.Λ L2Pt.o := by
      calc dist (a.mv z • a.Λ) L2Pt.o = dist (a.mv z • a.Λ) (a.mv z • (L2Pt.o : A.X a.q)) := by
            rw [(A.intE3 a.q (a.mv z) L2Pt.o).2]
        _ = dist a.Λ L2Pt.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) L2Pt.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.evalBd
    have hm : Real.log (a.q : ℕ) * (√(RLat.rkDist (A.cardPos2 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) L2Pt.o) ≤ K.tiA 7 * K.J := logLeMul_7 hN hd dist_nonneg hlip
    clear hv1 coefficientNormAux hT0Aux hlip hdist hinv hdegAux hvol honeA injectiveWord
    linarith
  · rw [hz0Aux, a.exFilter, one_smul]
    obtain ⟨h, hNatDegreeEqPoly, hoff⟩ := a.small x.y hsmCore
    have intermediateFieldAux_131 := (hv1 h x.y x.s x.t l hW hoff).1
    have hExp3 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.submMatrixDep x.y (hadm _ hxa))).1
    have hd : RLat.rkDist (A.cardPos2 h T₀) (A.cardPos2 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      powBoundAux_258 domDeg a hN hS intermediateFieldAux_131 hExp3
    have hc := polynomialBound_10 hL a.intE (T := A.cardPos2 h T₀) (T' := A.cardPos2 (a.mv x.y) T₀)
      ((hdegAux (a.mv x.y)).trans (hdegAux h).symm)
    have hm := logLeMul_7 hN hd dist_nonneg a.evalBd
    have homMove := (hL.twist.evalBd a.q a.Λ (h • a.Λ) a.intE (hvol h)).1 (A.cardPos2 h T₀)
    rw [hinv, dist_comm] at homMove
    have algMap147 := (abs_le.1 homMove).1
    clear hv1 intermediateFieldAux_131 hExp3 hoff hinv hdegAux hvol honeA injectiveWord homMove
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace DepStdCond_2
/-- 化简后证明乘积恒等式。 -/
theorem algebraMapEqMul_4 {A : SmMask} {n : ℕ} (K : RealDep A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.psIdl) * K.val f := by
  simp only [RealDep.val, Int.cast_mul, Finset.mul_sum, mul_assoc]
/-- 由线性关系推出指数的上界。 -/
theorem expBd4 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hPolyEq_5 : (0 : ℝ) < (Q' : ℝ) := (hK.powBd2 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.valuePos_3 (hK.powBd2 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' hPolyEq_5).2 h).trans (div_le_div_of_nonneg_left hK.valuePos_3.le (hK.powBd2 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.powBoundAux_20 hK.valuePos_3.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]
end DepStdCond_2
/-- 分情形证明该结论。 -/
theorem oneLtOnePos : DepCondLiouvilleCond_2 := by
  classical
  intro A T K a Q' M equivFin2 y e hK hQ hEquivFinIff hι hV
  have hN := hK.num
  have hq0Aux : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have diffExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.hCEq (Fin equivFin2.length × T.ι) (fun p => y (equivFin2.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hEquivFinIff hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ equivFin2 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ equivFin2, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + localHeight (y v l)) := by
    intro v hvAux l
    have hs := (List.mem_iff_get.1 hvAux).choose_spec
    have := hc' ((List.mem_iff_get.1 hvAux).choose, l)
    simp only [hs] at this
    simp only [d, hvAux, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := DepStdCond_2.expBd4 hN hQ hq0Aux (e v l) (hV.adm v l).2
    by_cases hvAux : v ∈ equivFin2
    · exact ((hd v hvAux l).2.2 I).trans hx
    · simp only [d, hvAux, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.PrimrecConstCond l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.valuePos_3.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCond l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diffExp
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCond l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hvAux => ?_, fun v hvAux l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCond l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0Aux.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCond l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCond l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg hq0Aux.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases hvAux : v ∈ equivFin2
      · exact (hd v hvAux l).2.1 hy
      · funext I
        simp only [d, hvAux, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v hvAux
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v hvAux l).1
    rw [DepStdCond_2.algebraMapEqMul_4, ← h1]
    push_cast
    ring
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)
namespace DepMatrixCond_2
variable {ι : Type} {dep : ι → ℕ}
/-- 定义matrixDep_11的取值规则。 -/
def matrixDep_11 {R : Type} [One R] (u : ι → R) : mat2 dep → R
  | (_, false) => 1
  | (β, true) => u (G.InrD.submatId β)
/-- 由isUnit_one推出IsUnit。 -/
theorem isUnitMatrixDep {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : mat2 dep) :
    IsUnit (matrixDep_11 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _
/-- 逐点验证OrthonormalCond。 -/
theorem matrixGtMul {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittField p))
    (c : σ → WittField p) (hc : ∀ α, IsUnit (c α)) (hw : OrthonormalCond w) :
    OrthonormalCond (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (ResGeo.PFC p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold OrthonormalCond
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]
end DepMatrixCond_2
open DepMatrixCond_2 in
/-- 逐点验证该结论。 -/
theorem depZMod : DepCondLiouvilleCond_5 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => matrixDep_11 u α * P.2 (K.mvPIffEval (mat2 dep) α l),
    matrixGtMul _ _ (isUnitMatrixDep hu) (((hR K).1 (mat2 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.rkE dep y fun α l => matrixDep_11 u α * P.2 (K.mvPIffEval (mat2 dep) α l)) =
      Matrix.of fun α l => matrixDep_11 u α * P.2 (matrixDep_4 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.rkE, matrixDep_4, matrixDep_11, ← hy]
      ring
    · rfl
  simp only [subAux_29, specialisesElim, SubRead.mvPEqEval, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).matNeZero.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (isUnitMatrixDep hu))
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_236 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have hQ1Aux : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have hmarkedCore : 0 < Q ^ 100 := by positivity
  have hAlgebraMapMemA : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ hmarkedCore
  have hOneLeMul_3 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have hParEq_2 : Q ≤ Q ^ 100 := le_self_pow hQ1Aux (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right hQ1Aux (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have bAux_3 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩
/-- 由线性关系推出幂的上界。 -/
private theorem xLePow_21 {J u v x z : ℝ} (hu : 0 < u) (hvAux : v ≤ u ^ 4) (hJA : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have hPowEq_10 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ hPowEq_10).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ hPowEq_10, mul_comm J]
    exact mul_le_mul_of_nonneg_right hvAux hJA
  exact ⟨hx, by linarith, h1⟩
/-- 由线性关系推出幂的上界。 -/
private theorem xLePow_24 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (hPowLeZ : 8 * x * u ^ 4 ≤ z) (hzWCore : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have hz0Aux : 0 ≤ z := le_trans (by positivity) hPowLeZ
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg hz0Aux h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出该结论。 -/
theorem depthSize_2 : ArithAllDegreesFormCond_19 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, hNLeQ, hV, hUt⟩ := hP.hLe_4
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨hJA, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, mvPowerSeriesPderiv_2, hrUCore⟩ := addBound_236 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, hMulBound_27⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hOneEq_15 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hParEq : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hnuCore : (n : ℝ) ≤ U := by exact_mod_cast hNLeQ.trans mvPowerSeriesPderiv_2
  have hruCore : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUCore
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have ht1Aux : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have coefficientNormAux : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1Aux
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := hOneEq_15.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.WidthExpThry.max5 n * 530 := by
    unfold E.WidthExpThry.max5
    omega
  have extAux_18 : t ^ 4 ≤ J := (pow_le_pow_right₀ ht1Aux hK).trans hKW
  have hMinGt_2 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have httAux : t ≤ t ^ 2 := le_self_pow₀ ht1Aux (by norm_num)
  have conjAux_14 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (hMinGt_2.trans httAux) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := extAux_18
  have hJ0Aux : 0 ≤ J := le_trans (by positivity) conjAux_14
  have hVJ : J ≤ V * J := le_mul_of_one_le_left hJ0Aux (by linarith)
  have hPowEq_152 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have hLogEqPowNonneg : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have hPowEq_193 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [insertRange, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact xLePow_21 hu0 hV4 hJ0Aux le_rfl (by linarith)
    · exact xLePow_21 hu0 hV4 hJ0Aux (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ coefficientNormAux (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := xLePow_24 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact xLePow_21 hu0 hV4 hJ0Aux h1 h2
  · have hcard : (insertRange p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold insertRange
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => LiftData.cardMembership (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ coefficientNormAux (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul hrUCore hp₂
      omega
    have hcardCore : ((insertRange p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have hprodA : 100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) hcardCore (Nat.cast_nonneg _) (by positivity)
    have h6Aux : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have relIndexAux_2 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have addBound_7 : t ≤ t ^ 3 := le_self_pow₀ ht1Aux (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M05594 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
namespace SubmSubgroupEquivCond
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由多项式不等式推出L.ρ的上界。 -/
private theorem lamOneLePowLe (h : L.FieldEqSubmatrixCond) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h9Aux : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h9Aux.trans hρ
/-- 由线性关系推出商的上界。 -/
private theorem lamLeTransLe (h : L.FieldEqSubmatrixCond) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have memComplSingletonIff_5 : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [LiftData.ε, div_div, le_div_iff₀ (by positivity)]
  linarith
/-- 清分母后证明乘积的上界。 -/
private theorem mulBoundAux_154 (h : L.FieldEqSubmatrixCond) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithAllDegreesFormLe.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.arithAllDegreesFormLe.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have hLogEqMulPos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := lamOneLePowLe h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h9Aux : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuousAux_22 : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have hNLeT_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.hValueNonneg_3
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [LiftData.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [LiftData.ε]; positivity
        gcongr
end SubmSubgroupEquivCond
open SubmSubgroupEquivCond in
/-- 清分母后证明HeightTransferCond_5。 -/
theorem repLoc : HeightTransferCond_5 := by
  intro parAux_21 fderivAux_19 typCond_2 lamAux_85 A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk xEqZero hD
    rep evalEqZero_3 loc off shiftGt_2 card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with hCEqAdd
  have two := lamOneLePowLe h
  have cpos : 0 < c := by rw [hCEqAdd]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.IsFinGenerated (k⁻¹ • y) := xEqZero.smul k⁻¹
  obtain ⟨y₃, f₃, hCposAux, D₃, d₃⟩ :=
    A.suppLeDist (f1.inlLeDist c) (L2F.lowEqLeft (k⁻¹ • y) c) 1
  have lab : BinFm.IntStep y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, hCEqAdd, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at hCposAux
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.natAbsEqMul2 k⁻¹ 0 y
    rw [L2F.natAbsEqX] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.valStrictBd g, TransIsLtOne.mapTopBot lab g, ?_⟩, ?_⟩
  · change A.D (A.toGsGeo.actFil g y₃) ≤ D
    rw [A.actAbsEq g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).truncate c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.negLeNegMonoLe f1 c
      _ ≤ D := hD1
  refine (parAux_21 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.arithmeticOrder.1
  have hπ' : L.π ≤ 1 / 1000 := h.arithmeticOrder.2.1
  have m1 := (lamAux_85 L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have algMap6 : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [algMap6] at m1
  have addBound : L.S.MatrixCondZModCond P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := typCond_2 L.S P w E hP m1.1 hE.1
    have intermediateFieldIff : 0 ≤ valLtOne L.S a 0 := Real.sqrt_nonneg _
    have hPowEqBy_182 : valLtOne L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have mul16 : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.hValueNonneg_3
      calc valLtOne L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ intermediateFieldIff (fderivAux_19 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt mul16]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have hDistEqBy_25 : dist ((L.S.mvPEqEval w a P E).truncate c) (L.S.mvPEqEval w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := mulBoundAux_154 h hPowEqBy_182
      rwa [hCEqAdd, NNReal.coe_natCast]
    have d1 : dist (A.reduceFil P y₃) (A.reduceFil P ((k⁻¹ • y).truncate c)) ≤ 2 := by
      refine ((A.distBd3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.reduceFil P ((k⁻¹ • y).truncate c)) ((L.S.mvPEqEval w a P E).truncate c) ≤ e := by
      rw [A.res10]
      refine ((L2F.lipschitzGtLam c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.reduceFil P y₃) (A.reduceFil P ((k⁻¹ • y).truncate c)) (L.S.mvPEqEval w a P E),
      dist_triangle (A.reduceFil P ((k⁻¹ • y).truncate c)) ((L.S.mvPEqEval w a P E).truncate c) (L.S.mvPEqEval w a P E)]
  have zMod_4 := (lamAux_85 L.S P Z w a y₃ _ _ hP addBound).opTgt y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := evalEqZero_3 P hP
  have hboundaryEq := (lamAux_85 L.S P Z w a y₃ _ _ hP zMod_4).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    shiftGt_2 (by linarith)
  have hAddEqBy_79 : 0 ≤ L.S.binBd (L.π + L.π + 100 * L.π) := by
    unfold SubRead.binBd; positivity
  have hAddEq_184 := h.arithmeticOrder.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have hCardEqSqrt : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.binBd (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.binBd (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := lamLeTransLe h
  refine (lamAux_85 L.S P Z' w' a (g • y₃) _ _ hP hboundaryEq).opTgt (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
namespace BaseLiftCond
variable {A : SmMask} {n : ℕ}
/-- 由LiftData.ε推出L.ε非负。 -/
theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity
/-- 由hJA推出L.h非负。 -/
theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.h := by
  have hJA : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftData.h
  positivity
/-- 由positivity推出L.μ₁非负。 -/
theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1
/-- 由SubRead.SmBd推出S.SmBd。 -/
theorem unfoldMulLeMulOfNonnegRight (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SmBd Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SmBd Z w a y e' p' m' := by
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHt8 => ⟨(hq P hP logHt8).1, fun E hE => ((hq P hP logHt8).2 E ?_).trans he⟩⟩
  unfold ZModCond at *
  exact ⟨hE.1, hE.2.trans hp⟩
/-- 由hZImpl推出L.Lift。 -/
theorem mono {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14.trans hD⟩, unfoldMulLeMulOfNonnegRight _ hr (mul_le_mul_of_nonneg_right hc' (valueNonneg_78 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (valueNonneg_10 hL))⟩
/-- 改写后证明L.Lift。 -/
theorem aevalIff (hp : TypCond_2) (L : LiftData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (hw : ∀ P, MatrixCond_2 P w) :
    L.Lift z w 0 0 0 := by
  classical
  intro Z _
  refine ⟨0, ⟨SmMask.IsFinGenerated.aevalIff, BinFm.IntStep.mono ResGeo.ExpectConst.ceilNonpos (Nat.zero_le _),
    by simp [A.depEqOne]⟩, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond
  refine ⟨∅, by simp, fun P hP _ => ⟨hw P, fun E hE => ?_⟩⟩
  have hptAux := ((hp L.S P w E hP (hw P) hE.1).metric 0 0).2.1
  have h0 : valLtOne L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [valLtOne, sections]
  rw [h0, iffEqZeroDist] at hptAux
  have hred : A.reduceFil P 0 = 0 := iffEqZeroDist.1 (by rw [SmMask.res3]; exact iffEqZeroDist.2 rfl)
  rw [hptAux, hred, dist_self]
  simp
/-- 改写后证明L.Lift。 -/
theorem mvPIffEval (hp : TypCond_2) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {τ : Type} [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ha : ∀ q, q.1 ∉ Set.range f → a q = 0) :
    L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c := by
  classical
  intro Z hZImpl
  obtain ⟨y, hy, hr⟩ := h Z hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHt8 => ⟨(hq P hP logHt8).1.comp f hf, fun E hE => ?_⟩⟩
  rw [← ((hp L.S P w E hP (hq P hP logHt8).1 hE.1).sub f a _ hf (fun _ _ => rfl) ha).2]
  exact (hq P hP logHt8).2 E hE
/-- 逐点验证L.Lift。 -/
theorem lift4 (hm : SubmDecCond) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hZImpl : LocMes (Z' ∘ f) z 0 := by
    have := Arithmetic.E.arithElimInr.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  have off : saMvP (submAux_21 1 (Z' ∘ f)) (eNNRealId (fun v => v ∘ f) Z') 0 := by
    change ResGeo.eventProb (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [ResGeo.eventProb]
  have shiftGt_2 : TopBotCond (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP logHt8)).carry Z' _ w' 1 0 (fun α => hZImpl.1 α) off shiftGt_2
/-- 由多项式不等式推出L.Lift。 -/
theorem liftGtSingle (hf : SubmSubgroupEquivCond) (hb : SubmFamCond) {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hZImpl
  obtain ⟨y, R, ⟨xEqZero, -, hy⟩, hr⟩ := hB j Z hZImpl
  have hπ : 0 < L.π := hL.arithmeticOrder.1
  have hfam : L.S.GradedFam Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.arithmeticOrder.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hZImpl).1 L.S (fun _ => hz) P hP
    unfold ZModCond at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.SmBd Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [valueNonneg_58 hL]
  have off : saMvP (submAux_21 1 (eNNRealId id Z)) Z L.π := by
    change ResGeo.eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [ResGeo.eventProb] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.arithAllDegreesFormLe.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos xEqZero hD hrep hfam
    (fun α => hZImpl.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.arithmeticOrder.2.2.2.2.1) hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [valueNonneg_10 hL]
end BaseLiftCond
/-- 由hp推出该结论。 -/
theorem aevalIffMono : HeightTransferCond_21 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BaseLiftCond.liftGtSingle hf hb hL z hz hB j, fun z w =>
    ⟨BaseLiftCond.aevalIff hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BaseLiftCond.mono hL h hD hc, fun f hf ha => BaseLiftCond.mvPIffEval hp h f hf ha,
        fun f z' w' hf hz hw => BaseLiftCond.lift4 hm h f z' w' hf hz hw⟩⟩⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits
variable {n : ℕ} {σ : Type}
/-- 用外延性验证和式恒等式。 -/
private theorem sumEqSub_4 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
/-- 改写后证明和式恒等式。 -/
private theorem sumEqSub_3 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (cardIffValuationEq o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sumEqSub_4 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cardIffValuationEq]
  split_ifs <;> simp
/-- 由整数约束推出subMemL恒等式。 -/
private theorem subMembershipEq_32 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    subMemL (fun j : Fin n => cardIffValuationEq o (α, j)) l = if l < o α then 1 else 0 := by
  rw [subMemL, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [cardIffValuationEq]; split_ifs <;> rfl,
    sumEqSub_4 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
/-- 整理多项式得eNNRealLeMetric恒等式。 -/
private theorem mulEq_698 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun j : Fin n => cardIffValuationEq o (α, j)) = o α * κ := by
  rw [Ultralimits.eNNRealLeMetric, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sumEqSub_3 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]
/-- 由整数约束推出sections恒等式。 -/
private theorem minEq_9 [Fintype σ] [DecidableEq σ] {A : SmMask} (S : SubRead A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    sections S (fun q => (cardIffValuationEq o q : ℝ)) (fun q => (cardIffValuationEq o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [sections, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (cardIffValuationEq o (α, i) : ℝ) * cardEqT σ n S.κ (α, i) (β, j) * cardIffValuationEq o' (β, j) =
        (cardIffValuationEq o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [cardEqT, Ne.symm hβ]) (by simp),
      ← sumEqSub_3 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cardEqT, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i,
    sumEqSub_3 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]
/-- 由整数约束推出TypCondCond_7。 -/
theorem mvPolyHo : TypCondCond_7 := by
  intro A n S σ _ _ o ho
  have mvPA := S.hValueNonneg_3
  refine ⟨?_, ?_, fun α l => subMembershipEq_32 o (ho α) l, fun o' ho' => minEq_9 S ho ho', ?_⟩
  · simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [minEq_9 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (cardIffValuationEq o (α, i) : ℝ)).symm,
      sumEqSub_3 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [subMembershipEq_32 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [mulEq_698 o (ho _), univFilter_9, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M30180 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
section
noncomputable section
namespace Arithmetic.One
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
namespace ArithRelativeFormCond_3
section Algebra
variable {γ ι S : Type} [CommRing S]
end Algebra
section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
/-- 取supportAux_2为Σ i : Fin r, (ρ i).support。 -/
abbrev supportAux_2 := Σ i : Fin r, (ρ i).support
/-- 取mat74为(ρ k.1).coeff k.2。 -/
def mat74 (k : supportAux_2 ρ) : ℚ := (ρ k.1).coeff k.2
end Locus
section Growth
/-- 由lt_two_pow_self推出幂的上界。 -/
lemma yLeTower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)
/-- 由two_pos推出幂的上界。 -/
lemma monotoneTower {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 改写后证明幂恒等式。 -/
lemma towerEq_2 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]
/-- 由多项式不等式推出和式的上界。 -/
lemma towerEq {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [towerEq_2]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith
/-- 改写后证明乘积的上界。 -/
lemma mulLePow_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [towerEq_2]
  exact Nat.mul_le_mul hx hy
/-- 逐步推得幂的上界。 -/
lemma powBoundAux_198 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]
/-- 由整数约束推出幂的上界。 -/
lemma powBd61 (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := towerEq le_rfl (one L)
  have algMap152 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := powBoundAux_198 hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (yLeTower K).trans (monotoneTower (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := mulLePow_14 hK algMap152
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (monotoneTower (by omega))
  have hg := (towerEq h1 h2).trans (monotoneTower (p := L + 1 + K + 1 + 1) (q := L + K + l + 3)
      (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (monotoneTower (by omega))
  have hagCore := towerEq ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (yLeTower 2).trans (monotoneTower (by omega))
  exact towerEq hagCore htwo
/-- 由整数约束推出幂的上界。 -/
lemma powLeSize (hcastAux : MonotoneCondCond) (l g Z : ℕ) (hZImpl : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (arithAux (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((hcastAux _).2.1 _ g).trans (powBoundAux_198 hZImpl ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega
/-- 由多项式不等式推出该结论。 -/
lemma logBound_6 (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ arithOne_2 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : arithOne_2 K k L = 10 ^ 12 * P := by rw [arithOne_2, hP]; ring
  rw [hN]
  norm_num
  omega
/-- 由多项式不等式推出幂的上界。 -/
lemma powBoundAux_137 (K k L : ℕ) (hKStrictBound : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 *
      (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have hk2Aux : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤
      100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hKStrictBound) hk2Aux) hy
  have finsuppSingle_53 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith
end Growth
section MvPowerSeriesCond
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)
end MvPowerSeriesCond
end ArithRelativeFormCond_3
end Arithmetic.One
end
end
end

/- P.M49986 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm Module Height
/-- 逐点验证对数高度恒等式。 -/
private lemma logHeightEqFinrank (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  have periodPair : (fun k => algebraMap F L (![x, 1] k)) = ![algebraMap F L x, 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (algebraMap F L x) = mulHeight₁ x ^ finrank F L := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← periodPair,
      Arithmetic.RothCore.SubspaceCore.heightEq]
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow]
/-- 清分母后证明ht恒等式。 -/
private lemma algebraMapEq_142 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hSubmLeM : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hdegAux : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (finrank_mul_finrank ℚ F L).symm
  unfold ht
  rw [logHeightEqFinrank, hdegAux]
  field_simp
/-- 由div_nonneg推出ht非负。 -/
private lemma valueNonneg_54 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 化简后证明ht为零。 -/
private lemma valueEqZero_381 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, logHeight₁_zero]
/-- 逐点验证和式恒等式。 -/
private lemma dEq_6 {B : ℕ} : ∀ {n : ℕ} (d d' : Fin n → ℕ), (∀ j, d j < B) →
    (∀ j, d' j < B) →
    ∑ j, d j * B ^ (j : ℕ) = ∑ j, d' j * B ^ (j : ℕ) → d = d'
  | 0, _, _, _, _, _ => funext fun j => j.elim0
  | n + 1, d, d', hd, hd', hs => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hd 0)
    have split : ∀ e : Fin (n + 1) → ℕ, ∑ j, e j * B ^ (j : ℕ) = e 0 + B * ∑ j : Fin n,
        e j.succ * B ^ (j : ℕ) := by
      intro e
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [split, split] at hs
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % B) hs
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0),
          Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hS := Nat.eq_of_mul_eq_mul_left hB (by omega : B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) =
      B * ∑ j : Fin n, d' j.succ * B ^ (j : ℕ))
    have ih := dEq_6 (fun j => d j.succ) (fun j => d' j.succ) (fun j => hd _)
        (fun j => hd' _) hS
    funext j
    exact Fin.cases h0 (fun j => congrFun ih j) j
/-- 由整数约束推出和式的上界。 -/
private lemma sumLtPow {B : ℕ} : ∀ {n : ℕ} (d : Fin n → ℕ), (∀ j, d j < B) → ∑ j,
    d j * B ^ (j : ℕ) < B ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have e1 : ∑ j : Fin n, d j.succ * (B * B ^ (j : ℕ)) = B * ∑ j : Fin n,
        d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1]
    have ih := Nat.mul_le_mul_left B (Nat.succ_le_of_lt
        (sumLtPow (fun j => d j.succ) (fun j => hd _)))
    have := hd 0
    rw [Nat.mul_succ] at ih
    omega
section Substitution
variable {F ι : Type} [Field F] [Fintype ι]
/-- 以求和定义equivFinAux_4。 -/
private def equivFinAux_4 (g : ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, m i * (g + 1) ^ (Fintype.equivFin ι i : ℕ)
/-- 逐点定义suppLeCard。 -/
private def suppLeCard (g : ℕ) : MvPolynomial ι F →ₐ[F] Polynomial F :=
  aeval fun i => Polynomial.X ^ ((g + 1) ^ (Fintype.equivFin ι i : ℕ))
/-- 改写后证明suppLeCard恒等式。 -/
private lemma mvPolyEqPoly_7 (g : ℕ) (m : ι →₀ ℕ) (c : F) :
    suppLeCard g (monomial m c) = Polynomial.C c * Polynomial.X ^ equivFinAux_4 g m := by
  rw [suppLeCard, aeval_monomial, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, equivFinAux_4]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
/-- 改写后证明系数恒等式。 -/
private lemma coeffEqSupport_5 (g : ℕ) (Q : MvPolynomial ι F) (k : ℕ) :
    (suppLeCard g Q).coeff k = ∑ m ∈ Q.support, if k = equivFinAux_4 g m then Q.coeff m else 0 := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [mvPolyEqPoly_7, Polynomial.coeff_C_mul_X_pow]
/-- 化简后证明equivFinAux_4恒等式。 -/
private lemma equivFinEq_4 (g : ℕ) (m : ι →₀ ℕ) :
    equivFinAux_4 g m = ∑ j, m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ) := by
  have := Equiv.sum_comp (Fintype.equivFin ι) fun j =>
      m ((Fintype.equivFin ι).symm j) * (g + 1) ^ (j : ℕ)
  simp only [Equiv.symm_apply_apply] at this
  exact this
/-- 用外延性验证m'恒等式。 -/
private lemma mEq_6 (g : ℕ) {m m' : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) (hm' : ∀ i, m' i ≤ g)
    (h : equivFinAux_4 g m = equivFinAux_4 g m') : m = m' := by
  rw [equivFinEq_4, equivFinEq_4] at h
  have hd := dEq_6 _ _ (fun j => Nat.lt_succ_of_le (hm _))
      (fun j => Nat.lt_succ_of_le (hm' _)) h
  ext i
  simpa using congrFun hd (Fintype.equivFin ι i)
/-- 改写后证明equivFinAux_4的上界。 -/
private lemma equivFinLtCard (g : ℕ) {m : ι →₀ ℕ} (hm : ∀ i, m i ≤ g) :
    equivFinAux_4 g m < (g + 1) ^ Fintype.card ι := by
  rw [equivFinEq_4]
  exact sumLtPow _ fun j => Nat.lt_succ_of_le (hm _)
omit [Fintype ι] in
/-- 由hm推出大小关系。 -/
private lemma logBound_6 {Q : MvPolynomial ι F} {g : ℕ} (hQ : Q.totalDegree ≤ g) :
    ∀ m ∈ Q.support, ∀ i, m i ≤ g :=
  fun _ hm i => (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree Q i).trans hQ)
/-- 改写后证明系数恒等式。 -/
private lemma coeffEq_98 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    {m : ι →₀ ℕ} (hm : m ∈ Q.support) : (suppLeCard g Q).coeff (equivFinAux_4 g m) = Q.coeff m := by
  rw [coeffEqSupport_5, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeA
    rw [ite_eq_right_iff]
    intro h
    exact absurd (mEq_6 g (hQ m' hm') (hQ m hm) h.symm) hNeA
  · intro h
    exact absurd hm h
/-- 分情形证明系数恒等式。 -/
private lemma coeffEqSupport_6 (g : ℕ) {Q : MvPolynomial ι F} (hQ : ∀ m ∈ Q.support, ∀ i, m i ≤ g)
    (k : ℕ) :
    (suppLeCard g Q).coeff k = 0 ∨ ∃ m ∈ Q.support, k = equivFinAux_4 g m ∧ (suppLeCard g Q).coeff k = Q.coeff m := by
  by_cases h : ∃ m ∈ Q.support, k = equivFinAux_4 g m
  · obtain ⟨m, hm, rfl⟩ := h
    exact Or.inr ⟨m, hm, rfl, coeffEq_98 g hQ hm⟩
  · left
    rw [coeffEqSupport_5]
    exact Finset.sum_eq_zero fun m hm => ite_eq_right_iff.mpr fun hk => absurd ⟨m, hm, hk⟩ h
end Substitution
/-- 以求和定义polynomialMvPoly_28。 -/
private def polynomialMvPoly_28 (D : ℕ) : Polynomial (MvPolynomial (Fin (D + 1)) ℤ) :=
  ∑ k : Fin (D + 1), Polynomial.monomial (k : ℕ) (X k)
/-- 用外延性验证系数恒等式。 -/
private lemma coeffEqAdd_2 (D j : ℕ) :
    (polynomialMvPoly_28 D).coeff j = if h : j < D + 1 then X ⟨j, h⟩ else 0 := by
  rw [polynomialMvPoly_28, Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro hkj
      exact absurd (Fin.ext hkj) hk
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
      intro hkj
      have := k.isLt
      omega
/-- 改写后证明BddDegA。 -/
private lemma boundedDegreeMvPoly {σ : Type} {D : ℕ} (hD : 1 ≤ D) (k : σ) :
    BddDegA D (X k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hD, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow
/-- 由整数约束推出PolyDegreeBound。 -/
private lemma polynomialNatDegreeLeIffCoeffEq {D : ℕ} (hD : 1 ≤ D) : PolyDegreeBound D (polynomialMvPoly_28 D) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_, fun j => ?_⟩
  · rw [coeffEqAdd_2]
    split_ifs
    · omega
    · rfl
  · rw [coeffEqAdd_2]
    split_ifs
    · exact boundedDegreeMvPoly hD _
    · exact ⟨by simp, by simp⟩
/-- 由整数约束推出ht的上界。 -/
private lemma logBound_39 {G : ℕ → ℕ} (hR : LangCore.NumberFieldPolyCond G) {D : ℕ} (hD : 1 ≤ D) {L : Type}
    [Field L]
    [NumberField L] (q : Polynomial L) (hq : q ≠ 0) (hdegAux : q.natDegree ≤ D) {x : L}
        (hx : q.IsRoot x) :
    ht x ≤ G D * (1 + ∑ k : Fin (D + 1), ht (q.coeff k)) := by
  refine hR D L (Fin (D + 1)) (fun k => q.coeff k) x (polynomialMvPoly_28 D)
      (polynomialNatDegreeLeIffCoeffEq hD) ?_ ?_
  · refine ⟨q.natDegree, ?_⟩
    rw [coeffEqAdd_2]
    split_ifs
    · rw [aeval_X]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq
    · omega
  · rw [polynomialMvPoly_28, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Fin.sum_univ_eq_sum_range (fun k => q.coeff k * x ^ k),
        ← Polynomial.eval_eq_sum_range' (by omega)]
    exact hx
/-- 逐步推得属于support。 -/
private lemma supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp only [MvPolynomial.mem_support_iff, not_not] at ha
      simp [ha]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Int.natAbs_add_le _ _
/-- 用归纳法证明属于support。 -/
private lemma supportBound_2 {σ α : Type} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ t ∈ s, f t).support, ((∑ t ∈ s, f t).coeff a).natAbs ≤
      ∑ t ∈ s, ∑ a ∈ (f t).support, ((f t).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (supportBound _ _).trans (Nat.add_le_add_left ih _)
/-- 化简后证明esymm。 -/
private lemma esymmHomog (σ : Type) [Fintype σ] (j : ℕ) :
    (esymm σ ℤ j).IsHomogeneous j := by
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  simpa [(Finset.mem_powersetCard.mp hs).2] using
    IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℤ)) (fun _ => 1) fun i _ =>
        isHomogeneous_X ℤ i
/-- 逐步推得BddDegA。 -/
private lemma boundedDegreeMvPoly_16 {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    BddDegA D (esymm σ ℤ j) := by
  classical
  refine ⟨(esymmHomog σ j).totalDegree_le.trans hj, ?_⟩
  rw [esymm_eq_sum_monomial]
  refine (supportBound_2 _ _).trans ?_
  calc _ ≤ ∑ _t ∈ Finset.powersetCard j (Finset.univ : Finset σ), 1 :=
        Finset.sum_le_sum fun t _ => by simp [support_monomial]
    _ = (Fintype.card σ).choose j := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ 2 ^ Fintype.card σ := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hσ
/-- 改写后证明BddDegA。 -/
private lemma boundedDegreeEsymm {σ : Type} [Fintype σ] {D j : ℕ} (hσ : Fintype.card σ ≤ D)
    (hj : j ≤ D) :
    BddDegA D ((-1) ^ j * esymm σ ℤ j) := by
  obtain ⟨h1, h2⟩ := boundedDegreeMvPoly_16 (j := j) hσ hj
  rcases neg_one_pow_eq_or (MvPolynomial σ ℤ) j with h | h <;> rw [h]
  · rw [one_mul]
    exact ⟨h1, h2⟩
  · rw [neg_one_mul]
    exact ⟨by rwa [totalDegree_neg], by simpa [support_neg, coeff_neg] using h2⟩
/-- 改写后证明乘积不等。 -/
private lemma bNeMul {L : Type} [Field L] {c b a x : L} (h1 : 1 = c * b)
    (hx : x = c * a) :
    b ≠ 0 ∧ b * x = a := by
  refine ⟨fun hb => ?_, ?_⟩
  · rw [hb, mul_zero] at h1
    exact one_ne_zero h1
  · rw [hx, ← mul_assoc, mul_comm b c, ← h1, one_mul]
/-- 用反证法证明系数的上界。 -/
private lemma coeffLeAdd_2 {G : ℕ → ℕ} (hR : LangCore.NumberFieldPolyCond G) (hQ : NumberFieldQuotOfSizeCond G) {D : ℕ}
    (hD : 1 ≤ D)
    {F : Type} [Field F] [NumberField F] (p w : Polynomial F) {h : ℝ} (hp : p ≠ 0)
    (hdegAux : p.natDegree ≤ D)
    (hh : ∀ k, ht (p.coeff k) ≤ h) (hwp : w ∣ p) {k₀ : ℕ} (hk₀ : w.coeff k₀ = 1) (k : ℕ) :
    ht (w.coeff k) ≤ G D * (1 + D * (G D * (1 + (D + 1) * h))) := by
  classical
  have : CharZero p.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap F p.SplittingField).injective
  have : FiniteDimensional ℚ p.SplittingField := Module.Finite.trans F p.SplittingField
  have : NumberField p.SplittingField := ⟨⟩
  have h0 : 0 ≤ h := (valueNonneg_54 _).trans (hh 0)
  have mDifferentiableAt : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have hAlgebraMapMvPoly : (0 : ℝ) ≤ G D * (1 + (D + 1) * h) := by positivity
  have hpL : p.map (algebraMap F p.SplittingField) ≠ 0 := Polynomial.map_ne_zero hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hk₀
  have hAlgebraMapEq_73 : w.map (algebraMap F p.SplittingField) ∣ p.map (algebraMap F p.SplittingField) :=
    Polynomial.map_dvd _ hwp
  have hsplit : (w.map (algebraMap F p.SplittingField)).Splits :=
    (Polynomial.SplittingField.splits p).of_dvd hpL hAlgebraMapEq_73
  have oneLeExpExp : ∀ x ∈ (p.map (algebraMap F p.SplittingField)).roots, ht x ≤
      G D * (1 + (D + 1) * h) := by
    intro x hx
    have hAlgebraMapEqBy_2 : (p.map (algebraMap F p.SplittingField)).natDegree ≤ D := by
      rw [Polynomial.natDegree_map]
      exact hdegAux
    refine (logBound_39 hR hD _ hpL hAlgebraMapEqBy_2 ((Polynomial.mem_roots hpL).mp hx)).trans ?_
    gcongr
    calc ∑ k : Fin (D + 1), ht ((p.map (algebraMap F p.SplittingField)).coeff k) ≤ ∑ _k :
          Fin (D + 1), h :=
          Finset.sum_le_sum fun k _ => by
            rw [Polynomial.coeff_map, algebraMapEq_142]
            exact hh k
      _ = (D + 1) * h := by simp
  have algebraMapAux_159 : w.natDegree ≤ D := (Polynomial.natDegree_le_of_dvd hwp hp).trans hdegAux
  by_cases hk : k ≤ w.natDegree
  swap
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), valueEqZero_381]
    positivity
  have hNatDegreeEqBy_4 : k₀ ≤ w.natDegree := by
    by_contra hc
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hk₀
    exact zero_ne_one hk₀
  have hnatCore : (w.map (algebraMap F p.SplittingField)).natDegree = w.natDegree :=
      Polynomial.natDegree_map _
  have hcard : (w.map (algebraMap F p.SplittingField)).roots.card =
      (w.map (algebraMap F p.SplittingField)).natDegree := hsplit.natDegree_eq_card_roots.symm
  set l := (w.map (algebraMap F p.SplittingField)).roots.toList with hl
  have hvAux : Finset.univ.val.map l.get = (w.map (algebraMap F p.SplittingField)).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : l.length = w.natDegree := by
    rw [hl, Multiset.length_toList, hcard, hnatCore]
  have hcoeff : ∀ j ≤ w.natDegree, algebraMap F p.SplittingField (w.coeff j) =
      (w.map (algebraMap F p.SplittingField)).leadingCoeff *
        aeval l.get ((-1) ^ (w.natDegree - j) * esymm (Fin l.length) ℤ (w.natDegree - j)) := by
    intro j hj
    rw [← Polynomial.coeff_map, Polynomial.coeff_eq_esymm_roots_of_card hcard (by rwa [hnatCore]), hnatCore,
        map_mul,
      map_pow, map_neg, map_one, aeval_esymm_eq_multiset_esymm, hvAux, mul_assoc]
  have hσ : Fintype.card (Fin l.length) ≤ D := by
    rw [Fintype.card_fin, hlen]
    exact algebraMapAux_159
  have hquot : QuotOfSizeCore D l.get (algebraMap F p.SplittingField (w.coeff k)) := by
    have h1 := hcoeff k₀ hNatDegreeEqBy_4
    rw [hk₀, map_one] at h1
    refine ⟨(-1) ^ (w.natDegree - k) * esymm (Fin l.length) ℤ (w.natDegree - k),
      (-1) ^ (w.natDegree - k₀) * esymm (Fin l.length) ℤ (w.natDegree - k₀),
      boundedDegreeEsymm hσ (by omega), boundedDegreeEsymm hσ (by omega), ?_, ?_⟩
    · exact (bNeMul h1 (hcoeff k hk)).1
    · exact (bNeMul h1 (hcoeff k hk)).2
  have hsum : ∑ i, ht (l.get i) ≤ D * (G D * (1 + (D + 1) * h)) := by
    calc ∑ i, ht (l.get i) ≤ ∑ _i : Fin l.length, (G D * (1 + (D + 1) * h) : ℝ) :=
          Finset.sum_le_sum fun i _ => oneLeExpExp _
              (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpL hAlgebraMapEq_73)
            (Multiset.mem_toList.mp (List.get_mem _ _)))
      _ = l.length * (G D * (1 + (D + 1) * h)) := by simp
      _ ≤ D * (G D * (1 + (D + 1) * h)) := by
          gcongr
          rw [hlen]
          exact_mod_cast algebraMapAux_159
  rw [← algebraMapEq_142 F p.SplittingField]
  refine (hQ D p.SplittingField (Fin l.length) l.get _ hquot).trans ?_
  gcongr
/-- 用归纳法证明乘积的上界。 -/
private lemma addBound_249 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') {g D : ℕ} (hD : D ≤ arithAux a g) :
    G D * (1 + D * (D + 1) * G D) ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, h9Aux⟩ := hs
  have hidAux : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hcastAux b)
  have hiterCore : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (hidAux _)
  have hDy : D ≤ G (G g) := hD.trans ((hcastAux g).trans (hidAux _))
  have mDifferentiableAt : G D ≤ G (G g) := hmono (hD.trans (hcastAux g))
  have aevalEqEvalEval : G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) ≤ (G (G g) + 2) ^ 4 := by
    have : (G (G g) + 2) ^ 4 = G (G g) * (1 + G (G g) * (G (G g) + 1) * G (G g)) +
        (7 * G (G g) ^ 3 + 24 * G (G g) ^ 2 + 31 * G (G g) + 16) := by ring
    rw [this]
    exact Nat.le_add_right _ _
  have hfy : (G (G g) + 2) ^ 4 ≤ arithAux a (G (G g)) := by
    unfold arithAux
    calc (G (G g) + 2) ^ 4 ≤ (a + G (G g) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + G (G g) + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (show 2 ≤ a + 10 by omega) 2))
  calc G D * (1 + D * (D + 1) * G D) ≤ G (G g) *
        (1 + G (G g) * (G (G g) + 1) * G (G g)) := by gcongr
    _ ≤ G (G (G g)) := aevalEqEvalEval.trans (hfy.trans (hcastAux _))
    _ = G^[3] g := rfl
    _ ≤ G^[9] g := by
        rw [show 9 = 6 + 3 from rfl, Function.iterate_add_apply]
        exact hiterCore 6 _
    _ ≤ G' g := h9Aux g
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addBound_233 {a : ℕ} {G G' : ℕ → ℕ} (hs : MatIsSymmCases a G G') {g D : ℕ}
    (hD : D ≤ arithAux a g) {h : ℝ}
    (hh : 0 ≤ h) : (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤ G' g * (1 + h) := by
  have hn : ((G D * (1 + D * (D + 1) * G D) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast addBound_249 hs hD
  push_cast at hn
  have hG : (0 : ℝ) ≤ G D := Nat.cast_nonneg _
  have hDr : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc (G D : ℝ) * (1 + D * (G D * (1 + (D + 1) * h))) ≤
        (G D : ℝ) * (1 + D * (D + 1) * G D) * (1 + h) := by
        nlinarith [mul_nonneg hG hh, sq_nonneg ((D : ℝ) * G D)]
    _ ≤ G' g * (1 + h) := mul_le_mul_of_nonneg_right hn (by linarith)
/-- 由多项式不等式推出幂的上界。 -/
private lemma powBoundAux_428 (a g : ℕ) : (g + 1) ^ (2 * a + 1) ≤ arithAux a g := by
  unfold arithAux
  calc (g + 1) ^ (2 * a + 1) ≤ (a + g + 2) ^ (2 * a + 1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)
/-- 用反证法证明LangCond_5。 -/
theorem langCond_2 : LangCond_5 := by
  intro a G G' hstepA hR hQ g F ι _ _ _ P W h hι hP hdegAux hcoefCore hWP honeA α
  classical
  obtain ⟨α₀, hα₀⟩ := honeA
  have hD : 1 ≤ (g + 1) ^ (2 * a + 1) := Nat.one_le_pow _ _ (Nat.succ_pos g)
  have hPolyGtAlgebraMap : W ≠ 0 := by
    rintro rfl
    simp at hα₀
  have hNatDegreeEq : W.totalDegree ≤ g := by
    obtain ⟨V, hV⟩ := hWP
    have hV0 : V ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hV
      exact hP hV
    rw [hV, totalDegree_mul_of_isDomain hPolyGtAlgebraMap hV0] at hdegAux
    omega
  have hPb := logBound_6 hdegAux
  have hsizeAux_2 := logBound_6 hNatDegreeEq
  have hexpAux : ∀ m : ι →₀ ℕ, (∀ i, m i ≤ g) → equivFinAux_4 g m < (g + 1) ^ (2 * a + 1) := fun m hm =>
    (equivFinLtCard g hm).trans_le (Nat.pow_le_pow_right (Nat.succ_pos g) hι)
  have hp : suppLeCard (F := F) g P ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ∈ P.support := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.ext _ _ fun m => by simpa using hc m)
    intro h0
    have := coeffEq_98 g hPb hm
    rw [h0, Polynomial.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm) this.symm
  have hpdeg : (suppLeCard (F := F) g P).natDegree ≤ (g + 1) ^ (2 * a + 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases coeffEqSupport_6 g hPb N with h0 | ⟨m, hm, rfl, _⟩
    · exact h0
    · exact absurd hN (not_lt.mpr (hexpAux m (hPb m hm)).le)
  have listHeightLog : 0 ≤ h := (valueNonneg_54 _).trans (hcoefCore 0)
  have hph : ∀ k, ht ((suppLeCard (F := F) g P).coeff k) ≤ h := fun k => by
    rcases coeffEqSupport_6 g hPb k with h0 | ⟨m, _, _, he⟩
    · rw [h0, valueEqZero_381]
      exact listHeightLog
    · rw [he]
      exact hcoefCore m
  have hSupportEqMvPoly : α₀ ∈ W.support := MvPolynomial.mem_support_iff.mpr (by rw [hα₀]; exact one_ne_zero)
  have hk₀ : (suppLeCard (F := F) g W).coeff (equivFinAux_4 g α₀) = 1 := by
    rw [coeffEq_98 g hsizeAux_2 hSupportEqMvPoly, hα₀]
  have key := coeffLeAdd_2 hR hQ hD _ _ hp hpdeg hph (map_dvd (suppLeCard g) hWP) hk₀
  have hnum := addBound_233 hstepA (powBoundAux_428 a g) listHeightLog
  by_cases hα : α ∈ W.support
  · rw [← coeffEq_98 g hsizeAux_2 hα]
    exact (key _).trans (by exact_mod_cast hnum)
  · rw [MvPolynomial.notMem_support_iff.mp hα, valueEqZero_381]
    positivity
end Arithmetic.V.SubIffFam
end
end
end

/- P.M97570 -/
/- 研究高阶导数及代换下的消失阶。 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP Polynomial Arithmetic.V Arithmetic.V.UniformlyEncardCond
open APF.ResGeo (PFC)
/-- 组合各分量定义inlAux_32。 -/
private def inlAux_32 {σ ι ψ : Type} (n : ℕ) (v : inrE fun _ : σ => n) : inrE fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩
/-- 组合各分量定义inrInl_15。 -/
private def inrInl_15 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : inrE fun _ : ζ => n) :
    inrE fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩
/-- 组合各分量定义mvPolyAux_55。 -/
private def mvPolyAux_55 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : psIdl (PFC p) fun _ : ζ => n) : psIdl (PFC p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (inrInl_15 n f) R
/-- 由aeval_rename推出ev恒等式。 -/
private theorem mvPolyEq_32 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (z : Pt p κ S) (g : inrE (fun _ : ι => n) → inrE fun _ : κ => n)
    (Q : psIdl (PFC p) fun _ : ι => n) :
    ev (PFC p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _
/-- 改写后证明ev恒等式。 -/
private theorem arithEq_2 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : psIdl (PFC p) fun _ : ζ => n) :
    ev (PFC p) _ (Arithmetic.LeadInlCarrier.elimAux_46 x Z β) (mvPolyAux_55 p hn f R) = mvPolyIteratedPreimage (β f) R (Z f) := by
  rw [mvPolyAux_55, map_mul, map_pow, mvPolyEq_32]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl
/-- 由mvPolyEq_32推出ev恒等式。 -/
private theorem arithEqInl {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (x : Pt p (σ ⊕ ι) S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S)
    (Q : psIdl (PFC p) fun _ : σ => n) :
    ev (PFC p) _ (Arithmetic.LeadInlCarrier.elimAux_46 x Z β) (MvPolynomial.rename (inlAux_32 n) Q) =
      ev (PFC p) _ (fun l => x (.inl l)) Q :=
  mvPolyEq_32 _ _ _
/-- 用反证法证明所需的q存在。 -/
private theorem wittVectorAlgebraMap_3 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.CharZeroMvPolyCond_2 I)
    (hτ : MvPolyAevalCond_6 E τ) (hℬ : ElimInrH 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : psIdl K fun _ : ζ => n), (∀ i, (expBd ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ smDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (expBd ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ submAux_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c) {m : ℕ}
    (A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ smDep p _ _ 1 k) (hh : MvPolynomial σ (PFC p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalOver c' x Θ 𝒜.W = 0 →
      (∀ f i, evalAt c' x 𝒜.D * Z f i = evalOver c' x Θ (𝒜.z f i)) →
      (∀ f, evalAt c' x 𝒜.D * β f = evalOver c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PFC p) Ω] (x : Pt p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (PFC p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (evalAt (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) (β : WittVector p Ω),
      (∀ w, evalAt (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D * subringAux_16 w =
        evalOver (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x 0 (ℬ.z f w)) →
      evalAt (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D * β =
        evalOver (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ smDep p (fun _ : Base 𝒜.W.natDegree M ζ => n) (PFC p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = mvPolyIteratedPreimage β P subringAux_16) ∧
      ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PFC p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (PFC p) Ω) (c g) with hc'
  have hunit : IsUnit (evalAt c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := evalAt c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = evalAt (cc ∘ c') (cc ∘ x') := derivationEq_2 cc c' x'
  have hc0 : AevalCond_2 I (cc ∘ c') :=
    mvPolyAeval_2 (cc.comp (WittVector.map (algebraMap (ResGeo.PFC p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hRatFuncEq_2 : evalAt (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncEq_2 h.1 h.2
  obtain ⟨carrierAux_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegAux : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierAux_13 (finCongr hdegAux.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegAux) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegAux.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResGeo.PFC p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evalNeZero_11 p (ResGeo.PFC p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefCore, hexpAux⟩ := minpolyNe (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (expBd ε i).coeff 0 ≠ 0 := expBoundNeZero p ε hε0 hInjectiveEqBy_3
  have hDx : (evalAt c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set Dv := hValEqOne.unit with hDv
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValEqOne.unit_spec
  have oneLeExpExp : ∀ i, evalOver c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalOver, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgebraicIndependentGt : ∀ j f w,
      χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalOver c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hTrueEq : ∀ j f, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalOver c' x' (Θ j) (𝒜.β f) :=
    fun j f => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hDx (oneLeExpExp j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hAlgebraicIndependentGt j f w) (fun f => hTrueEq j f)
  choose qjCore hqjCore hSumMemRange_4 using H2
  have hSubringEq_10 : ∀ (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, evalAt c' x ℬ.D * subringAux_16 w =
      evalOver c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringAux_16 (.inl j) := by
    intro subringAux_16 f insertOnePoint j
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, -, -, -⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [hW] at hSubring_5
    exact (hcoefCore j j.2).trans (hSubring_5 j).symm
  have hTU : ∀ (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, evalAt c' x ℬ.D * subringAux_16 w =
      evalOver c' x 0 (ℬ.z f w)) → cc (∑ i, expBd ε i ^ E) * cc (subringAux_16 (.inr (.inr ()))) = 1 := by
    intro subringAux_16 f insertOnePoint
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨-, -, -, hArithActionEq⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hSubringEq_10 subringAux_16 f insertOnePoint), hArithActionEq, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨AddSubgroupCond, hIsUnitEq⟩ := hunit
  have hWittVectorEq_12 : ∀ w, evalAt c' x ℬ.D * ((↑AddSubgroupCond⁻¹ : WittVector p Ω) * evalOver c' x 0 (ℬ.z f₀ w)) =
      evalOver c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hIsUnitEq, Units.mul_inv_cancel_left]
  have hsWCore : cc (∑ i, expBd ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hWittVectorEq_12
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hExpBoundEq_2 : cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjCore j i, ?_, ?_⟩
  · intro i f subringAux_16 β insertOnePoint hβ
    obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, hSubring_3, hSubring_4, -⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [hW] at hSubring_5 hSubring_3 hSubring_4
    set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
    have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with evalAux_36
    have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
      have := hWittVector_20 β hβ
      rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hEvalEq_9 : ∀ j, (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', evalAux_36, Option.elim]
        calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : psIdl (PFC p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (elimInr_17 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
      with hR'
    have hSubmDepEqBy_2 : R' ∈ smDep p _ (PFC p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mulDep (mvPolyMembership_13 p _ (hR i f)) (mvPolyMembership_6 p _ hn none)
    have hy : ∀ j, qjCore j i = β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (PFC p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (PFC p) (fun _ : ζ => n) (fun w => (↑Dv⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hqjCore j i f, mvPolyIteratedPreimage, hEvalEq_9 j, e1, mul_pow]
      ring
    have hPowEqSubring : ∀ j w, ε j ^ M * Z' j w = ∑ l, subringAux_16 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact powEqSum_2 wittVector_121 (ε j) _ _ _
          (hexpAux M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
      | some w =>
        exact powEqSum_2 Dv (ε j) _ _ _
          (hexpAux M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
    have key := tr p (PFC p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω subringAux_16 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hSubringEq_10 subringAux_16 f insertOnePoint ⟨j, hj⟩⟩) hPowEqSubring hSubmDepEqBy_2
    obtain ⟨P₁, hP₁, hFamEq⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mulDep (mvPolyMembership_6 p (PFC p) hn (.inr (.inr ()) : Base 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (PFC p) (fun _ : Base 𝒜.W.natDegree M ζ => n) subringAux_16
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (subringAux_16 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (subringAux_16 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU subringAux_16 f insertOnePoint)]
        rfl
      rw [mvPolyIteratedPreimage, map_mul, map_pow, hX, ht]
      erw [hFamEq]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * qjCore j i := hSumMemRange_4
    symm
    calc ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjCore j i)
        = (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * qjCore j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hExpBoundEq_2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsWCore), one_mul]
/-- 改写后证明SubfieldMvPolyCond。 -/
private theorem impCastLe_2 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n) (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.CharZeroMvPolyCond_2 I)
    (hτ : MvPolyAevalCond_6 E τ) (hℬ : ElimInrH 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : psIdl K fun _ : ζ => n), (∀ i, (expBd ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ smDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (expBd ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ submAux_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c)
    (imp : SubfieldMvPolyCond 𝒜 p n k e c) : SubfieldMvPolyCond ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, supportCoeff_37, H⟩ := imp
  have hA : ∀ i, A i ∈ smDep p _ (PFC p) 1 ((kt : ℕ) : ℝ) := fun i =>
    depIffSupp.2 fun a ha => (depIffSupp.1 (supportCoeff_37 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases Arithmetic.LeadInlCarrier.wittVectorNeDerivation ℬ hℬ.trivial p n hn c with
    hzeroA | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hFacE, dependsOnAux_13, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hzeroA S x) hD
  obtain ⟨q₀, hq₀, hInfinitePlaceEqLog⟩ :=
    wittVectorAlgebraMap_3 hn hM etaleLam hτ hℬ tr hc A R (fun i f => (supportCoeff_37 i).2 f) hh H Ω x₀ hinj hFacE
  choose P hP realAux_31 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (dependsOnAux_13 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    depIffSupp.2 fun a ha => (depIffSupp.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZImpl hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZImpl hβ
  refine ⟨fun i => mvPolyIteratedPreimage (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (mvPolyAux_55 p hn f₀ (P i f₀) - mvPolyAux_55 p hn f (P i f))
      (by rw [map_sub, arithEq_2, arithEq_2, ← realAux_31, ← realAux_31, sub_self])
    rwa [map_sub, arithEq_2, arithEq_2, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (inlAux_32 n) (grpOver p _ _ hh) -
        ∑ i, MvPolynomial.rename (inlAux_32 n) (A i) * mvPolyAux_55 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, arithEqInl, arithEq_2, ← realAux_31]; rw [hInfinitePlaceEqLog, sub_self])
    simpa only [map_sub, map_sum, map_mul, arithEqInl, arithEq_2, sub_eq_zero] using this
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 由整数约束推出和式的上界。 -/
private theorem MonotoneCond.addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold arithAux at h2
  omega
/-- 由多项式不等式推出乘积的上界。 -/
private theorem MonotoneCond.addBound_125 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))
/-- 改写后证明Monotone。 -/
private theorem MonotoneCond.monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.addBound_4 _)
/-- 由整数约束推出和式的上界。 -/
private theorem MatIsSymmCases.logBd15 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have e3A : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.monotoneGtPow b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.addBound_4 b))
  have hy : G b + 2 ≤ G (G b) := hG.addBound_4 _
  have hb : b + 2 ≤ G b := hG.addBound_4 b
  have hd := hG.addBound_125 (G (G b))
  have := h.2 b
  omega
/-- 由整数约束推出ArithCond_29。 -/
theorem hstepLogBound : ArithCond_29 := by
  intro a G G' hstepA htrAux N M n k hna hn
  obtain ⟨E, k₀, naturalAux_42, hE, tr⟩ := htrAux N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hstepA.logBd15 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at naturalAux_42
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c e hc imp
  subst hN
  refine impCastLe_2 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM etaleLam hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hcoefCore hexpAux hR
  have key := tr p K η ζ' Ω x ε Z b R hw hcoefCore hexpAux hR
  convert key using 2 with i
  rw [coeffEq_4, pow_mul]
end Arithmetic.V.SubIffFam
end
end
