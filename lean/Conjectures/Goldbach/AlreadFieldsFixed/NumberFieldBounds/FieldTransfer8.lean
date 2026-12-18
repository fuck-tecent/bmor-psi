import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 -/

/- P.M37565 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH dep3)
open Arithmetic.G (InrD mat2)

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem depGtInr (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injectiveAux_2 h), fun β β' => ?_⟩
  change zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)) ≠ _
  exact hR.hDepNeInr β β' _

omit [DecidableEq ι] in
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
/-- 分情况证明条件 DepCondCond_8。 -/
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
  have subringAux_507 : K.ssrMvP R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (APF.RMA.box R.y₀ (R.Θ ω))
      (K.erA 60 + K.erA 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.depAux_9 (R.depAux_16 ω) h2
  have hTopGtDep : K.ssrMvP R.Z (matrixAux_31 top bot (fun _ => (0 : A.psIdl)) (K.mvPIffEval _)) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω)
      (APF.RMA.box R.y₀ (R.Θ ω)) (K.erA 60 + K.erA 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.mvPDvdEval top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 subringAux_507
  have hpullImpl := (mulLeAdd.mvPDvdEval top bot (fun β => z (G.InrD.submatId β)) hsep).2.2 hSubalgebraMemArith fun _ => 0
  have hoff' : saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := liouvilleAux_2 K hK R.Z (matrixAux_31 top bot (fun _ => (0 : A.psIdl)) (K.mvPIffEval (toLexA K dep)))
  have sm2 := L₀.carry R.Z (dep11 K dep τ z) _ g _ _ _ 99 1 _ hloc hoff' hpullImpl hTopGtDep
  have algebraMapEqSingle : K.ssrMvP R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ + depAux_19 K dep τ ω) (g • (APF.RMA.box R.y₀ (R.Θ ω)))
      (K.erA 60 + K.erA 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.mvPDvdEval top bot _ _ _ _ _ _ hsep fun β => ?_).1 sm2
    by_cases h : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => subMemL f l) (depEq_29 hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, RealDep.val]
  have evalEqZero_3 : K.S.FamA R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep) R.hElimGt hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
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

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)
open Arithmetic.G (InrD mat2)

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

set_option maxRecDepth 4096 in
/-- 逐步推得对数的比较关系。 -/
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
  have maxNonneg_9 := hN.logDetEqMax.1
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
  -- 用 a 代表上式，随后只需处理这个新变量。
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
private theorem depGtInr_2 (hR : RangeInclusionDepDepData K dep τ) :
    SmLiftH (fun β : InrD dep => algMap K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexA K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injectiveAux_2 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injectiveAux_2
    (show algMap K dep τ (β, false) = algMap K dep τ (β', true) from h))).2

/-- 逐步推得指数函数的比较关系。 -/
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
  have maxNonneg_9 := hN.logDetEqMax.1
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
  -- 把所需的比较拆成以下逐项可验证的关系。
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

private theorem submodDep_14 (hN : K.LamLowDepData) (Z : toLexA K dep × K.C → sm16) :
    saMvP (submodAux_21 1 Z) (eNNRealId (dep11 K dep τ 0) Z) K.π := by
  have e1 : submodAux_21 1 Z = Z := rfl
  have e2 : eNNRealId (dep11 K dep τ 0) Z = Z := by
    funext x ω
    simp [eNNRealId, dep11, topBot_2]
  rw [e1, e2]
  simp [saMvP, APF.ResGeo.eventProb, hN.arithmeticOrder.1.le]

private theorem submodMatrixDep_2 (depAux_133 : DepFinrankEqInlDepData K dep τ) {R : DepSmDep K dep τ} {g : sgEquiv}
    {z : ι → K.C → ℤ} {p : ℝ} (h : saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) p) :
    saMvP (submodAux_21 g R.F) (eNNRealId (matrixDep_3 K dep z) R.F) p := by
  have hmapAux := Arithmetic.E.arithmeticElimInr.2.2.2.2.1 _ _ _ h
    (fun (α : mat2 dep × K.C) v => v (Prod.map (algMap K dep τ) id α))
  have e : eNNRealId (matrixDep_3 K dep z) R.F =
      fun α ω => eNNRealId (dep11 K dep τ z) R.Z (Prod.map (algMap K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (depAux_133.hDepEqFinrankEq z fun x => R.Z x ω) α).symm
  rw [e]
  exact hmapAux

/-- 分情况证明条件 DepCondCond_3。 -/
theorem varArithDep : DepCondCond_3 := by
  intro injectiveAlgebraMap_26 modMonomAux hMBound_8 A n ι _ _ K dep τ hN hS R q m hg
  have hR := injectiveAlgebraMap_26 K dep τ hN hS
  have depAux_133 := modMonomAux K dep τ hN hS
  refine ⟨fun l => mulLeRangeInclusion hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : sgEquiv, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z →
      saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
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
  have key : saMvP (submodAux_21 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (eNNRealId (dep11 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact submodDep_14 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, submodMatrixDep_2 depAux_133 key⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)

/-- 用归纳法证明条件 DepCondCond_14。 -/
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)

/-- 逐步推得条件 DepCondCond_13。 -/
theorem depMvPoly : DepCondCond_13 := by
  intro finishAux_2 liouvilleAux liouvilleAux_4 arithmeticCond _ liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hSphereMem := a.mvP4 N s t y hN hst hrp
  have hmid : K.SubmodSubmodCondCond y := (arithmeticCond K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hLevelFrame := (finishAux_2 K.S a.F).rep _ _ y _ _ _ hrp.2
  have hPowEqBy_143 : K.S.NatDegreeBddDegreeCond_2 a.F y (N * K.erA 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hLevelFrame
    exact hLevelFrame
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have subNeZero := hK.valPos4 10
  have hSubmodZModEq_2 := hK.valPos4 40
  have hZeroLeEq_3 := hK.valPos4 50
  have he0 : 0 ≤ (N : ℝ) * K.erA 50 := mul_nonneg (Nat.cast_nonneg N) hZeroLeEq_3.le
  have htop := a.top y (N * K.erA 50) hmid he0 hPowEqBy_143
  unfold SmMask.logAux_2 at htop
  have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt (liouvilleAux K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (show 10 <        59 by norm_num)
  have sqrtLog_7 := (liouvilleAux_3 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : radius y.negShift ≤ N * (9 / 10 * K.Q * K.lam) + N * K.erA 50 := by
    have hw := ((liouvilleAux_4 K dep τ hK hS).depAux_13 N s t hst).1
    have := (abs_le.1 sqrtLog_7).2
    linarith
  have hQe : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have pointsAux_15 : (K.Q : ℝ) ^ 11 * K.erA 50 = K.erA 39 := hK.powEq_4 (by norm_num)
  have hLamEqZeroLe : K.erA 50 ≤ K.lam := by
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
  have a1 : K.erA 10 * K.J * radius y.negShift ≤
      K.erA 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.erA 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg subNeZero.le hJA.le)
  have a2 : K.erA 10 * K.J * (N * K.erA 50) ≤ K.erA 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.erA 10 * K.J * (N * K.erA 50) = (K.erA 10 * K.J * N) * K.erA 50 := by ring
      _ ≤ (K.erA 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hLamEqZeroLe (mul_nonneg (mul_nonneg subNeZero.le hJA.le) (Nat.cast_nonneg N))
      _ = K.erA 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.erA 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.erA 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4A : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.erA 50) =
      K.erA 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← pointsAux_15]; ring
  have ackBd2 : K.erA 40 * K.J ≤ K.erA 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 hSubmodZModEq_2.le
  have hMulEqMulLeMul_2 := mul_le_mul_of_nonneg_right valuePosOneNeZero hP0
  have hMulLeMulOfNonnegRightEq_23 := mul_le_mul_of_nonneg_right hMulBoundEq_4 hP0
  have hMulLeMulOfNonnegRightEq_25 := mul_le_mul_of_nonneg_right hMulBoundEq_3 hP0
  have reindexFromBlocks := mul_nonneg (hK.valPos4 9).le hP0
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)

set_option maxRecDepth 4096 in
/-- 用反证法证明条件 DepCondCond_12。 -/
theorem varArithDep_7 : DepCondCond_12 := by
  intro levelAux submodCondFilter residueEqZero A n ι _ _ K dep τ a hK _ w x b hx sqrtLog_7 hD
  have ExpSpanBoundCond := submodCondFilter K hK
  have matrixAux_72 := residueEqZero K hK a.F (K.mvPIffEval (mat2 dep))
  have SL := levelAux K.S a.F
  obtain ⟨hLe, hL2, hAbsPosEq, hLinearCombinationEq_3⟩ := hK.mulBoundAux_13
  set L : ℕ := ⌈K.erA 4⌉₊
  have hx1 : K.SubmodCond_8 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨⟨hrf, hrlImpl, hRangeEq_4⟩, hrn, -, c, hc1, hc2Aux, hCutEqMin⟩ :=
    K.S.bGt.twist.logPos a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.intE hfin hlab hAbsPosEq
  set r := Ultralimits.AMAlg.sumSm2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2Aux : K.SubmodCond_8 2 r := by
    unfold RealDep.SubmodCond_8
    refine ⟨hrf, hrlImpl.mono (by omega), ?_⟩
    have h0 := hK.valuePos_12
    push_cast at hDx ⊢
    linarith
  have hMulLeQ_2 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have separableAux_20 : K.SubmodSubmodCondCond r := ExpSpanBoundCond.mid 2 r hr2Aux hMulLeQ_2
  have hMatrixEq_47 := matrixAux_72.levelAux w x (K.erA 60) 100 1 hx
  have computableAux_145 := SL.comp x (K.erA 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (AMAlg.maxMin9 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (AMAlg.maxMin8 _ _) (AMAlg.lipschitzMaxMin _ _) hMatrixEq_47
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hAevalNeZero_4 := hK.oneLeLam 10
  have hPowEq_198 : K.S.NatDegreeBddDegreeCond_2 a.F r (K.erA 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ computableAux_145 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.erA 60) separableAux_20 (hK.valPos4 60).le hPowEq_198
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have hLamEqDivEqMulInv : 0 ≤ K.lam * K.J := by positivity
  have intermediateFieldIndepConditionMap : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have hPowEqPowEq_3 : (K.Q : ℝ) ^ 11 * K.erA 60 = K.erA 49 := hK.powEq_4 (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.erA 4 * K.erA 4 = K.erA 8 * K.lam := RealDep.LamLowDepData.mulEqLam (K := K) 4 4
  have addLePow_15 := hK.mulBoundAux_6 (i := 9) (j := 40) (by norm_num)
  have hMulBoundEq_5 := hK.mulBoundAux_6 (i := 9) (j := 49) (by norm_num)
  have modelAux_5 := hK.mulBoundAux_6 (i := 8) (j := 9) (by norm_num)
  have primrecGtPair := hK.valPos4 4
  have hLowerE := hK.valPos4 10
  have hValuePosEq_3 := hK.valPos4 40
  have t1 : K.erA 10 * K.J * radius r.negShift ≤ K.erA 9 * (K.lam * K.J) := by
    calc K.erA 10 * K.J * radius r.negShift ≤ K.erA 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans sqrtLog_7) (by positivity)
      _ = (K.Q * K.erA 10) * (K.lam * K.J) := by ring
      _ = K.erA 9 * (K.lam * K.J) := by rw [intermediateFieldIndepConditionMap]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.erA 60 = K.erA 49 * (K.lam * K.J) := by
    rw [← hPowEqPowEq_3]; ring
  have t3A : K.erA 40 * K.J ≤ K.erA 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg hValuePosEq_3.le hJA.le)
    nlinarith
  have univPiFinset : K.erA 49 * (K.lam * K.J) + K.erA 40 * (K.lam * K.J) ≤ K.erA 9 * (K.lam * K.J) := by
    nlinarith
  have ltOfLeOfNeSubAddCancel : 4 * (K.erA 9 * (K.lam * K.J)) ≤ K.erA 8 * (K.lam * K.J) := by nlinarith
  have hAddLePow : -A.logAux_2 a.q a.Λ r + A.logAux_2 a.q a.Λ x ≤ K.erA 8 * (K.lam * K.J) := by
    have hD' : A.logAux_2 a.q a.Λ x ≤ 2 * (K.erA 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2Aux
    linarith [Int.floor_le b]
  · by_contra! hlt
    have hHComp : (0 : ℝ) < L := by exact_mod_cast hAbsPosEq
    have h1 : (L : ℝ) * A.poly2 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.erA 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt hHComp
    have h2 : (L : ℝ) * (-(K.erA 4 * K.J)) ≤ K.erA 4 * (-(K.erA 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.erA 4 * (-(K.erA 4 * K.J)) = -(K.erA 8 * (K.lam * K.J)) := by
      rw [show K.erA 4 * (-(K.erA 4 * K.J)) = -((K.erA 4 * K.erA 4) * K.J) by ring, e8]; ring
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M05367 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF NumberField

section Count
variable {F : Type} [Field F] [NumberField F]

private def detLogIff (B : Finset (Pair F)) (P : Nat.Primes) : Finset (𝓞 F →+* WittVectorSubfieldCarrier P) :=
  B.preimage (fun τ : 𝓞 F →+* WittVectorSubfieldCarrier P => (⟨P, τ⟩ : Pair F)) fun _ _ _ _ h => by simpa using h

omit [NumberField F] in
private theorem pairIff {B : Finset (Pair F)} {P : Nat.Primes} {τ : 𝓞 F →+* WittVectorSubfieldCarrier P} :
    τ ∈ detLogIff B P ↔ (⟨P, τ⟩ : Pair F) ∈ B :=
  Finset.mem_preimage

omit [NumberField F] in
private theorem cardEqFilter (B : Finset (Pair F)) (P : Nat.Primes) :
    (detLogIff B P).card = (B.filter fun x => x.1 = P).card := by
  classical
  refine (Finset.card_preimage _ _ _).trans
    (congrArg Finset.card (Finset.filter_congr fun x _ => ?_))
  constructor
  · rintro ⟨τ, rfl⟩
    rfl
  · obtain ⟨Q, τ⟩ := x
    rintro (rfl : Q = P)
    exact ⟨τ, rfl⟩

omit [NumberField F] in
private theorem cardLeImage (B : Finset (Pair F)) (w : Nat.Primes → ℝ)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ w P) :
    (B.card : ℝ) * (1 / 2) ≤ ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
  classical
  rw [Finset.card_eq_sum_card_image Sigma.fst B, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ => ?_
  rw [← cardEqFilter]
  have diffExp := APF.Ultralimits.PrimesCard2.logBd26 P.2
  calc ((detLogIff B P).card : ℝ) * (1 / 2) ≤ (detLogIff B P).card * Real.log (P : ℕ) :=
        mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg _)
    _ ≤ w P * Real.log (P : ℕ) := mul_le_mul_of_nonneg_right (hw P) (by linarith)

private theorem logEq_17 {m : ℤ} (hm : m ≠ 0) : Arithmetic.intHt m = Real.log (m.natAbs : ℝ) := by
  rw [Arithmetic.intHt, Nat.cast_natAbs, Int.cast_abs, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

private theorem powEqMul_7 {m : ℤ} (hm : m ≠ 0) (G : ℕ) : Arithmetic.intHt (m ^ G) = G * Arithmetic.intHt m := by
  rw [logEq_17 (pow_ne_zero G hm), logEq_17 hm, Int.natAbs_pow, Nat.cast_pow,
    Real.log_pow]

private theorem padicInt2 (P : Nat.Primes) (m : ℤ) (G : ℕ) :
    padicValInt P (m ^ G) = G * padicValInt P m := by
  have := Fact.mk P.2
  simp only [padicValInt, Int.natAbs_pow, Nat.multiplicity_pow]

private def primesAux_16 : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), Subtype.coe_injective⟩

/-- 以 Arithmetic.intHt m 为上界。 -/
private theorem padicValIntLeLog {m : ℤ} (hm : m ≠ 0) (s : Finset Nat.Primes) :
    ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ) ≤ Arithmetic.intHt m := by
  classical
  set h : ℕ → ℝ := fun p => (m.natAbs.factorization p : ℝ) * Real.log p with h_def
  have hnn : ∀ p, 0 ≤ h p := fun p => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  rw [logEq_17 hm]
  calc ∑ P ∈ s, (padicValInt P m : ℝ) * Real.log (P : ℕ)
        = ∑ p ∈ s.map primesAux_16, h p := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun P _ => ?_
        change _ = (m.natAbs.factorization (P : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ)
        rw [Nat.factorization_def _ P.2]
        rfl
    _ = ∑ p ∈ (s.map primesAux_16).filter (· ∈ m.natAbs.primeFactors), h p := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro h0
        exact hp (by simp [h_def, h0])
    _ ≤ ∑ p ∈ m.natAbs.primeFactors, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
          fun p _ _ => hnn p
    _ = Real.log (m.natAbs : ℝ) := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem padicValIntGt (a : 𝓞 F) (ha : a ≠ 0) :
    PrimePadicValNatCond (fun P => (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) (logNorm a) := by
  refine ⟨fun P => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun s => ?_⟩
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  calc ∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F * Real.log (P : ℕ)
        = (∑ P ∈ s, (padicValInt P (Algebra.norm ℤ a) : ℝ) * Real.log (P : ℕ)) /
            Module.finrank ℚ F := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
    _ ≤ Arithmetic.intHt (Algebra.norm ℤ a) / Module.finrank ℚ F :=
        div_le_div_of_nonneg_right (padicValIntLeLog hN s) (Nat.cast_nonneg _)
    _ = logNorm a := rfl

end Count

section Window
variable {A : SmMask} {n : ℕ} (S : SubRead A n)

private theorem dimPos_2 (A : SmMask) : 0 < A.dim := zero_lt_one.trans_le A.one_le_dim

private theorem cardLeDim_2 (B : Finset A.PrA) (w : Nat.Primes → ℝ) {X : ℝ} (hX : PrimePadicValNatCond w X)
    (hw : ∀ P, ((detLogIff B P).card : ℝ) ≤ A.dim * w P) : (B.card : ℝ) ≤ 2 * X * A.dim := by
  have h := cardLeImage B (fun P => A.dim * w P) hw
  have hs := hX.2 (B.image Sigma.fst)
  have e : ∑ P ∈ B.image Sigma.fst, A.dim * w P * Real.log (P : ℕ) =
      A.dim * ∑ P ∈ B.image Sigma.fst, w P * Real.log (P : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  nlinarith [mul_le_mul_of_nonneg_left hs (dimPos_2 A).le]

private theorem mulLeMulOfNonnegRightDimPos {m m' : ℝ} {q q' : A.PrA → Prop} (h : S.EvalGtNcard m q) (hm : m ≤ m')
    (hq : ∀ P ∈ S.W, q P → q' P) : S.EvalGtNcard m' q' := by
  obtain ⟨B, hB, coeffAux_55⟩ := h
  exact ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (dimPos_2 A).le),
    fun P hP logHt8 => hq P hP (coeffAux_55 P hP logHt8)⟩

private theorem mulGt_41 {f : A.PrA → ℝ} {g : Nat.Primes → ℝ} {X ε : ℝ} (hf : A.BelowA f g)
    (hg : PrimePadicValNatCond g X) (hε : 0 < ε) : S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε := by
  classical
  refine ⟨S.W.filter fun P => ε < f P, ?_,
    fun P hP logHt8 => not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  have hX : PrimePadicValNatCond (fun P => g P / ε) (X / ε) := by
    refine ⟨fun P => div_nonneg (hg.1 P) hε.le, fun s => ?_⟩
    calc ∑ P ∈ s, g P / ε * Real.log (P : ℕ) = (∑ P ∈ s, g P * Real.log (P : ℕ)) / ε := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
      _ ≤ X / ε := div_le_div_of_nonneg_right (hg.2 s) hε.le
  have hw : ∀ P, ((detLogIff (S.W.filter fun P => ε < f P) P).card : ℝ) ≤ A.dim * (g P / ε) := by
    intro P
    rw [mul_div_assoc', le_div_iff₀ hε]
    calc _ = (detLogIff (S.W.filter fun P => ε < f P) P).card • ε := (nsmul_eq_mul _ _).symm
      _ ≤ ∑ τ ∈ detLogIff (S.W.filter fun P => ε < f P) P, f ⟨P, τ⟩ :=
          Finset.card_nsmul_le_sum _ _ _ fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2.le
      _ ≤ A.dim * g P := hf.2 P _
  exact (cardLeDim_2 _ _ hX hw).trans_eq (by ring)

private theorem mulGt_58 (pc : NumFieldPrimesCond) {g : Nat.Primes → ℝ} {X ε : ℝ} (hg : PrimePadicValNatCond g X)
    (hε : 0 < ε) :
    S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε := by
  refine mulGt_41 S (f := fun P => g P.1) ⟨fun P => hg.1 P.1, fun P s => ?_⟩ hg hε
  change ∑ sumLeSum ∈ s, g P ≤ A.dim * g P
  rw [Finset.sum_const, nsmul_eq_mul]
  have hs : (s.card : ℝ) ≤ A.dim := by
    unfold SmMask.dim
    exact_mod_cast (pc A.F).1 P s
  exact mul_le_mul_of_nonneg_right hs (hg.1 P)

end Window

/-- 清除分母后证明条件 HeightTransferCond_16。 -/
theorem monoAnd : HeightTransferCond_16 := by
  intro pc A n S
  classical
  refine
    { mono := fun h hm hq => mulLeMulOfNonnegRightDimPos S h hm hq
      and := fun {m m' q q'} h h' => ?_
      all := fun {ι} s m r h => ?_
      cardAux_4 := fun {m q} h hm => ?_
      of_forall := fun {q} h => ⟨∅, by simp, fun P hP _ => h P hP⟩
      hMulGt := fun hf hg hε => mulGt_41 S hf hg hε
      of_prime := fun hg hε => mulGt_58 S pc hg hε
      unit := fun u X hu hX => ?_
      ne := fun q => ?_
      depth := fun M X hM hX => ?_ }
  · obtain ⟨B, hB, hq⟩ := h
    obtain ⟨B', hB', hq'⟩ := h'
    refine ⟨B ∪ B', ?_, fun P hP logHt8 => ?_⟩
    · have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
        exact_mod_cast Finset.card_union_le B B'
      linarith
    · rw [Finset.mem_union, not_or] at logHt8
      exact ⟨hq P hP logHt8.1, hq' P hP logHt8.2⟩
  · have h' : ∀ i ∈ s, ∃ B : Finset A.PrA, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → r i P := h
    choose! B hB hr using h'
    refine ⟨s.biUnion B, ?_, fun P hP logHt8 i hi =>
      hr i hi P hP fun hPi => logHt8 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
    calc ((s.biUnion B).card : ℝ) ≤ ((∑ i ∈ s, (B i).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ i ∈ s, ((B i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ s, m * A.dim := Finset.sum_le_sum hB
      _ = s.card * m * A.dim := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · obtain ⟨B, hB, hq⟩ := h
    have hm' : m * A.dim < S.W.card := by
      have h1 := hm
      unfold SubRead.card at h1
      rwa [lt_div_iff₀ (dimPos_2 A)] at h1
    have hlt : B.card < S.W.card := by exact_mod_cast hB.trans_lt hm'
    obtain ⟨P, hPW, logHt8⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨P, hPW, hq P hPW logHt8⟩
  · refine ⟨S.W.filter fun P => ¬ IsUnit (P.2 u), ?_,
      fun P hP logHt8 => not_not.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
    have hw : ∀ P, ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
        A.dim * ((padicValInt P (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F) := by
      intro P
      have hc : ((detLogIff (S.W.filter fun P => ¬ IsUnit (P.2 u)) P).card : ℝ) ≤
          (padicValInt P (Algebra.norm ℤ u) : ℝ) := by
        exact_mod_cast (pc A.F).2.2 P u _ hu fun τ hτ => (Finset.mem_filter.1 (pairIff.1 hτ)).2
      refine hc.trans_eq ?_
      have hd : (Module.finrank ℚ A.F : ℝ) ≠ 0 := (dimPos_2 A).ne'
      unfold SmMask.dim
      field_simp
    have hL := padicValIntGt u hu
    exact cardLeDim_2 _ _ ⟨hL.1, fun s => (hL.2 s).trans hX⟩ hw
  · have hc : ((S.W.filter fun P => P.1 = q).card : ℝ) ≤ A.dim := by
      have e := cardEqFilter (S.W.filter fun P => P.1 = q) q
      rw [Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.1 hx).2] at e
      rw [← e]
      unfold SmMask.dim
      exact_mod_cast (pc A.F).1 q _
    exact ⟨S.W.filter fun P => P.1 = q, by rwa [one_mul],
      fun P hP logHt8 h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)⟩
  · have hL := padicValIntGt M hM
    have hNM : Algebra.norm ℤ M ≠ 0 := Algebra.norm_ne_zero_iff.2 hM
    refine mulLeMulOfNonnegRightDimPos S (mulGt_58 S pc hL one_pos) (by rw [div_one]; linarith)
      fun P hP hg u G hu => ?_
    have := Fact.mk P.1.2
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hM (zero_dvd_iff.1 hu)
    have hNu : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
    have hpowA : logNorm (u ^ G) = G * logNorm u := by
      simp only [logNorm, map_pow, powEqMul_7 hNu]
      ring
    refine ⟨hpowA, ?_⟩
    have hvAux : padicValInt P.1 (Algebra.norm ℤ u) ≤ padicValInt P.1 (Algebra.norm ℤ M) :=
      ((padicValInt_dvd_iff _ _).1
        ((padicValInt_dvd _).trans (map_dvd (Algebra.norm ℤ) hu))).resolve_left hNM
    have hd : (0 : ℝ) < Module.finrank ℚ A.F := dimPos_2 A
    have hle : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F ≤ 1 :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hvAux) hd.le).trans hg
    have diffExp : Real.log (P.1 : ℕ) ≤ S.real18 := (S.hP P hP).2
    have hLogNonneg : 0 ≤ Real.log (P.1 : ℕ) := Real.log_natCast_nonneg _
    have key : (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) ≤ S.real18 :=
      (mul_le_of_le_one_left hLogNonneg hle).trans diffExp
    rw [normFinrankPadicValInt, hpowA, map_pow, padicInt2]
    push_cast
    have hG : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have e : (G : ℝ) * (padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
        Real.log (P.1 : ℕ) = G * ((padicValInt P.1 (Algebra.norm ℤ u) : ℝ) / Module.finrank ℚ A.F *
          Real.log (P.1 : ℕ)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left key hG]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

/-- 选取 L 使 L * R = 1。 -/
private theorem mulEqMulVec {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : ValFinty φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hvAux : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hvAux]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem matrixCons_3 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : TopBotCond φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [natDeg, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem keyCoeff {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)) (N : Matrix 𝒜 𝒜' (WittVectorSubfieldCarrier p)) (h : IsFrame (M * N)) : IsFrame M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IsFrame at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem oneEq_86 {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hmapAux := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hmapAux
  rw [← hmapAux, h]
  simp

private def isLocalFld (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem surjectiveAux_15 (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (isLocalFld q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, oneEq_86 h, Matrix.one_mulVec]

private theorem zModEqMulVec (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    isLocalFld q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [isLocalFld, Matrix.mulVec, dotProduct]

private theorem zModEq_122 (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : isLocalFld q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [isLocalFld, Matrix.mulVec, dotProduct]

private theorem matrixCast_12 {A : SmMask} (P : A.PrA) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.psIdl} {w' : σ → 𝒜' → A.psIdl} (h : TopBotCond φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1) := by
  ext α l'
  simp [Matrix.mul_apply, matrixCons_3 h hL α l', map_sum]

/-- 逐点验证条件 HeightTransferCond_11。 -/
theorem arithmeticCont : HeightTransferCond_11 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPAux_14, -, -, -, -, -, -, oneInfty2, hZAux, hconstAux, -, -, hPAux_6,
    liftCond_216, -, primesCond_5, -, -, -, -⟩ := Arithmetic.E.arithmeticElimInr
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hred : ∀ (g : sgEquiv) (x : A.M.F), A.reduceFil P (g • x) = g • A.reduceFil P x :=
    fun g x => SmMask.res5 P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (primesCond_5 _ Z E p' p hE hp')
    have h2 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
      simpa using (SmMask.distBd3 P).dist_le_mul y' y
    linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (S.mvPEqEval w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.reduceFil P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [SmMask.resE, hc.matNeZero.smul _ _ _ _ hE.1 hF, RMA.distE]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFil P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.reduceFil P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.reduceFil P (APF.RMA.box y y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.matNeZero.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := distBd (A.reduceFil P y) (A.reduceFil P y') u v
    linarith [dist_triangle (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) (APF.RMA.box u v)]
  · intro 𝒜' _ _ Z' φ w' g p' hZImpl hoff hpullImpl
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullImpl.1
    have hW := matrixCast_12 P hpullImpl hL
    have hF' : MatrixCond_2 P w' := by
      refine keyCoeff _ (R.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1)) ?_
      rw [hW, Matrix.mul_assoc, oneEq_86 indepAux_39, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealId φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z' E' (p - p') (eNNRealId φ Z') (isLocalFld _ L) hEImpl (surjectiveAux_15 _ indepAux_39) hq
    have h2 := oneInfty2 _ _ _ _ _ _ h1 (liftCond_216 _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hZAux _ _ _ _ h2 (fun α => (hZImpl α).locA g) g⁻¹
    have hZZ : submodAux_21 g⁻¹ (submodAux_21 g Z) = Z := by
      rw [← hPAux_14, inv_mul_cancel]
      rfl
    rw [hZZ] at h3
    have h4 : dist (A.reduceFil P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hback : (fun α => ResGeo.moveVar g (ResGeo.moveVar g⁻¹
        (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => isLocalFld _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => isLocalFld ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [zModEq_122] using h1.1
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.matNeZero.pull E' L _ a hEImpl.1 hU hF, ← hΦ, ← hback, ← hc.matNeZero.zMod_5 _ _ a g h3.1 hF,
      hred, dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hZImpl ⟨E₀, dist12⟩ hoff hpullImpl hs
    obtain ⟨L, R, indepAux_39, hL⟩ := mulEqMulVec hpullImpl.1
    have hW := matrixCast_12 P hpullImpl hL
    have hF' : MatrixCond_2 P w' := keyCoeff _ (L.map (Int.cast : ℤ → WittVectorSubfieldCarrier P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hEImpl => ?_⟩
    have hq : ∀ ω, isLocalFld _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (eNNRealId φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [zModEqMulVec]
      ext β
      simp [eNNRealId, hL]
    have h1 := hconstAux _ Z E₀ p (eNNRealId φ Z) (isLocalFld _ L) dist12 (surjectiveAux_15 _ indepAux_39) hq
    have h2 := hZAux _ _ _ _ h1 (fun β => (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β) g
    have h3 := oneInfty2 _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => isLocalFld _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact zModEq_122 _ L _ α
    have hU : ResGeo.LocU fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [zModEq_122] using h1.1
    have hOneBd24 : dist (A.reduceFil P (g • y))
        (S.ξ P.1 (fun α => ResGeo.moveVar g fun ω => isLocalFld _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.matNeZero.zMod_5 _ _ a g h1.1 hF', hΦ, hc.matNeZero.pull E₀ L _ a dist12.1 hU hF', ← hW, hred,
        dist_smul]
      exact hR E₀ dist12
    have hmodAux := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hEImpl.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hEImpl.2
    have diffExp : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.real18 := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(ResGeo.H fun ω =>
        ResGeo.moveVar g (fun ω => isLocalFld _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.real18)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hPAux_6 _ Z' _ E' (p + p') p'' h3 hEImpl hs α
      have h6Aux := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hOneBound_31 := hmodAux.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.reduceFil P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hOneBd24 hOneBound_31
      _ = _ := by
        rw [SubRead.binBd]
        ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M38315 -/
section
section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)

namespace ArithCond_7

/-- 改写后证明和式的等式。 -/
theorem linearIndependentEqBot {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : SmLiftH top bot) (t : B → K) {v : σ → V}
    (hvAux : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hvAux g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hNeA : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hNeA] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem topEqW {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : SmLiftH top bot) (c : B → R) (w : σ → 𝒜 → R) :
    matrixAux_31 top bot (-c) (matrixAux_31 top bot c w) = w := by
  funext α l
  have hb : ∀ β, matrixAux_31 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [matrixAux_31, hsep.2 _ β]
  simp only [matrixAux_31] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem topBot_4 {A : SmMask} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.PrA)
    {top bot : B → σ} (hsep : SmLiftH top bot) (c : B → A.psIdl) {w : σ → 𝒜 → A.psIdl} (h : MatrixCond_2 P w) :
    MatrixCond_2 P (matrixAux_31 top bot c w) := by
  unfold MatrixCond_2 IsFrame at h ⊢
  convert linearIndependentEqBot hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, matrixAux_31, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem topIff_6 {A : SmMask} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.PrA) {top bot : B → σ} (hsep : SmLiftH top bot) (c : B → A.psIdl) (w : σ → 𝒜 → A.psIdl) :
    MatrixCond_2 P (matrixAux_31 top bot c w) ↔ MatrixCond_2 P w := by
  refine ⟨fun h => ?_, topBot_4 P hsep c⟩
  simpa [topEqW hsep c w] using topBot_4 P hsep (-c) h

theorem submodToEquiv {𝒜 : Type} {Z : 𝒜 → sm16} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : sgEquiv} {π : ℝ}
    (hoff : saMvP (submodAux_21 g Z) (eNNRealId φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : saMvP (submodAux_21 g⁻¹ Z) (eNNRealId ψ Z) π := by
  let e : MSS ≃ᵐ MSS :=
    { toEquiv := g.1, measurable_toFun := msSm g, measurable_invFun := msSm g⁻¹ }
  have hP : prodMes.map e = prodMes := mesEqInfPiEq g
  unfold saMvP ResGeo.eventProb at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, submodAux_21 g Z α ω ≠ eNNRealId φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hvAux : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [submodAux_21, eNNRealId, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hvAux, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem botAux {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.PrA} {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem contSmul {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.PrA} (hP : P ∈ S.W) (Z : 𝒜 → sm16) {w : σ → 𝒜 → A.psIdl} (hw : MatrixCond_2 P w)
    (p : ℝ) : S.MatrixCondZModCond P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).matNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := SmMask.resE P (0 : ℝ≥0) (0 : A.M.F)
  rw [smul_zero] at hξ
  simp only [RMA.zero_smul'] at hr hξ
  have hptAux : S.mvPEqEval w 0 P E = 0 := hξ
  rw [hr, hptAux, dist_self]

end ArithCond_7

open ArithCond_7 in
/-- 逐步推得条件 HeightTransferDepCondCond_3。 -/
theorem transferPoint : HeightTransferDepCondCond_3 := by
  intro algMapGt transfer point move levelAux submodCondFilter A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := submodCondFilter K hN
  have hM := algMapGt K.S
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hByEq_2 : K.S.lamBinEntropy_2 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    nlinarith [hN.lamBinEntropy_2.1, hN.lamBinEntropy_2.2.1]
  have hμ : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hByEq_2
  have htrAux : K.S.algIndepEqZero ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, cardGt2 := ?_, zero := ?_,
      mvPDvdEval := ?_, levelAux := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => botAux K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hpullImpl h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hpullImpl
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hpullImpl h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (submodToEquiv hoff hψ) hpullImpl
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have relIndexAux_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num)
    have hlo : K.S.SmH y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans relIndexAux_2))
    have hSc5 : K.S.SmH y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans relIndexAux_2))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hSc5).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact botAux K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.cardGt2 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.MatrixCondZModCond P Z w 0 0 0 (i * K.π))
      fun P hP => contSmul K.S hP Z (hw P) _
    simpa [SubRead.SmBd] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : MatrixCond_2 P w := (topIff_6 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).mvPDvdEval top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨topBot_4 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).mvPDvdEval top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (levelAux K.S Z).rep w a y e _ _ h.2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)

namespace SubmodLocCond

private theorem submodGtMul {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → sm16) (p : ℝ) :
    saMvP (submodAux_21 1 (Z ∘ Prod.map f id)) (eNNRealId (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, submodAux_21 1 (Z ∘ Prod.map f id) x ω ≠ eNNRealId (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submodAux_21, eNNRealId, ResGeo.setoidIff2.mpr (one_mem _)]
    rfl
  simp only [saMvP, Nat.cast_zero, zero_mul]
  exact (ResGeo.ExpDep.valEqZero26 h).le

end SubmodLocCond

/-- 改写后证明条件 DepCondCond_27。 -/
theorem hzeroHrows : DepCondCond_27 := by
  intro finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hZImpl hf hint hab
    hzeroA hrep
  have hrows := (liouvilleAux_6 K).1 σ
  have hsub : K.ssrMvP Z (K.mvPIffEval σ ∘ f) b y e i c := by
    have h := (liouvilleAux_2 K hK (Z ∘ Prod.map f id) (K.mvPIffEval τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.mvPIffEval σ ∘ f) 1 b y e i 0 c (fun _ => hZImpl _) (SubmodLocCond.submodGtMul f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (finishAux K.S).mono hsub.2 le_rfl fun P hP hunitAux_4 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((finishAux_4 K.S P (K.mvPIffEval σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hzeroA).2]
  exact hunitAux_4.2 E hE

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)

private theorem depGt_4 {ι : Type} {dep : ι → ℕ} :
    SmLiftH (fun β : InrD dep => ((β, false) : mat2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem subMembershipGt {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : InrD dep → ℝ≥0)
    (ξ : ℝ≥0) (β : InrD dep) (hst : s β ≤ t β) (l : ℕ) :
    subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      subMemL (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMemL
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

/-- 逐点验证条件 DepCondCond_11。 -/
theorem depMatrixDep : DepCondCond_11 := by
  intro arithmeticCond_166 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : matrixDep_4 K dep z' = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.InrD.submatId β)) - K.val (z (G.InrD.submatId β)))
      (matrixDep_4 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [matrixDep_4, G.rkE, matrixAux_31]
      simp
      ring
    · simp [matrixDep_4, G.rkE, matrixAux_31]
  rw [hfr]
  refine ((arithmeticCond_166 K hK F (matrixDep_4 K dep z)).mvPDvdEval (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) _ _ y e i m depGt_4 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (subMembershipGt s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId SmLiftH)

namespace SubmodCardCond_5

variable {A : SmMask} {n : ℕ}

theorem famAux_5 {S : SubRead A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → sm16}
    {p p' : ℝ} (h : S.FamA Z p) (hp : p ≤ p') : S.FamA Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem valueNonneg_230 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ cardAux_18 x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold cardAux_18
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem cardEqMul_2 {r : ℕ} (x : ℝ) : cardAux_18 x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [cardAux_18]

theorem cardEq_58 (K : RealDep A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem expBound_78 {K : RealDep A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.real18 - K.realAux_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 60) (j := 80) (by norm_num), h.powBd2 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.real18 - K.realAux_2) * 4 = 8 * c * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.real18 - K.realAux_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2

theorem expLePow_6 {K : RealDep A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.realAux_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.real18 := mul_nonneg (Nat.cast_nonneg n) h.logDetEqMax.2.1
  have he : Real.exp (-K.realAux_2) ≤ Real.exp (n * K.S.real18 - K.realAux_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.realAux_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 35) (j := 80) (by norm_num), h.powBd2 35]
  rw [le_div_iff₀ (h.powBd2 20)]
  calc 2 * c * Real.exp (-K.realAux_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.real18 - K.realAux_2) * (K.Q : ℝ) ^ 20 := by
          have := h.powBd2 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2

theorem powBoundAux_370 {K : RealDep A n} (h : K.LamLowDepData) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num)
    (by linarith [h.powLeF (i := 0) (j := 20) (by norm_num)])

end SubmodCardCond_5

open SubmodCardCond_5 in
set_option maxRecDepth 4096 in
/-- 分情况证明条件 ArithCondTypCond_2。 -/
theorem submodCard_6 : ArithCondTypCond_2 := by
  intro hB A n K hK
  have hfam : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ),
      LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.FamA Z (i * K.π) ∧ K.S.FamA Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hZImpl hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := famAux_5 ((hB Z z K.realAux_2 hZImpl).1 K.S hz) (expBound_78 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨famAux_5 h4 ?_, h4⟩
    nlinarith [hK.arithmeticOrder.1]
  refine ⟨hfam, ?_⟩
  intro σ _ _ Z z hZImpl hσ
  have hx := hK.logDetEqMax.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [cardEq_58]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hfam Z (K.filterAux_4 z) i hZImpl (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (valueNonneg_230 hx l.2))
  · rw [cardEq_58]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)))
  · intro α γ u hαγ hu
    have hDepPos_3 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hzeroA : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hbdAux : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterAux_4 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.filterAux_4 z l - K.realAux_2) := by
      intro v hvAux l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hvAux (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.filterAux_4 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.realAux_2) * Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [RealDep.filterAux_4]; ring
          _ ≤ Real.exp (z α) * Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by gcongr
          _ = Real.exp (K.filterAux_4 z l - K.realAux_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDep.filterAux_4, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterAux_4 z) K.realAux_2 hZImpl).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hDepPos_3 hzeroA hbdAux
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        powNeZero (updateTop α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [powNeZero, updateTop]
      · simp [powNeZero, updateTop, hl]
    rw [he] at hg
    exact hg.trans (expLePow_6 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hDepPos_3 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hbdAux : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterAux_4 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.filterAux_4 z l - K.realAux_2) := by
      intro v hvAux l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hvAux (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : cardAux_18 K.x (∅ : K.C) ≤ 2 * K.x * K.r + cardAux_18 K.x l.2 := by
          rw [cardEqMul_2]; linarith [valueNonneg_230 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.filterAux_4 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realAux_2 +
                (cardAux_18 K.x l.2 - K.realAux_2)) := by
              gcongr; simp only [RealDep.filterAux_4]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realAux_2) *
                Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (cardAux_18 K.x l.2 - K.realAux_2) := by gcongr
          _ = Real.exp (K.filterAux_4 z l - K.realAux_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDep.filterAux_4, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterAux_4 z) K.realAux_2 hZImpl).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hDepPos_3
      (fun v l hl => hnone v l hl) hbdAux
    exact ⟨g, hg.trans ((expLePow_6 hK hcard).trans (powBoundAux_370 hK))⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M03710 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (DepCond_2)
open Arithmetic.G (InrD mat2)

private theorem polynomialBound_10 {A : SmMask} {c : ℝ} (hL : ColumnAxioms A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.natNeEval2 q).intE p = 0) {T T' : A.M.Sub Unit} (hdegAux : A.idlEqP T' = A.idlEqP T) :
    A.poly2 q p T - Real.log (q : ℕ) * (√(RLat.rkDist T T') * dist p L2Pt.o) ≤ A.poly2 q p T' := by
  have h := (hL.twist.evalBd q p p hp hp).2.2 T T'
  have diffExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 diffExp
  rw [mul_sub] at hb
  simp only [SmMask.poly2, hdegAux]
  linarith

private theorem logLeMul_7 {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.erA 7 * K.J := by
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
    _ = K.erA 7 * K.J := by
        rw [RealDep.erA, RealDep.lam, h8Aux]
        field_simp

private theorem powBoundAux_258 (domDeg : DepSubCond) {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ) (hN : K.LamLowDepData)
    (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep}
    (h : a.submodAux_47 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.submodAux_47 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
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

private theorem addLeMul_7 {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) :
    K.erA 4 * K.J + K.erA 7 * K.J + K.erA 10 * K.J ≤ K.erA 2 * K.J := by
  have h1 := hN.powLeLeOneInvPosLe (i := 4) (j := 7) (by norm_num)
  have h2 := hN.powLeLeOneInvPosLe (i := 7) (j := 10) (by norm_num)
  have h3 := hN.mulBoundAux_6 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.valPos4 4
  have h := mul_le_mul_of_nonneg_right (show K.erA 4 + K.erA 7 + K.erA 10 ≤ K.erA 2 by linarith)
    hN.valuePos_3.le
  rw [add_mul, add_mul] at h
  exact h

/-- 逐步推得条件 DepCondLiouvilleCond_3。 -/
theorem varArithDep_5 : DepCondLiouvilleCond_3 := by
  intro _ domDeg fderivEqAdd A n ι _ _ K dep τ a hN hS V z x hz hx hcaseA
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.bGt
  set l := V.subMemL x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have depCond_7 : -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ T₀ := V.valuationPrimesMulVecLin _ _ _ hb
  have hadm : ∀ w, a.IntLog w → ExpLogCond K a.q a.PrimrecConstCond 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have hadm0 : a.IntLog 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := fderivEqAdd a hN hS V
  have honeA : ∀ T, A.cardPos2 (a.mv 0) T = T := fun T => by
    rw [a.exFilter]
    exact A.arActA.one Unit T
  have injectiveWord : A.SubBotBotCases T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submodMatrixDep 0 (hadm 0 hadm0))).1.1
    rwa [honeA] at this
  have hinv : ∀ g : sgEquiv, A.poly2 a.q (g • a.Λ) (A.cardPos2 g T₀) = A.poly2 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ injectiveWord
  have hdegAux : ∀ g : sgEquiv, A.idlEqP (A.cardPos2 g T₀) = A.idlEqP T₀ := fun g => A.cardPosEq g injectiveWord
  have hvol : ∀ g : sgEquiv, (A.natNeEval2 a.q).intE (g • a.Λ) = 0 :=
    fun g => (A.intE3 a.q g a.Λ).1.trans a.intE
  have hsum := addLeMul_7 hN
  have hJA := hN.valuePos_3
  have hValueNonneg_56 := hN.valPos4 7
  have hMulLeMulOfNonnegLeftEq_6 := hN.valPos4 10
  have hMulPosEq_5 := mul_pos hMulLeMulOfNonnegLeftEq_6 hJA
  change -(K.erA 2 * K.J) ≤ A.poly2 a.q (a.mv z • a.Λ) (A.cardPos2 (a.mv x.y) T₀)
  rcases hcaseA with hy | ⟨hy, hst⟩ | ⟨hz0Aux, hsmImpl⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, honeA]
    have cofNorm := (hv1 (a.mv z) z x.s x.t l hW (a.submodMatrixDep z (hadm z hz))).2 hst
    have hT0Aux := (hv1 (a.mv 0) 0 x.s x.t l hW (a.submodMatrixDep 0 (hadm 0 hadm0))).2 hst
    rw [honeA] at hT0Aux
    have hd : RLat.rkDist (A.cardPos2 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      powBoundAux_258 domDeg a hN hS cofNorm hT0Aux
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
        dist (a.mv z • a.Λ) L2Pt.o) ≤ K.erA 7 * K.J := logLeMul_7 hN hd dist_nonneg hlip
    clear hv1 cofNorm hT0Aux hlip hdist hinv hdegAux hvol honeA injectiveWord
    linarith
  · rw [hz0Aux, a.exFilter, one_smul]
    obtain ⟨h, hNatDegreeEqPoly, hoff⟩ := a.small x.y hsmImpl
    have intermediateFieldAux_131 := (hv1 h x.y x.s x.t l hW hoff).1
    have hExp3 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.submodMatrixDep x.y (hadm _ hxa))).1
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

namespace DepStdCond_2

theorem algebraMapEqMul_4 {A : SmMask} {n : ℕ} (K : RealDep A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.psIdl) * K.val f := by
  simp only [RealDep.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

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

/-- 分情况证明条件 DepCondLiouvilleCond_2。 -/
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
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + varLocalHeight (y v l)) := by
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)

namespace DepMatrixCond_2

variable {ι : Type} {dep : ι → ℕ}

def matrixDep_11 {R : Type} [One R] (u : ι → R) : mat2 dep → R
  | (_, false) => 1
  | (β, true) => u (G.InrD.submatId β)

theorem isUnitMatrixDep {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : mat2 dep) :
    IsUnit (matrixDep_11 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrixGtMul {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittVectorSubfieldCarrier p))
    (c : σ → WittVectorSubfieldCarrier p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame w) :
    IsFrame (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (ResGeo.PFC p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end DepMatrixCond_2

open DepMatrixCond_2 in
/-- 逐点验证条件 DepCondLiouvilleCond_5。 -/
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

private theorem addBound_236 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have hQ1Aux : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have hmarkedImpl : 0 < Q ^ 100 := by positivity
  have hAlgebraMapMemA : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ hmarkedImpl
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

private theorem xLePow_21 {J u v x z : ℝ} (hu : 0 < u) (hvAux : v ≤ u ^ 4) (hJA : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have hPowEq_10 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ hPowEq_10).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ hPowEq_10, mul_comm J]
    exact mul_le_mul_of_nonneg_right hvAux hJA
  exact ⟨hx, by linarith, h1⟩

private theorem xLePow_24 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (hPowLeZ : 8 * x * u ^ 4 ≤ z) (hzWImpl : z ≤ W)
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

set_option maxRecDepth 5000 in
/-- 逐步推得条件 ArithAllDegreesFormCond_19。 -/
theorem depthSize_2 : ArithAllDegreesFormCond_19 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, hNLeQ, hV, hUt⟩ := hP.hLe_4
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨hJA, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, mvPowerSeriesPderiv_2, hrUImpl⟩ := addBound_236 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, hMulBound_27⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hOneEq_15 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hParEq : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hnuImpl : (n : ℝ) ≤ U := by exact_mod_cast hNLeQ.trans mvPowerSeriesPderiv_2
  have hruImpl : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUImpl
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have ht1Aux : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have cofNorm : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1Aux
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
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ cofNorm (by linarith [hstart i hi])).2 z hz'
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
        (hL (t ^ 2) p _ cofNorm (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul hrUImpl hp₂
      omega
    have hcardA : ((insertRange p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have hprodA : 100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) hcardA (Nat.cast_nonneg _) (by positivity)
    have h6Aux : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have relIndexAux_2 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have addBd7 : t ≤ t ^ 3 := le_self_pow₀ ht1Aux (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end
end

/- P.M05594 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

namespace SubmodSubgroupEquivCond
variable {A : SmMask} {n : ℕ} {L : LiftData A n}

private theorem lamOneLePowLe (h : L.FieldEqSubmatrixCond) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h9Aux : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h9Aux.trans hρ

private theorem lamLeTransLe (h : L.FieldEqSubmatrixCond) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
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

/-- 给出 2 * G / ((L.ρ - 1 : ℕ) : ℝ) 的上界。 -/
private theorem mulBoundAux_154 (h : L.FieldEqSubmatrixCond) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.arithmeticAllDegreesFormLe.2.2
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
  -- 把所需的比较拆成以下逐项可验证的关系。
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
end SubmodSubgroupEquivCond

open SubmodSubgroupEquivCond in
/-- 清除分母后证明条件 HeightTransferCond_5。 -/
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
  have hbdaryEq := (lamAux_85 L.S P Z w a y₃ _ _ hP zMod_4).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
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
  refine (lamAux_85 L.S P Z' w' a (g • y₃) _ _ hP hbdaryEq).opTgt (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

namespace BaseLiftCond

variable {A : SmMask} {n : ℕ}

theorem valueNonneg_78 (L : LiftData A n) : 0 ≤ L.ε := by
  unfold LiftData.ε
  positivity

theorem valueNonneg_58 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.h := by
  have hJA : 0 ≤ L.J := by
    have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg L.U).trans hL.size.2.2.2
    have hH : (0 : ℝ) ≤ L.H := zero_le_one.trans hL.size.2.2.1
    exact (mul_nonneg (by positivity) (add_nonneg hH hx)).trans hL.size.1
  unfold LiftData.h
  positivity

theorem valueNonneg_10 {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lamBinEntropy_2.2.2.1

theorem unfoldMulLeMulOfNonnegRight (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.SmBd Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.SmBd Z w a y e' p' m' := by
  unfold SubRead.SmBd SubRead.EvalGtNcard SubRead.MatrixCondZModCond at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP logHt8 => ⟨(hq P hP logHt8).1, fun E hE => ((hq P hP logHt8).2 E ?_).trans he⟩⟩
  unfold ZMod2 at *
  exact ⟨hE.1, hE.2.trans hp⟩

theorem mono {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D D' : ℝ} {c c' : ℕ}
    (h : L.Lift z w a D c) (hD : D + c * L.h ≤ D' + c' * L.h) (hc : c ≤ c') :
    L.Lift z w a D' c' := by
  intro Z hZImpl
  obtain ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14⟩, hr⟩ := h Z hZImpl
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  exact ⟨y, ⟨xEqZero, isIntegralZMod, valueEqZero_14.trans hD⟩, unfoldMulLeMulOfNonnegRight _ hr (mul_le_mul_of_nonneg_right hc' (valueNonneg_78 L))
    le_rfl (mul_le_mul_of_nonneg_right hc' (valueNonneg_10 hL))⟩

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
  have h0 : valLtOne L.S (0 : σ × Fin n → ℝ≥0) 0 = 0 := by simp [valLtOne, singleLe]
  rw [h0, iffEqZeroDist] at hptAux
  have hred : A.reduceFil P 0 = 0 := iffEqZeroDist.1 (by rw [SmMask.res3]; exact iffEqZeroDist.2 rfl)
  rw [hptAux, hred, dist_self]
  simp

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

/-- 逐点验证 L.Lift z' w' a D c。 -/
theorem lift4 (hm : SubmodDecCond) {L : LiftData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {a : σ × Fin n → ℝ≥0} {D : ℝ}
    {c : ℕ} (h : L.Lift z w a D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜')
    (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl) (hf : Function.Injective f) (hz : z' ∘ f = z)
    (hw : ∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) : L.Lift z' w' a D c := by
  classical
  intro Z' hZ'
  have hZImpl : LocMes (Z' ∘ f) z 0 := by
    have := Arithmetic.E.arithmeticElimInr.1 Z' z' 0 hZ' ⟨f, hf⟩
    rwa [show ((⟨f, hf⟩ : 𝒜 ↪ 𝒜') : 𝒜 → 𝒜') = f from rfl, hz] at this
  obtain ⟨y, hy, hr⟩ := h _ hZImpl
  refine ⟨y, hy, ?_⟩
  unfold SubRead.SmBd SubRead.EvalGtNcard at *
  obtain ⟨B, hB, hq⟩ := hr
  refine ⟨B, hB, fun P hP logHt8 => ?_⟩
  have off : saMvP (submodAux_21 1 (Z' ∘ f)) (eNNRealId (fun v => v ∘ f) Z') 0 := by
    change ResGeo.eventProb (fun ω => ∃ α, Z' (f α) ω ≠ Z' (f α) ω) ≤ 0
    simp [ResGeo.eventProb]
  have shiftGt_2 : TopBotCond (fun v : 𝒜' → ℤ => v ∘ f) w w' :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf.extend_apply u 0 α⟩⟩, hw⟩
  simpa using (hm L.S P _ w a y _ _ hP (hq P hP logHt8)).carry Z' _ w' 1 0 (fun α => hZImpl.1 α) off shiftGt_2

/-- 逐步推得L.Lift的等式。 -/
theorem liftGtSingle (hf : SubmodSubgroupEquivCond) (hb : SubmodFamCond) {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (z : ℝ)
    (hz : L.x ≤ z) (hB : L.Base z) (j : Fin n) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) 0 1 := by
  intro Z hZImpl
  obtain ⟨y, R, ⟨xEqZero, -, hy⟩, hr⟩ := hB j Z hZImpl
  have hπ : 0 < L.π := hL.arithmeticOrder.1
  have hfam : L.S.FamA Z L.π := by
    have h2 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by
      have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
      have h3 : (1 : ℝ) ≤ L.N := by exact_mod_cast hL.arithmeticOrder.2.2.2.2.1
      have h4 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith
    have hle : 2 * (Fintype.card Unit : ℝ) * Real.exp (n * L.S.real18 - L.x) ≤ L.π := by
      rw [Fintype.card_unit, Nat.cast_one, mul_one]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.arithmeticOrder.2.2.1
    intro P hP
    obtain ⟨E, hE⟩ := (hb Z (fun _ => z) L.x hZImpl).1 L.S (fun _ => hz) P hP
    unfold ZMod2 at *
    exact ⟨E, hE.1, hE.2.trans hle⟩
  have hrep : L.S.SmBd Z (fun _ _ : Unit => 1) ((1 : ℝ≥0) • Pi.single ((), j) 1) y
      ((1 : ℝ≥0) * (L.ε / 2)) (90 * L.π) (L.μ₁ / 2) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact unfoldMulLeMulOfNonnegRight _ hr le_rfl (by linarith) le_rfl
  have hD : A.D y ≤ (1 : ℝ≥0) * (0 + ((1 : ℕ) : ℝ) * L.h) := by
    simp only [NNReal.coe_one, Nat.cast_one, one_mul, zero_add]
    linarith [valueNonneg_58 hL]
  have off : saMvP (submodAux_21 1 (eNNRealId id Z)) Z L.π := by
    change ResGeo.eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ L.π
    simpa [ResGeo.eventProb] using hπ.le
  have hsum : ∑ q, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q : ℝ) ≤ L.U := by
    have h1 : ∑ q, (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) q = 1 := by simp
    rw [← NNReal.coe_sum, h1, NNReal.coe_one]
    exact_mod_cast (by have := hL.arithmeticAllDegreesFormLe.1; omega : 1 ≤ L.U)
  obtain ⟨y', hy', hr'⟩ := hf L hL Z Z id _ _ _ y 1 1 _ _ _ one_pos xEqZero hD hrep hfam
    (fun α => hZImpl.1 α) off ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    (by simpa using hL.arithmeticOrder.2.2.2.2.1) hsum
  refine ⟨y', hy', unfoldMulLeMulOfNonnegRight _ hr' ?_ le_rfl ?_⟩
  · simp only [Nat.cast_one, one_mul]
    linarith
  · simp only [Nat.cast_one, one_mul]
    linarith [valueNonneg_10 hL]

end BaseLiftCond

/-- 由 hp 推出 HeightTransferCond_21。 -/
theorem aevalIffMono : HeightTransferCond_21 := by
  intro _ hp hm hb hf A n L hL
  exact ⟨fun z hz hB j => BaseLiftCond.liftGtSingle hf hb hL z hz hB j, fun z w =>
    ⟨BaseLiftCond.aevalIff hp L z w, fun _ _ _ h =>
      ⟨fun _ _ hD hc => BaseLiftCond.mono hL h hD hc, fun f hf ha => BaseLiftCond.mvPIffEval hp h f hf ha,
        fun f z' w' hf hz hw => BaseLiftCond.lift4 hm h f z' w' hf hz hw⟩⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits

variable {n : ℕ} {σ : Type}

private theorem sumEqSub_4 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp),
      ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

private theorem sumEqSub_3 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (cardIffValEq o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sumEqSub_4 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cardIffValEq]
  split_ifs <;> simp

private theorem subMembershipEq_32 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    subMemL (fun j : Fin n => cardIffValEq o (α, j)) l = if l < o α then 1 else 0 := by
  rw [subMemL, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [cardIffValEq]; split_ifs <;> rfl,
    sumEqSub_4 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega

private theorem mulEq_698 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun j : Fin n => cardIffValEq o (α, j)) = o α * κ := by
  rw [Ultralimits.eNNRealLeMetric, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _,
    sumEqSub_3 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]

/-- 分情况证明左端表达式等于 (∑ α, min (o α) (o' α) : ℕ) * S.κ。 -/
private theorem minEq_9 [Fintype σ] [DecidableEq σ] {A : SmMask} (S : SubRead A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) :
    singleLe S (fun q => (cardIffValEq o q : ℝ)) (fun q => (cardIffValEq o' q : ℝ)) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [singleLe, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n,
      (cardIffValEq o (α, i) : ℝ) * cardEqT σ n S.κ (α, i) (β, j) * cardIffValEq o' (β, j) =
        (cardIffValEq o (α, i) : ℝ) *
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

/-- 分情况证明条件 TypCondCond_7。 -/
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
    rw [Finset.sum_congr rfl fun i _ => (mul_one (cardIffValEq o (α, i) : ℝ)).symm,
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

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end
