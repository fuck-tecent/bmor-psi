import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesAbcConstants3
import Conjectures.Goldbach.AlreadFieldsGeneral.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsGeneral.ArtinHasseExponentials2
import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination3
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives7
import Conjectures.Goldbach.AlreadFieldsGeneral.ImageDefectBasics2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations2Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.ModuleRealizations3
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

/- P.M18086 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 由hm推出RLat.rel非负。 -/
private theorem relNonneg_3 (A : SmMask) (S T : A.M.Sub Unit) :
    0 ≤ RLat.rel S T ∧ RLat.rel S T ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  refine ⟨sub_nonneg.2 (RLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq hm)
/-- 由hm推出radius至多为一。 -/
private theorem oneBound_65 (A : SmMask) (T : A.M.Sub Unit) : radius (L2F.ofLatEl T).negShift ≤ 1 := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have h₁ := L2F.rBd2 hm (L2F.ofLatEl T)
  have h₂ : radius (L2F.ofLatEl T) ^ 2 ≤ 1 :=
    (L2F.pow5 T).trans_le ((L2F.leTopNonnegLe T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (valNN _)).1 h₂)
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeMul_13 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) :
    4 + 2 * (K.tiA 3 * K.J) + 2 * (K.tiA 10 * K.J) + K.tiA 10 * K.J +
      K.J * (2 * K.tiA 60 + 1 + 2 * K.tiA 10) + 2 * K.tiA 4 * K.J ≤ K.tiA 2 * K.J := by
  have hJA := hK.oneBound_6
  have relIndexAux_2 := hK.oneBound_7 (i := 60) (by norm_num)
  have a₁ := hK.mulBoundAux_6 (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.mulBoundAux_6 (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.mulBoundAux_6 (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.mulBoundAux_6 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.tiA 3 + 2 * K.tiA 4 + 5 * K.tiA 10 + 7 * K.tiA 60 ≤ K.tiA 2 := by
    linarith [hK.valPos4 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJA)
  have hprodA := mul_nonneg (sub_nonneg.2 relIndexAux_2) (zero_le_one.trans hJA)
  nlinarith
/-- 由hz推出ExpLogCond。 -/
private theorem mulLeMulOfNonnegRight_3 {A : SmMask} {n : ℕ} {ι : Type} {K : RealDep A n} {q : Nat.Primes} {PrimrecConstCond : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : ExpLogCond K q PrimrecConstCond 1 z) : ExpLogCond K q PrimrecConstCond 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出该结论。 -/
theorem cornerDep : DepCondLiouvilleCond_4 := by
  intro liouvilleAux liouvilleAux_2 liouvilleAux_6 liouvilleAux_9 liouvilleAux_5 liouvilleAux_3 linearIndependentFintypeCardLe liouvilleAux_10 liouvilleAux_21 corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz rulesAux_11 hω hValueEqZero_44 hx hx' htLeRk hEvalLeSingle hCutEqMin
  obtain ⟨p, hTwist, hTwist_2, hTwist_3⟩ := rulesAux_11
  have hJ0Aux : 0 ≤ K.J := hK.valuePos_3.le
  set ω' : InrD dep → ℝ≥0 := fun β => ω (G.InrD.submatId β)
  obtain ⟨y', hLogEqHdist, hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have hLeTransEq_102 : saMvP2 x ≤ K.Q := le_trans (Nat.le_add_right _ _) htLeRk
  have hLeTransEq_112 : saMvP2 x' ≤ K.Q := le_trans (Nat.le_add_left _ _) htLeRk
  have hBallMembership_2 := (liouvilleAux_10 a hK hS V x hx hLeTransEq_102).1
  have hAlgebraMapNeNeEq := (liouvilleAux_10 a hK hS V x' hx' hLeTransEq_112).1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have hMatrixEq_68 := liouvilleAux_2 K hK a.F (K.mvPIffEval (mat2 dep))
  have hMonoEq_38 := hMatrixEq_68.mono _ _ _ (K.tiA 50) _ 10 _ (K.Q ^ 10) hrep (hK.powLeLeOneInvPosLe (by norm_num))
    (by norm_num) (hK.oneLePow 10)
  have logAux_154 := hTwist_2 _ hMonoEq_38
  have hELeL : ∀ T, A.poly2 a.q a.Λ T + K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift - K.tiA 10 * K.J ≤
      A.poly2 a.q p T := by
    intro T
    have hΛ := K.S.bGt.twist.ind a.q a.Λ T 1 a.intE
    have hp := K.S.bGt.twist.ind a.q p T 1 hTwist
    simp only [SmMask.logAux_2, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := logAux_154.2 (L2F.ofLatEl T)
    have hn := mul_le_mul_of_nonneg_left (oneBound_65 A T)
      (mul_nonneg (hK.valPos4 10).le hJ0Aux)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.poly2 a.q p T ≤ K.J * cPair (L2F.ofLatEl T).negShift (V.x 0 ω').negShift + K.tiA 3 * K.J := by
    rintro T (rfl | rfl)
    · exact liouvilleAux_21 a hK hS V ω p (x ⊔ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
    · exact liouvilleAux_21 a hK hS V ω p (x ⊓ x') hω hTwist hTwist_2 ⟨hx, hx'⟩ htLeRk
  have equivFinAux_5 := hTwist_3 z hz hValueEqZero_44
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.tiA 60 + 1 := by
    obtain ⟨hPolyGtAlgebraMap, -, -, hpullCore, -⟩ := (liouvilleAux_6 K).2 dep z 0
    rw [zero_add, hPolyGtAlgebraMap] at hpullCore
    have hoff : saMvP (submAux_21 (a.mv z) a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.submMatrixDep z (mulLeMulOfNonnegRight_3 hz)
    have h₁ := hMatrixEq_68.carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) (a.mv z) _ _ _ 99 1 1 a.hElimGt.1 hoff
      hpullCore hrep
    have h₃ : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.tiA 60) 99 1 := by
      have := liouvilleAux_9 K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, hPolyGtAlgebraMap] at this
    have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt
      (liouvilleAux K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hmarkedCore := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hmarkedCore
      omega
    have hd := liouvilleAux_3 K hK a.F _ _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.subA 0 ω' γ).2
  have hEval_5 : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.subMemL 0 ω' γ : ℤ) : ℝ) := by
      simp only [DepPrimesMatrixDepData.DepSubMembershipFinDepData.val, a.exFilter]
      exact A.arActA.one Unit _
    rw [← e]
    exact hCutEqMin
  have hIB := linearIndependentFintypeCardLe K.S.c₀ K.J ((V.subMemL 0 ω' γ : ℤ) : ℝ) (K.tiA 3 * K.J) (K.tiA 10 * K.J)
    (K.tiA 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.bGt.twist hBallMembership_2 hAlgebraMapNeNeEq hTwist hJ0Aux hEval_5 (hsub _ hEvalLeSingle) heU hELeL equivFinAux_5
  obtain ⟨hr0, hr1⟩ := relNonneg_3 A (x.eval V.val) (x'.eval V.val)
  have hXEq_4 : a.matDep2 0 (x'.eval V.val) = A.poly2 a.q a.Λ (x'.eval V.val) := by
    simp [DepPrimesMatrixDepData.matDep2, a.exFilter]
  have hEvalEqPoly : a.matDep2 z (x.eval V.val) = A.poly2 a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.subMemL 0 ω' γ : ℤ) : ℝ) * RLat.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.tiA 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0Aux) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.valPos4 4).le) hJ0Aux) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hLogEqHdist (by norm_num : (0 : ℝ) ≤ 2))) hJ0Aux
  have hE := addLeMul_13 hK
  rw [hXEq_4, hEvalEqPoly]
  linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M13408 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]
open Classical in
/-- 定义atomSup_2的取值规则。 -/
private def atomSup_2 (y : V → ι → WittField p) : sm6 (IhCases ι V) → Finset (ι → WittField p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => atomSup_2 y x ∪ atomSup_2 y x'
  | .inf x x' => atomSup_2 y x ∪ atomSup_2 y x'
/-- 验证x.ForAllA等条件同时成立。 -/
private theorem sMembership_53 (y : V → ι → WittField p) {q : IhCases ι V → Prop} {s : Finset (ι → WittField p)} :
    ∀ {x : sm6 (IhCases ι V)}, x.ForAllA q → atomSup_2 y x ⊆ s →
      x.ForAllA fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [atomSup_2])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
  | .inf _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
end Points
/-- 由多项式不等式推出该结论。 -/
theorem hzeroDep : ArithAllDegreesFormCond_80 := by
  classical
  intro hzeroDep_2 hzeroA hvalAux hZModEq_6 hPowEqMatrix ι _ _ dep n k hNeA hDepPos_3 algebraMapAux_179 ε hε hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvAux par
  have hne' : Nonempty (G.InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  set b : ℝ := (Fintype.card (WCP.inrE dep) : ℝ)
  have hAddEq_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := Arithmetic.E.ConstantFamilyCore.addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (hDepPos_3 i).2
  have base : ∀ (d : CardSubMemH ζ (σ ^ 2) (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D) (h : PrimeDepDepData p (dep := dep) m.a.T D P.N),
      relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ = (G.depAux_50 d ok hCutEqMin h).X.analyticAtA (G.depAux_50 d ok hCutEqMin h).P := by
    intro d D m h
    rw [(hzeroA dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ RLat.rel (G.depDepE.dep25 d hne' InrGtCond) (G.depDepE.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin ∅ hp2 hdn hC hU
    let S := G.depAux_50 d ok hCutEqMin h
    have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤
      S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · obtain ⟨d, D, m, h, algMap147⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin (atomSup_2 y x ∪ atomSup_2 y x') hp2 hdn
      hC hU
    let S := G.depAux_50 d ok hCutEqMin h
    have pr : ∀ a : IhCases ι V, (a.SrLam k ∧ ∀ v T θ, a = .t v T θ → y v ∈ atomSup_2 y x ∪ atomSup_2 y x') →
        ExpAlgebraMapCond S ((G.UFRep.S dep ⟨A, ε, hA, hε⟩ (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submSubfield_13 p dep P.N y a) := fun a ha =>
      hZModEq_6 dep p W n ζ ξ (σ ^ 2) l E d P ok hCutEqMin D m h ⟨A, ε, hA, hε⟩ σ k y a hzeroA hvalAux hC hDepPos_3 InrGtCond EmptyCarrier hMulEq_53 ha.1
        fun v T θ e hT => algMap147 _ (ha.2 v T θ e) T hT
    have key := hPowEqMatrix dep S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (G.UFRep.S dep ⟨A, ε, hA, hε⟩ (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submSubfield_13 p dep P.N y) x x'
      ((sMembership_53 y hx Finset.subset_union_left).mono pr)
      ((sMembership_53 y hx' Finset.subset_union_right).mono pr)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [subAux_57, evalSubmSubfield, sm6.evalId8]
    rw [hPosEq_4, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change Arithmetic.E.ConstantFamilyCore.maxAux_15 (Arithmetic.E.ConstantFamilyCore.sgEval dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (saMvP2 x : ℝ) + saMvP2 x' := by positivity
    rcases le_or_gt 0 (Arithmetic.E.ConstantFamilyCore.maxAux_15 (Arithmetic.E.ConstantFamilyCore.sgEval dep)) with hC0Aux | hC0Aux
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC0Aux) hε.le).trans hFinrankEqBy_2
    · have : Arithmetic.E.ConstantFamilyCore.maxAux_15 (Arithmetic.E.ConstantFamilyCore.sgEval dep) * ((saMvP2 x : ℝ) + saMvP2 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0Aux.le hw0) hε.le
      exact this.trans (by positivity)
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M36422 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)
namespace DepPrimeCond
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 逐点定义endDep。 -/
abbrev endDep (V : Type) [Zero V] : G.DepTight dep Unit → G.DepTight dep V := G.DepTight.map fun _ => (0 : V)
/-- 用归纳法证明sm6.sm118恒等式。 -/
theorem submEq_71 {α β : Type} (f : α → β) (x : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x l).map f = sm6.sm118 (x.map f) (l.map (sm6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map f)) ih
/-- 用归纳法证明sm6.sm45恒等式。 -/
theorem submEq_66 {α β : Type} (f : α → β) (x : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x l).map f = sm6.sm45 (x.map f) (l.map (sm6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map f)) ih
variable (dep) (s : UFRep) (V : Type) [Zero V]
/-- 改写后证明G.UFRep.M恒等式。 -/
theorem depAux_66 : (G.UFRep.M dep s (V := Unit)).map (endDep V) = G.UFRep.M dep s (V := V) := by
  unfold G.UFRep.M
  split
  · rfl
  · rw [submEq_71, List.map_map]
    rfl
/-- 改写后证明G.UFRep.psIdl恒等式。 -/
theorem depAux_71 : (G.UFRep.psIdl dep s (V := Unit)).map (endDep V) = G.UFRep.psIdl dep s (V := V) := by
  show sm6.inf (sm6.map _ _) (sm6.map _ _) = _
  rw [depAux_66, submEq_66, List.map_map]
  rfl
/-- 改写后证明G.UFRep.S恒等式。 -/
theorem depAux_107 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.UFRep.S dep s (V := Unit) (.c ω γ)).map (endDep V) = G.UFRep.S dep s (V := V) (.c ω γ) := by
  show sm6.sup (sm6.inf (sm6.map _ _) _) (sm6.map _ _) = _
  rw [depAux_66, depAux_71]
  rfl
variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmZModCarrier W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证G.rkE恒等式。 -/
theorem zEq_14 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]
omit [Fintype ι] [NeZero p] in
/-- 用外延性验证赋值为一。 -/
theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp [valuationDistinct_6, Matrix.one_apply, Pi.single_apply, eq_comm]
/-- 逐点验证赋值恒等式。 -/
theorem valuationDistinctDep (hc : FibreTransport ζ ξ κ l) (hE : LocU fun ω α => E α ω) (σ : ℝ) :
    subAux_29 ξ E (valuationDistinct_6 dep p) σ ∘ endDep (ι → WittField p) = G.prodGt2 ζ E σ ∘ endDep (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, subAux_29, G.prodGt2, G.DepTight.map]
  rw [zEq_14, zEq_14, matrixEqOne_46, hc.matNeZero.base E _ hE]
end DepPrimeCond
open DepPrimeCond in
/-- 改写后证明DepPrimeCond。 -/
theorem depKey : DepPrimeCond := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := valuationDistinctDep hc hE σ
  have hM : (G.UFRep.M dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
    rw [← depAux_66 dep s (ι → WittField p), ← depAux_66 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
  have hO : (G.UFRep.psIdl dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
    rw [← depAux_71 dep s (ι → WittField p), ← depAux_71 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [relDep_2, G.relDep, hM, hO]
  · rw [← depAux_107 dep s (ι → WittField p), ← depAux_107 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M41046 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGG p} {n : ℕ}
omit [Fintype ι] [DecidableEq ι] in
/-- 逐点验证G.rkE恒等式。 -/
private theorem eEq_32 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]
omit [Fintype ι] [NeZero p] in
/-- 分情形证明赋值为一。 -/
private theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, valuationDistinct_6, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]
variable {ζ : BotCases W n} {ξ : SubmZModCarrier W n} {κ : ℝ} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
  (hξ : BaseSubmZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ)
include hξ hE
/-- 化简后证明赋值恒等式。 -/
private theorem valuationDistinctEqProdGt (s t : G.InrD dep → ℝ≥0) (c : ℝ) :
    subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, s, t, c⟩ = G.prodGt2 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [subAux_29, G.prodGt2, eEq_32, matrixEqOne_46, hξ.base E _ hE]
/-- 改写后证明赋值恒等式。 -/
private theorem depAux_98 (hB : Nonempty (G.InrD dep)) (s : UFRep) :
    (G.UFRep.M dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.AtomsInter.sLeDep s _ hB S, G.AtomsInter.sLeDep s _ hB S]
  simp only [G.UFRep.dep7, G.UFRep.intE, sm6.eval20, sm6.atomE, valuationDistinctEqProdGt hξ hE]
/-- 改写后证明赋值恒等式。 -/
private theorem depAux_115 (hB : Nonempty (G.InrD dep)) (s : UFRep) :
    (G.UFRep.psIdl dep s (V := ι → WittField p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
  rw [G.UFRep.psIdl, G.UFRep.psIdl, sm6.eval20, sm6.eval20, depAux_98 hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [sm6.smIffEval, List.forall_mem_map, sm6.atomE, G.UFRep.evRange, G.UFRep.intE, valuationDistinctEqProdGt hξ hE]
end Zero
/-- 分情形证明DepPrimeCond_3。 -/
theorem depWeight : DepPrimeCond_3 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.InrD dep => if G.InrD.submatId β ∈ T then (1 : ℝ≥0) else 0) = eval3 (evalEqZero3 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, G.InrD.submatId, h]
  have scale : ((G.sgEval dep T : ℝ) * s.A - θ * s.N) * σ = ((evalEqZero3 dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.AtomsInter.depE3, hA, hN]
    ring
  simp only [G.UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, depAux_98 hC.matNeZero d.valE2 σ hB s,
    depAux_115 hC.matNeZero d.valE2 σ hB s, G.depDepE.dep25 d hB hA, G.depDepE.dep24 d hB hA hN hΔ]
  simp only [subAux_105, subAux_29, G.UFRep.opTgt, weight, scale]
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M99577 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
/-- 化简后证明求值恒等式。 -/
private theorem relEq_98 {α L : Type} [Lattice L] [RLat L] {f g : α → L}
    (h : ∀ x : sm6 α, RLat.val (x.eval f) = RLat.val (x.eval g)) (x y : sm6 α) :
    RLat.rel (x.eval f) (y.eval f) = RLat.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [sm6.eval] at hxy
  simp only [RLat.rel, h x, hxy]
/-- 分情形证明OrthonormalCond。 -/
private theorem matrixValuationDistinct {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    OrthonormalCond (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold OrthonormalCond
  have hrows : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) =
      fun α => Pi.basisFun (PFC p) (G.mat2 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [valuationDistinct_6]
    · simp [valuationDistinct_6, hl]
  rw [hrows]
  exact (Pi.basisFun (PFC p) (G.mat2 dep)).linearIndependent
/-- 改写后证明该结论。 -/
theorem depHmarked : ArithAllDegreesFormCond_82 := by
  intro hF hU ι _ _ dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedCore hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC hZImpl hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) hZImpl hw (fun i => i.elim)
  have hrel := relEq_98 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (valuationDistinct_6 dep p) x hC hZImpl hw hE
    (matrixValuationDistinct dep p))
  have hbase : relDep_2 ξ Z w σ ⟨A, ε, hA, hε⟩ = relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedCore hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M62314 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)
/-- 逐点验证DepPrimeCond_7。 -/
theorem depRep : DepPrimeCond_7 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok hCutEqMin
  obtain ⟨π, e, χ, hd, hENNRealEqBy, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, htrAux⟩ := hl _ D m.a.T m.a.rep fun I β => m.evRange hCutEqMin I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.facBd]) ok.ε_pos.le
  have inlInr : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.variableChangeEq]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.hMulBound_2]
  obtain ⟨μ, hμ⟩ := RestrictRight.existsMvPoly_2 (K := PFC p) ν fun β β' =>
    RestrictRight.commute9 m.a.rep (hν.intMem β) (hν.intMem β')
  obtain ⟨b, hb⟩ := RestrictRight.smEqMap (π P.N) {a | finsuppWt p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, hENNRealEqBy, htrAux⟩
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M11310 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 改写后证明DepPrimeCond_5。 -/
theorem depMemFilter : DepPrimeCond_5 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok hCutEqMin D m h s σ k V y a hZImpl hM hC hDepPos_3 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (evalEqZero3 dep T).Nonempty := ⟨⟨(i, 0), (hDepPos_3 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, subAux_105 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (hDepPos_3 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.ptA, (hZImpl dep p W n ζ ξ κ l E hC d.valE2 σ s).2.2.2 ω γ]
    exact G.AtomsInter.valMap d ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ ω γ
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M11345 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 由htargetAux_3推出该结论。 -/
theorem depHcont_2 : ArithAllDegreesFormCond_81 := by
  intro htargetAux_3 hMod hClosedBallCons argumentAux_19 logNonnegDep logNonnegDep_2 hLen logNonneg_4 ι _ _ dep p _ _ W n ζ ξ κ l E P ok hCutEqMin s hp hDepPos_3 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := logNonnegDep_2 dep p W n ζ ξ κ l E P s hMod argumentAux_19 hp hDepPos_3 hcont hunif ok
  obtain ⟨h, χ, hENNRealEqBy, htrAux⟩ := logNonnegDep dep p W.M κ d.midMem P D m htargetAux_3 ok hCutEqMin
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact hLen dep p W n ζ ξ κ l E d P hClosedBallCons hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := logNonneg_4 dep p D y
    exact ⟨x, χ y, hENNRealEqBy y, htrAux x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M85303 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open Arithmetic.AllDegreesForm
namespace DepPrimeCond_6
/-- 由frobeniusEquiv推出Function.Surjective。 -/
theorem surjectiveWittVector (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : WittField p → WittField p) := by
  have h := (WittVector.frobeniusEquiv p (APF.ResGeo.PFC p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h
end DepPrimeCond_6
/-- 由dep推出DepPrimeCond_6。 -/
theorem depElimInr : DepPrimeCond_6 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : APF.PPM.WCP.inrE dep, ∃ x : WittField p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (DepPrimeCond_6.surjectiveWittVector p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M10834 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)
/-- 由dep推出DepPrimeCond_4。 -/
theorem depHcont : DepPrimeCond_4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s hMulEqOne_2 hBSubsetO hp2 hDepPos_3 hcont hunif hok
  obtain ⟨d, c, htRank⟩ := hBSubsetO p W n ζ ξ κ l dep E s hp2 hDepPos_3 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, hmodAux⟩ := (htRank.and (hMulEqOne_2 p (inrE dep) (fIff dep) W.M κ d.midMem P hok c)).exists
  obtain ⟨m, hm⟩ := hmodAux u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (evalEqZero3 dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (evalEqZero3 dep T) b
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M54059 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
/-- 由hC推出ArithCond_53。 -/
theorem arithAllDegreesForm_50 (h₁ : ConstantFamilyComparisonConstant) (h₂ : ArithAllDegreesFormCond_82) (h₃ : ArithAllDegreesFormCond_80) (h₄ : ArithAllDegreesFormCond_81)
    (h₅ : DepPrimeCond) (h₆ : DepPrimeCond_3) (h₇ : DepPrimeCond_5) (h₈ : DepPrimeCond_7) (h₉ : DepPrimeCond_4)
    (h₁₀ : DepPrimeCond_2) (h₁₁ : DepPrimeCond_6) : ArithCond_53 :=
  fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end

/- P.M21433 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
/-- 由线性关系推出该结论。 -/
theorem depConstantFamily : ConstantFamilyComparisonConstant := by
  intro polynomialPadicAlgCl_2 ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hnum : E.ConstantFamilyCore.ComparisonConstantMaxCond := E.ConstantFamilyCore.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamilyCore.maxNonneg
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamilyCore.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamilyCore.sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamilyCore.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, polynomialAux_120⟩ := E.ConstantFamilyCore.maxNonneg.2 (E.ConstantFamilyCore.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamilyCore.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamilyCore.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := polynomialPadicAlgCl_2 dep n k hNeA hDepPos_3 hk (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) hε0 hSubMemPow hDep_5 polynomialAux_120
    (E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxSqrt_2 (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxMaxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    (E.ConstantFamilyCore.maxMaxSqrt_2 (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamilyCore.comparisonConstantCore (E.ConstantFamilyCore.sgEval dep) n k : ℝ) ≤ E.ConstantFamilyCore.comparisonConstantDiagonalCore k := by
    exact_mod_cast E.ConstantFamilyCore.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k), E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k / E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamilyCore.comparisonConstantDiagonalCore k : ℝ) *
      (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k / E.ConstantFamilyCore.maxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamilyCore.comparisonConstantCore (E.ConstantFamilyCore.sgEval dep) n k *
          (E.ConstantFamilyCore.maxMaxSqrt (E.ConstantFamilyCore.sgEval dep) n (E.ConstantFamilyCore.minMax_2 (E.ConstantFamilyCore.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamilyCore.comparisonConstantDiagonalCore k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end
end

/- P.M58916 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
namespace Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
/-- 由depHmarked推出ArithCond_53。 -/
theorem hzeroDepDepHcont : ArithCond_53 :=
  arithAllDegreesForm_50 depConstantFamily depHmarked hzeroDep depHcont_2 depKey depWeight depMemFilter
    depRep depHcont depValuationEq depElimInr
end Arithmetic.AllDegreesForm.DyadSample.DepFrobenius
end

/- P.M30693 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open Function
namespace MapFstMapSnd
section Extend
variable {A : SmMask} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
/-- 改写后证明和式恒等式。 -/
theorem extendEqSum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]
/-- 化简后证明cardEqT恒等式。 -/
theorem mapFstMapSndEq {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    cardEqT σ' n κ (Prod.map f id p) (Prod.map f id q) = cardEqT σ n κ p q := by
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
/-- 由hF推出sections恒等式。 -/
theorem extendEqSum_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    sections S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold sections
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact extendEqSum hF w _
/-- 整理多项式得valLtOne恒等式。 -/
theorem extendEq_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    valLtOne S (Function.extend (Prod.map f id) w 0) 0 = valLtOne S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extendEqSum_2 S hf]
  unfold sections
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
/-- 整理多项式得K.affHt恒等式。 -/
theorem affineHeightEqSum (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold RealDep.affHt Ultralimits.eNNRealLeMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring
/-- 由hκ推出乘积的上界。 -/
theorem mulLeLam_5 {K : RealDep A n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (hz0Aux : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberHeights.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Aux (mul_nonneg hK.starPos.le (by positivity))
set_option maxRecDepth 4096 in
/-- 用反证法证明乘积的上界。 -/
theorem depBd2 {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData)
    (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : InrD dep → ℝ≥0) (p : mat2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.hValueNonneg_3
  have hJA := hK.valuePos_3.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA (hK.powBd2 12).le
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 12) (hK.relLe (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 13) (hK.relLe (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y *
      (aevalEqCoeff K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
    unfold cardEqT
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.InrD.matDep β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hPolyGtAlgebraMap : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.addBoundPowPosLe
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ (β, b)) ≤
      ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, b), j)) y *
          (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ
            (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc hPolyGtAlgebraMap
      _ = _ := by ring
  cases b with
  | true =>
    have maxNonnegative_9 : logLeRk2 K dep (algMap K dep τ (β, true)) = K.realAux_2 := rfl
    rw [maxNonnegative_9]
    have hz : K.realAux_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.logDetEqMax.2.2.1
      have := hK.logDetEqMax.2.1
      linarith
    have := mulLeLam_5 hK hm0 hm (zero_le_one.trans hK.logDetEqMax.1) hz
    have := mul_nonneg hValueNonneg_25 hDepEqBy
    linarith
  | false =>
    have hrrCore := R.ringHomMembership_2 (G.InrD.submatId β)
    have htLeRk : logLeRk2 K dep (algMap K dep τ (β, false)) = K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L :=
      R.hDepEqAdd β _ hrrCore.2.1
    rw [htLeRk]
    set r : ℝ := (rangeInc K τ (G.InrD.submatId β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermA : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) := by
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
        ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermA (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Aux : 0 ≤ K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2)
          (Nat.cast_nonneg _)
      have := hK.logDetEqMax.1
      have := mul_nonneg hr0 (div_nonneg hJA (hK.powBd2 60).le)
      linarith
    have hz : K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.logDetEqMax.2.2.2.2.1
      have hr2Aux : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (rangeInc K τ (G.InrD.submatId β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrrCore.2.1
        have := hK.oneLeLam 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hr2Aux (div_nonneg hJA (hK.powBd2 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.powEq_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.powBoundAux_20 hJA (by norm_num)
      linarith
    have hc := mulLeLam_5 hK hm0 hm hz0Aux hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith
end ComputableFactorialCond
end MapFstMapSnd
open MapFstMapSnd in
/-- 由多项式不等式推出该结论。 -/
theorem depInjective : DepCondHeightTransferCond_4 := by
  intro _ injectiveAlgebraMap_26 err15 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := injectiveAlgebraMap_26 K dep τ hK hS
  have hG := (err15 K dep τ hK hS).depAux_13 N s t hst
  have hF : Injective (Prod.map (algMap K dep τ) (id : Fin n → Fin n)) :=
      R.injectiveAux_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algMap K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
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
    have h1 : (N : ℝ) * K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1))) := by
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
    have h4 : ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.tiA 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : mat2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.tiA 10 * K.lam * K.J) := by
            rw [hK.powEq_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDep.LamLowDepData.lamEq_4]
            ring
    rw [mul_sub, h1, h2]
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
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box (u.negShift) (w.negShift)) = ((APF.RMA.box (u) (w))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLePow_29 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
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
/-- 清分母后证明DepCondCond_5。 -/
theorem varArithDep_3 : DepCondCond_5 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ hK hS R q m hg ω hω hclAux x hx
  have hR := liouvilleAux K dep τ hK hS
  have hG := liouvilleAux_4 K dep τ hK hS
  have L := liouvilleAux_2 K hK R.F (K.mvPIffEval (mat2 dep))
  have evalEqZero_3 : K.S.GradedFam R.F ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.F (logLeRk2 K dep ∘ algMap K dep τ) R.depFilter hR.card.2.2).1
      (fun α => (hR.size (algMap K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.ssrMvP R.F (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (R.Θ ω) (K.tiA 60) 100 1 := R.depMatrix ω
  have hxNAux := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hLtOfLeOfLtEq_3 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.powBoundAux_13 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.oneLePow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hMulEqZeroEq : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have hLiouvilleEq := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ evalEqZero_3 hΘ hxNAux (by norm_num) (by norm_num) hLtOfLeOfLtEq_3
  have derivationRatFunc_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ evalEqZero_3 hx hx (by norm_num) (by norm_num) hMulEqZeroEq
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
  have mat52 : ((K.Q ^ 13 : ℕ) : ℝ) * K.tiA 50 = K.tiA 37 := by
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
  have hdc : dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans hD
  have isIntegralAux_183 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift := L2F.eqNeSimpEq _ _
  rw [isIntegralAux_183] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have diffExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableEq : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.logDetEqMax.1))
  have hValueNonneg_33 := hg.lo
  have real67 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.tiA 11 * K.J := by
    simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
  have hAddEqFromBlocks : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.powEq_14
  have hLam_3 : K.tiA 11 ≤ K.tiA 10 := hK.powLeLeOneInvPosLe (by norm_num)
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
      rw [← negAddRevEq_2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd diffExp.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * radius (R.Θ ω).negShift ≤ K.L * radius (R.Θ ω).negShift :=
      mul_le_mul_of_nonneg_right hIntegrableEq (valNN _)
    have h₃ := mul_le_mul_of_nonneg_left triA hL0Aux.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * radius x.negShift + 8 / 10 * (K.tiA 11 * K.J) := by
      rw [← real67, ← hAddEqFromBlocks]; ring
    have h₅ : K.tiA 11 * K.J ≤ K.tiA 10 * K.J := mul_le_mul_of_nonneg_right hLam_3 hJA.le
    have h₆ : 0 ≤ K.tiA 11 * K.J := by positivity
    linarith
  ·
    unfold DepSmDep.sub19 DepSmDep.mvPEqEval
    rw [RMA.boxE]
    have g1 := K.S.bGt.twist.mvPEqLam q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have my : K.SubmCond_8 1 R.y₀ := R.inlDep.1
    have mΘ : K.SubmCond_8 1 (R.Θ ω) := (R.depMatrix ω).1
    have g2 := K.S.bGt.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hLe_4]) _)
    rw [NNReal.coe_natCast] at g2
    have hLogEqBy_32 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hclAux.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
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
    have powEqMul_2 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.tiA 11 * K.J) := by
      simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
    have hPowEqBy_48 : K.J / (K.Q : ℝ) ^ 43 ≤ K.tiA 11 * K.J := by
      have h₁ : K.tiA 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [RealDep.LamLowDepData.lamEq_4]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.tiA 43 * K.J ≤ K.tiA 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 := by
      have := valNN (R.Θ ω).negShift
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.tiA 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hIntegrableEq hS1
      have h₂ : radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0Aux.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hValuationLeOne := valNN v.negShift
    set cd := A.B.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hCEqAdd
    have hSquarefreeEq_2 : Real.log (q : ℕ) * (radius v.negShift * √(2 * cd)) ≤
        radius v.negShift * (28 / 10 * (K.tiA 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hValuationLeOne)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hValuationLeOne
      calc Real.log (q : ℕ) * (radius v.negShift * √(2 * cd))
          = Real.log (q : ℕ) * radius v.negShift * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * radius v.negShift *
            (m * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := h₁
        _ = radius v.negShift * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := RMA.matLeDist v.negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift (R.Θ ω).negShift
    rw [isIntegralAux_183, RMA.matE2, cN] at hip
    have hDistEqBy_5 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (radius v.negShift * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift) ≤
        radius v.negShift * (8 / 10 * (K.tiA 11 * K.J)) := by
      have h₁ := mul_le_mul hIntegrableEq (mul_le_mul_of_nonneg_left hDistEqBy_5 hValuationLeOne) (mul_nonneg hValuationLeOne dist_nonneg)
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
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hMatrixEq_19 := RMA.matLeMul v.negShift x.negShift
    have powEq_9 : -(radius v.negShift * (K.tiA 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift| ≤
          K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hMatrixEq_19.trans (mul_le_mul_of_nonneg_left hnx hValuationLeOne)) (abs_nonneg _)
          hPowEqDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) =
          radius v.negShift * (K.tiA 46 * K.J) := by
        rw [RealDep.LamLowDepData.lamEq_4]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift)
      linarith
    have hE : K.tiA 46 * K.J + 36 / 10 * (K.tiA 11 * K.J) ≤ K.tiA 10 * K.J := by
      have h₁ : K.tiA 46 * K.J ≤ K.tiA 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      have h₂ : 100 * K.tiA 11 * K.J ≤ K.tiA 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.mulBoundAux_6 (by norm_num)) hJA.le
      have h₃ : 0 ≤ K.tiA 11 * K.J := by positivity
      linarith
    have hEImpl := mul_le_mul_of_nonneg_left hE hValuationLeOne
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hIsIntegralEqBy_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M32780 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
namespace DepOrderReductionHypothesesCond
/-- 由线性关系推出商的上界。 -/
theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)
/-- 由线性关系推出商的上界。 -/
theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)
/-- 由线性关系推出商的上界。 -/
theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)
/-- 改写后证明商的上界。 -/
theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le
/-- 改写后证明商的上界。 -/
theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le
/-- 由线性关系推出和式的上界。 -/
theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith
/-- 清分母后证明乘积的上界。 -/
theorem mulBoundAux_381 {l lm g r σ J : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJA)]
  refine h.trans (le_of_eq ?_)
  field_simp
/-- 清分母后证明乘积的上界。 -/
theorem mulLeAdd_78 {Γ X io Ψ₁ matrixMvPoly_41 e σ J ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (inl59 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have eRCore : σ * J * (0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) = -Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, eRCore]
  linarith
/-- 清分母后证明乘积的上界。 -/
theorem mulLeLen {submCompletionLen g σ J smCompletion memOfValuationLeOne hMem_40 len io X Γ Ψ₁ matrixMvPoly_41 e e' ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J)
    (hClosedBallMembership : 0 ≤ X) (hX1 : X ≤ 1) (hValueNonneg_33 : 0 ≤ submCompletionLen) (hG : 0 ≤ smCompletion) (hValueNonneg_30 : 0 ≤ memOfValuationLeOne) (hx : g * σ ≤ smCompletion + 1)
    (hsh : smCompletion * (submCompletionLen - memOfValuationLeOne) ≤ hMem_40) (hix : hMem_40 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e)
    (hPowLeJ_5 : smCompletion * memOfValuationLeOne + submCompletionLen ≤ e') (hErrBd : e + e' ≤ ε * (σ * J)) :
    (submCompletionLen / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  have h1 : submCompletionLen * (g * σ) * X ≤ submCompletionLen * (smCompletion + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hValueNonneg_33) hClosedBallMembership
  have h2 : smCompletion * (submCompletionLen - memOfValuationLeOne) * X ≤ hMem_40 * X := mul_le_mul_of_nonneg_right hsh hClosedBallMembership
  have h3 : (smCompletion * memOfValuationLeOne + submCompletionLen) * X ≤ smCompletion * memOfValuationLeOne + submCompletionLen :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hValueNonneg_30) hValueNonneg_33) hX1
  have e1 : submCompletionLen * (smCompletion + 1) * X = smCompletion * (submCompletionLen - memOfValuationLeOne) * X + (smCompletion * memOfValuationLeOne + submCompletionLen) * X := by ring
  have key : submCompletionLen * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((submCompletionLen / J * g - Γ) * X) = submCompletionLen * (g * σ) * X - Γ * σ * J * X := by field_simp
  have eRCore : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) =
      len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by field_simp
  rw [eL, eRCore]
  exact key
section NumHt
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
/-- 由线性关系推出商的上界。 -/
theorem sigLePow (h : K.LamLowDepData) : K.tiA 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamStrictBd
  have hQ := h.powBd2 2
  have e : K.tiA 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [RealDep.LamLowDepData.lamEq_4]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sigPosAux hQ, e]
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem sigLePow_2 (h : K.LamLowDepData) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamBound_3
  have hQ := h.powBd2 2
  have hJA : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.powLeF (by norm_num : 2 < 60)).trans h.powBd9
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hSigEqMulLeMulOfNonnegRight : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.valuePos_3.le
  rw [div_le_div_iff₀ (mul_pos h.sigPosAux h.valuePos_3) hQ]
  linarith
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_719 {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6Aux : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [negYAux, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeSig {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.tiA 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sigLePow h
  have a2 := sigLePow_2 h
  have a3 := powBoundAux_719 h hQ
  have hσ := h.sigPosAux
  have hJA := h.valuePos_3
  have hc : 0 < K.sig * K.J := mul_pos hσ hJA
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1A : K.tiA 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2A : K.tiA 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1A hJA.le
    have b3A : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1A : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2A : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith
/-- 由线性关系推出乘积的上界。 -/
theorem sigLeMul (h : K.LamLowDepData) : K.Q * K.sig * K.S.memOfValuationLeOne + K.J / 2 ≤ 2 * (K.tiA 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.lamLeSig.2, h.lamStrictBd]
  have hValueNonneg_30 := h.logDetEqMax.2.1
  have hPowEq_727 : K.S.memOfValuationLeOne ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.logDetEqMax.1, h.logDetEqMax.2.2.1]
  have hQ := h.starPos
  have a1 : K.Q * K.sig * K.S.memOfValuationLeOne ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hPowEq_727 hValueNonneg_30 (mul_nonneg hQ.le h.lamStrictBd.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.tiA 60 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    ring
  have a2 : K.Q * K.tiA 60 = K.tiA 59 := h.addEq_58 59
  have a3 : K.tiA 59 ≤ K.tiA 2 := h.powLeLeOneInvPosLe (by norm_num)
  have a4A : 1 ≤ K.tiA 2 := h.oneBound_7 (by norm_num)
  have hJA := h.valuePos_3
  have ackBd2 : K.tiA 59 * K.J ≤ K.tiA 2 * K.J := mul_le_mul_of_nonneg_right a3 hJA.le
  have ackBd3 : K.J ≤ K.tiA 2 * K.J := le_mul_of_one_le_left hJA.le a4A
  rw [e, a2] at a1
  linarith
end NumHt
section DyadSample
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
/-- 由SmMask.actApp推出A.StepGen。 -/
theorem finAux_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.StepGen (V.val x) :=
  SmMask.actApp _ ((V.fin _ _).2 _)
/-- 用归纳法证明A.StepGen。 -/
theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.StepGen (f i)) (x : sm6 α) :
    A.StepGen (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact SmMask.smsSup ih ih'
  | inf x y ih ih' => exact SmMask.smsInf ih ih'
/-- 由线性关系推出RLat.rel非负。 -/
theorem relNonneg_2 (S S' : A.M.Sub Unit) : 0 ≤ RLat.rel S S' ∧ RLat.rel S S' ≤ 1 := by
  have h1 : RLat.val (S ⊓ S') ≤ RLat.val S := RLat.strict.monotone inf_le_left
  have h2 : RLat.val S ≤ RLat.val (⊤ : A.M.Sub Unit) := RLat.strict.monotone le_top
  have h3 : RLat.val (⊥ : A.M.Sub Unit) ≤ RLat.val (S ⊓ S') := RLat.strict.monotone bot_le
  have h4 : RLat.val (⊥ : A.M.Sub Unit) = 0 := CRL.val_bot
  have h5 : RLat.val (⊤ : A.M.Sub Unit) = 1 := A.mass
  unfold RLat.rel
  constructor <;> linarith
end DyadSample
section FinRules
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)
/-- 逐点定义depAux_129。 -/
def depAux_129 (x : E.AtomRulesTh.RelativeAt T) : G.DepTight T.dep (T.ι → K.C → ℤ) :=
  G.DepTight.map (fun v : E.AtomRulesTh.Pt T => c v.1) x
/-- 取elimAux_102为o.elim 0 c。 -/
def elimAux_102 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c
variable {c}
/-- 由evalLeLevel推出A.StepGen。 -/
theorem evalGtDep (V : a.DepSubMembershipFinDepData) (x : sm6 (E.AtomRulesTh.RelativeAt T)) :
    A.StepGen (x.eval fun b => V.val (depAux_129 c b)) :=
  evalLeLevel (fun _ => finAux_14 V _) x
/-- 由congrArg推出depAux_129恒等式。 -/
theorem depEq_99 (hz : c T.o = 0) (s t : InrD T.dep → ℝ≥0) (β : ℝ) :
    depAux_129 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTight T.dep (T.ι → K.C → ℤ))) hz
/-- 整理多项式得和式恒等式。 -/
theorem depEqSubmatrixEq (hz : c T.o = 0) (s : PPM.UFRep) (ϖ : T.ι) (g θ : ℝ) :
    depAux_129 c (G.UFRep.opTgt T.dep s (0 : E.AtomRulesTh.Pt T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.sgEval T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.sgEval T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTight T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring
/-- 验证a.UnifDiff的上界。 -/
theorem elimAux_101 (hadm : ∀ v, a.UnifDiff (c v)) : ∀ o, a.UnifDiff (elimAux_102 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v
/-- 由And.intro推出a.SrLam。 -/
theorem depAux_100 {m : ℕ} (hadm : ∀ v, a.UnifDiff (c v)) {b : E.AtomRulesTh.RelativeAt T}
    (hb : E.AtomRulesTh.RelativeAt.SrLam T m b) : a.SrLam (depAux_129 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)
/-- 由accCard推出x.map。 -/
theorem depForAllData_2 {m : ℕ} (hadm : ∀ v, a.UnifDiff (c v)) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) : (x.map (depAux_129 c)).ForAllA a.SrLam :=
  sm6.ForAllA.accCard (q' := a.SrLam) (g := fun b => sm6.atom (depAux_129 c b))
    (fun _ hb => depAux_100 hadm hb) hx
/-- 验证depAux_129恒等式。 -/
theorem relativeInequalityAtEqElim {m : ℕ} (hz : c T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)) :
    ∀ (o : Option T.V) (b : E.AtomRulesTh.RelativeAt T), E.AtomRulesTh.RelativeAt.SrLam T m b → E.AtomRulesTh.RelativeAt.relativeAt2 T o b →
      (depAux_129 c b).y = elimAux_102 c o ∨ ((depAux_129 c b).y = 0 ∧ (depAux_129 c b).s ≤ (depAux_129 c b).t) ∨
        (elimAux_102 c o = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond (depAux_129 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.AtomRulesTh.RelativeAt.DistH T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz
/-- 改写后证明saMvP2的上界。 -/
theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
/-- 改写后证明和式的上界。 -/
theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_129 c)) + saMvP2 (x'.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
end FinRules
section primeAlgebraicNumbers
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M : A.psIdl}
  {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ}
/-- 取sigAux_7为⌊f.g * s.N * K.sig⌋₊。 -/
def sigAux_7 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊
/-- 取sigAux_6为y r.z f.ϖ ^ sigAux_7 s K f。 -/
def sigAux_6 (y : T.V → T.ι → A.psIdl) (s : PPM.UFRep) (K : RealDep A T.n) (r : Arithmetic.SmRules T.ι T.V)
    (f : Arithmetic.MatAct T.ι T.V) : A.psIdl :=
  y r.z f.ϖ ^ sigAux_7 s K f
/-- 由hvAux.mvPIffVal推出r.z。 -/
theorem mDivisibility_7 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((hvAux.mvPIffVal r hr) f hf).1
/-- 由hM推出r.z非零。 -/
theorem valueNeZero_570 (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V}
    (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ mDivisibility_7 hvAux hr hf))
/-- 由pow_ne_zero推出sigAux_6非零。 -/
theorem sigNeZero {s : PPM.UFRep} (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) :
    sigAux_6 y s K r f ≠ 0 :=
  pow_ne_zero _ (valueNeZero_570 hM hvAux hr hf)
/-- 由线性关系推出秩的上界。 -/
theorem tauMulLeOfLeOneLeftLe {s : PPM.UFRep} {m : ℕ} (hK : K.LamLowDepData) (hT : E.AtomRulesTh.OrderHypotheses T s m)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : normFinrank (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hvAux.mvPIffVal r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hJA := hK.valuePos_3
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left hJA.le (by linarith)
  linarith
/-- 由Nat.floor_le推出sigAux_7的上界。 -/
theorem sigBound_2 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (sigAux_7 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ sigAux_7 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩
variable {m₀ : A.psIdl} {equivFin2 : List T.V} {c : T.V → T.ι → K.C → ℤ}
/-- 逐点验证T.o为零。 -/
theorem valueEqZero_111 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hvAux.zero l)
/-- 由hl推出r.z为零。 -/
theorem valueEqZero_661 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hvAux.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0
/-- 改写后证明K.val不等。 -/
theorem mulNeZeroPowNeZeroNe (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ equivFin2) {f : Arithmetic.MatAct T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (valueNeZero_570 hM hvAux hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero
end primeAlgebraicNumbers
section Laws
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M m₀ : A.psIdl}
  {equivFin2 : List T.V} {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}
/-- 由线性关系推出秩的上界。 -/
theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ normFinrank x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (x x' : sm6 (E.AtomRulesTh.RelativeAt T))
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) (hx' : x'.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m))
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depAux_129 c b)) ≤
      V.val (depAux_129 c ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depAux_129 c b)) ⊔ (x'.eval fun b => V.val (depAux_129 c b))) ⊓
      V.val (depAux_129 c (G.UFRep.evRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depAux_129 c b))) :
    ((r.pl.map fun f => normFinrank (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RLat.rel (x.eval fun b => V.val (depAux_129 c b)) (x'.eval fun b => V.val (depAux_129 c b)) ≤
      (r.pl.map fun f => A.B.indepCondNorm a.q (sigAux_6 y s K r f) (x.eval fun b => V.val (depAux_129 c b))
          (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J)).sum -
        a.matDep2 (c r.z) (x.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) -
        a.matDep2 0 (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := valueEqZero_111 hvAux hc
  have hβ' : ∀ β, (x.map (depAux_129 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [sm6.eval17, ← depEq_99 hz]
    exact hβ β
  have hEval_5 : ((x.map (depAux_129 c)).eval V.val ⊔ (x'.map (depAux_129 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.InrD.submatId β), r.γ * s.N⟩ ≤ (x'.map (depAux_129 c)).eval V.val := by
    rw [sm6.eval17, sm6.eval17, ← depEq_99 hz]
    exact hCutEqMin
  have hL := sigAux_8 (c r.z) r.ω (r.γ * s.N) (x.map (depAux_129 c)) (x'.map (depAux_129 c)) (hc.adm r.z)
    (hS r hr).2 (hOneBound_44 r hr).1 (valueEqZero_661 hvAux hc hr) (depForAllData_2 hc.adm hx)
    (depForAllData_2 hc.adm hx') (depBound_21 hQ hw) hβ' hEval_5
  rw [sm6.eval17, sm6.eval17] at hL
  have hW := evalGtDep (c := c) V x
  have hW' := evalGtDep (c := c) V x'
  have inl59 := (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ hW hW').1
  have hErrBd := (mulLeSig hK hQ).1
  have torsionPoints_2 := mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le
  have hlen := honeA r hr
  rcases hplAux : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact mulLeAdd_78 hK.sigPosAux hK.valuePos_3 inl59 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [hplAux]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, hgQCore⟩ := (hOneBound_44 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hG1Core, hG2Core⟩ := sigBound_2 s K f hx0
    have hG0Aux : (0 : ℝ) ≤ sigAux_7 s K f := Nat.cast_nonneg _
    have hValueNonneg_30 := hK.logDetEqMax.2.1
    have hEDistinct := (hsh _ (sigAux_7 s K f) (mDivisibility_7 hvAux hr hf)).2
    have hix := (K.S.bGt.len.index a.q (sigAux_6 y s K r f) _ _ ⊥
      (sigNeZero hM hvAux hr hf) hW hW').2.2
    have hValueNonneg_33 := tauMulLeOfLeOneLeftLe hK hT hvAux hr hf
    have hGLeLam : (sigAux_7 s K f : ℝ) * K.S.memOfValuationLeOne ≤ K.Q * K.sig * K.S.memOfValuationLeOne :=
      mul_le_mul_of_nonneg_right (hG1Core.trans (mul_le_mul_of_nonneg_right hgQCore hK.sigPosAux.le)) hValueNonneg_30
    have hPowLeJ_5 := sigLeMul hK
    obtain ⟨hClosedBallMembership, hX1⟩ := relNonneg_2 (x.eval fun b => V.val (depAux_129 c b))
      (x'.eval fun b => V.val (depAux_129 c b))
    exact mulLeLen hK.sigPosAux hK.valuePos_3 hClosedBallMembership hX1 (diffExp _) hG0Aux hValueNonneg_30 hG2Core hEDistinct hix hL
      (e' := 2 * (K.tiA 2 * K.J)) (by linarith) (by linarith)
  · rw [hplAux] at hlen
    simp at hlen
/-- 按条件分段定义subDep_5。 -/
def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (htop : DepForAllDataCond_4 V) (depCond_7 : DepCond_12 V) (hcon : DepSigCond V)
    (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ normFinrank x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.AtomRulesTh.RelativeAr T s m (fun v l => normFinrank (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (depAux_129 c b)
  Ψ o S := a.matDep2 (elimAux_102 c o) S / (K.sig * K.J)
  io S S' := A.B.boundCondPrimesLog a.q S S' / (K.sig * K.J)
  ixA r f S S' := A.B.indepCondNorm a.q (sigAux_6 y s K r f) S S' / (K.sig * K.J)
  hEvalNonneg x x' := div_nonneg (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ (evalGtDep V x)
      (evalGtDep V x')).1 (mul_pos hK.sigPosAux hK.valuePos_3).le
  finBd2 r hr f hf S S' := by
    have hle := (K.S.bGt.len.le a.q (sigAux_6 y s K r f) S S' (sigNeZero hM hvAux hr hf)).2
    rw [sigAux_6, (hsh _ _ (mDivisibility_7 hvAux hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((hOneBound_44 r hr).2 f hf).2.1 hK.sigPosAux.le
    refine mulBoundAux_381 hK.sigPosAux hK.valuePos_3
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (relNonneg_2 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sigBound_2 s K f hx0).1 (diffExp _)
  addBd25 r hr f hf S S' S'' := addBound_441 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.triA a.q _ S S' S'' (sigNeZero hM hvAux hr hf))
  valLeAdd2 r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvAux hr hf) (evalGtDep V x)
        (evalGtDep V x')).1
  valLeAdd r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvAux hr hf) (evalGtDep V x)
        (evalGtDep V x')).2.1
  top o x hx hw := by
    have h := htop (elimAux_102 c o) (x.map (depAux_129 c)) (elimAux_101 hc.adm o)
      (depForAllData_2 hc.adm hx) (depBound_20 hQ hw)
    rw [sm6.eval17] at h
    exact divLeIffLe_2 (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le) h (mulLeSig hK hQ).1
  fromColsBound o x x' := addBound_421 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.twist.fromColsBound a.q (a.mv (elimAux_102 c o) • a.Λ) _ _ (evalGtDep V x)
        (evalGtDep V x')).2 (mulLeSig hK hQ).2
  valuationPrimesMulVecLin o b hb hf := leDivIffLe (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le)
      (depCond_7 (elimAux_102 c o) (depAux_129 c b) (elimAux_101 hc.adm o) (depAux_100 hc.adm hb)
        (relativeInequalityAtEqElim (valueEqZero_111 hvAux hc) hc.small o b hb hf)) (mulLeSig hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hplAux⟩ := hOneBound_44 r hr
    obtain ⟨hDepPos_3, hg0, hgQCore⟩ := hplAux f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hNeA, hdvd⟩ := mulNeZeroPowNeZeroNe hM hvAux hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (sigAux_7 s K f) (f.g * s.N)
      (G.sgEval T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.InrD.submatId β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hDepPos_3 hNeA hdvd (hsh _ _ (mDivisibility_7 hvAux hr hf)).1 hgQCore (sigBound_2 s K f hx0).1
      (sigBound_2 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixEq (valueEqZero_111 hvAux hc) s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosAux hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin :=
    sumLeSig V s m hK hT honeA hQ hM hsh hvAux hS hc sigAux_8 diffExp hOneBound_44 hr x x' hx hx' hw hβ hCutEqMin
end Laws
end DepOrderReductionHypothesesCond
open DepOrderReductionHypothesesCond in
/-- 由logMax_18推出该结论。 -/
theorem hshapeEquivFin : DepCondLiouvilleCond_8 := by
  intro logMax_18 hshapeCore A T K a V s m Q' M m₀ equivFin2 y e c hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon
    sigAux_8
  obtain ⟨-, -, -, hOneBound_44, -⟩ := hshapeCore T K s m hT hQ
  exact ⟨subDep_5 V s m hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon sigAux_8
      (fun x => (logMax_18 x x).1) hOneBound_44,
    fun x => congrArg RLat.val (sm6.eval17 V.val (depAux_129 c) x).symm⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M95644 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
namespace RangeInclusionDepDepData
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
/-- 由h1推出rangeInc的上界。 -/
theorem rangeInclusionLePow {l : ι} (hτ : τ l ≤ 1) : rangeInc K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)
/-- 由线性关系推出幂至少为一。 -/
theorem oneLeRangeInclusion {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧
      rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, rangeInclusionLePow hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]
/-- 由定义得所需的c存在。 -/
theorem rangeInclusionEqAdd (l : ι) : ∃ c, rangeInc K τ l = c + 1 := ⟨_, rfl⟩
/-- 用外延性验证和式恒等式。 -/
theorem depEqInl_2 (β : InrD dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])
/-- 验证和式恒等式。 -/
theorem topSubmatrixEq {β β' : InrD dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    zModGtSub K dep β i = zModGtSub K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [zModGtSub, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [zModGtSub] at h
  | _ + 1, 0, _, _, h => by simp [zModGtSub] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi),
        depEqInl_2 β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩
/-- 验证zModGtSub不等。 -/
theorem depNeInr (β β' : InrD dep) : ∀ i, zModGtSub K dep β i ≠ .inr (β', true)
  | 0 => by simp [zModGtSub]
  | _ + 1 => by simp [zModGtSub]
/-- 验证logLeRk2恒等式。 -/
theorem depEqAdd_2 (β : InrD dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) =
    K.realAux_5 + i * K.L
  | 0, _ => by simp [zModGtSub, logLeRk2]
  | i + 1, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ hi)]
    rfl
/-- 验证depAux_5恒等式。 -/
theorem depEq_40 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) =
        dep3 (G.InrD.matDep β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [depEqInl_2 β (Nat.le_of_succ_le_succ (hi.trans (rangeInclusionLePow (hτ _))))]
    exact if_pos hi
/-- 改写后证明aevalEqCoeff恒等式。 -/
theorem depEq_44 (hτ : ∀ l, τ l ≤ 1) (β : InrD dep) (j : Fin n) :
    aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j := by
  obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
  have hBddDeg3 : c ≤ K.Q ^ 13 := by
    have := rangeInclusionLePow (K := K) (hτ (G.InrD.submatId β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show aevalEqCoeff K dep τ (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = _
  rw [hc, depEqInl_2 β hBddDeg3]
  exact if_pos hc.ge
/-- 分情形证明dep3恒等式。 -/
theorem depAux_47 {o : ℕ} (ho : o < n) (i : ℕ) : (dep3 (n := n) o i : Fin n → ℝ≥0) =
    infA ⟨o, ho⟩ i := by
  funext j
  unfold dep3 infA
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]
/-- 改写后证明SubMem。 -/
theorem depAux_60 (hS : DepTauDep K dep τ) (β : InrD dep) (i : ℕ) :
    SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i) := by
  have ho : G.InrD.matDep β < n := lt_of_lt_of_le β.2 (hS.hDepPos (G.InrD.submatId β)).2
  rw [depAux_47 ho, depAux_47 ho]
  exact leLtOrGe _ i
/-- 改写后证明Function.Injective。 -/
theorem injectiveDep_2 (hτ : ∀ l, τ l ≤ 1) : Function.Injective (algMap K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)) = zModGtSub K dep β' (rangeInc K τ (G.InrD.submatId β')) at h
    rw [(topSubmatrixEq (rangeInclusionLePow (hτ _)) (rangeInclusionLePow (hτ _)) h).1]
  · exact absurd h (depNeInr (K := K) β β' (rangeInc K τ (G.InrD.submatId β)))
  · exact absurd h.symm (depNeInr (K := K) β' β (rangeInc K τ (G.InrD.submatId β')))
  · change (Sum.inr (β, true) : toLexA K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]
/-- 改写后证明depAux_19等条件同时成立。 -/
theorem depEqZero_8 (ω : ι → ℝ≥0) :
    (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := rangeInclusionEqAdd (K := K) (τ := τ) (G.InrD.submatId β)
      show depAux_19 K dep τ ω (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β)), j) = polyMvP K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := algMap K dep τ) (β, true))).elim
/-- 由整数约束推出基数的上界。 -/
theorem cardBound_58 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) :
    Fintype.card (toLexA K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (mat2 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.powBoundAux_13 (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (InrD dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (InrD dep) * 2 ≤ Fintype.card (InrD dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (InrD dep) * (K.Q ^ 13 + 1) + Fintype.card (InrD dep) * 2 =
      Fintype.card (InrD dep) * (K.Q ^ 13 + 3) := by ring
  simp only [toLexA, DepMatrixCarrier, mat2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩
/-- 化简后证明dep3的上界。 -/
theorem depLeAdd_2 (o i : ℕ) (j : Fin n) : (dep3 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold dep3
  split_ifs <;> simp
/-- 逐步推得和式的上界。 -/
theorem depLeAdd (o i : ℕ) : ∑ j : Fin n, (dep3 o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (dep3 o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => depLeAdd_2 o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp
/-- 由线性关系推出和式的上界。 -/
theorem depLePow_4 (hN : K.LamLowDepData) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (dep3 o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := depLeAdd (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.addBoundPowPosLe
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.relLe (i := 1) (j := 13) (by norm_num)
  have h5 := hN.oneLeLam 13
  linarith
/-- 逐步推得和式的上界。 -/
theorem sumLeCard_5 {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 分情形证明和式的上界。 -/
theorem depLePow_6 (hN : K.LamLowDepData) (y : DepMatrixCarrier K dep) : ∑ j, (rangeInclusionDep K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId y.1)
  · simp only [rangeInclusionDep, if_pos hc]
    exact depLePow_4 hN (Nat.succ_le_of_lt y.2.2)
  · simp only [rangeInclusionDep, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 验证和式的上界。 -/
theorem depLePow_3 (hN : K.LamLowDepData) : ∀ x : toLexA K dep, ∑ j, (depAux_5 K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => depLePow_6 hN y
  | .inr (β, false) => depLePow_4 hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 验证和式的上界。 -/
theorem depLePow_5 (hN : K.LamLowDepData) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : mat2 dep, ∑ j, (polyMvP K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.InrD.submatId β) = τ (G.InrD.submatId β)
    · simp only [polyMvP, if_pos hc]
      exact depLePow_4 hN (rangeInclusionLePow (hτ _))
    · simp only [polyMvP, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity
/-- 由线性关系推出幂的上界。 -/
theorem cardLeOne (hN : K.LamLowDepData) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.leTransOnePosLe]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring
/-- 由线性关系推出dep。 -/
theorem depAux_59 (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) : RangeInclusionDepDepData K dep τ where
  ringHomMembership_2 _ := oneLeRangeInclusion (hS.tau _)
  inlInjEqEq _ _ _ _ hi hi' h := topSubmatrixEq hi hi' h
  hDepNeInr β β' i := depNeInr β β' i
  hDepEqInl x := depEqInl_2 x.1 (Nat.le_of_lt_succ x.2.2)
  hDepEqAdd β i hi := depEqAdd_2 β i hi
  hDepEq_2 β i j hi := depEq_40 hS.tau β i j hi
  hDepEqTop β j := depEq_44 hS.tau β j
  lamBound_6 β i := depAux_60 hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change IntMetricSpaceMulActionDepClass.int (zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β))) = false
      cases rangeInc K τ (G.InrD.submatId β) <;> rfl
    | (_, true) => rfl⟩
  injectiveAux_2 := injectiveDep_2 hS.tau
  hDepEq ω := depEqZero_8 ω
  card := by
    obtain ⟨h1, h2, h3⟩ := cardBound_58 hN hS
    have dep131 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.hLe_4])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans dep131, h2.trans dep131, h3.trans dep131⟩
  size x := by
    have hzs := hN.logDetEqMax
    have hJA : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.valuePos_3.le (hN.powBd2 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.logDetEqMax.2.2.2.2.2)
        (Nat.cast_nonneg _)
    have hW : K.realAux_2 ≤ K.realAux_5 := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.realAux_2 ≤ K.realAux_5 + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.valuePos_8.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.realAux_5 = K.realAux_5 + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, hMatrixBound_9⟩ := cardBound_58 hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (sumLeCard_5 _ _ (depLePow_6 hN)).trans (cardLeOne hN hY)
    · exact (sumLeCard_5 _ _ (depLePow_3 hN)).trans (cardLeOne hN hI)
    · exact (sumLeCard_5 _ _ (depLePow_5 hN hS.tau ω)).trans (cardLeOne hN hMatrixBound_9)
end RangeInclusionDepDepData
/-- 由hN推出该结论。 -/
theorem depAux_33 : DepCondHeightTransferCond_3 := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact RangeInclusionDepDepData.depAux_59 hN hS
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)
/-- 改写后证明step的上界。 -/
private theorem sLeStep_4 {L : Type*} [CRL L] (c : ℝ≥0) (x : L2F L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [RMA.valEqZero3, L2F.stepEqBot]
    simp
  · rw [L2F.stepBd hc, zero_div]
    exact h
/-- 改写后证明APF.RMA.box的上界。 -/
private theorem sLeStep_3 {L : Type*} [CRL L] (x y : L2F L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ ((APF.RMA.box (x) (y))).step 0 := by
  have h := L2F.stepBd6 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h
/-- 用外延性验证和式至多为一。 -/
private theorem sumLeOne_2 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h
/-- 分情形证明G.wt恒等式。 -/
private theorem depInsert {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : InrD dep → ℝ≥0) (c : InrD dep) (s : Finset (InrD dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, optionLeft2⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp
/-- 用归纳法证明所需的y存在。 -/
private theorem sLeStep_5 {A : SmMask} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : RealDep A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → sm16}
    {w : mat2 dep → 𝒜 → A.psIdl} (hR : MonoSubgroupEquivLocBotData K F w) (hfr : ∀ P, MatrixCond_2 P w) (x : InrD dep → A.M.F)
    (r : InrD dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.ssrMvP F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (InrD dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.ssrMvP F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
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
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(APF.RMA.box ((r c : ℝ≥0) • x c) (y)), ?_, fun S hS' => ?_⟩
    · rw [depInsert (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact sLeStep_3 _ _ (sLeStep_4 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))
/-- 由线性关系推出和式至多为一。 -/
private theorem depLeOne {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : InrD dep → ℝ≥0) (α : mat2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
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
set_option maxRecDepth 4096 in
/-- 分情形证明DepCondCond_16。 -/
theorem depMatrix_2 : DepCondCond_16 := by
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
  have hPowEqLeTrans_18 : Fintype.card (InrD dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardEqBy_60.trans (Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num)))
  let r : InrD dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNpos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.tiA 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hstepA⟩ := sLeStep_5 hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.tiA 60) (hN.valPos4 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hPowEqLeTrans_18)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 t) (V.x 0 t) (K.tiA 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have isIntegralAux_183 := hR.smul _ _ _ _ _ N hxt
    have evalEqZero_3 : K.S.GradedFam a.F ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hN).2 a.F a.wittVec4 a.hElimGt hMatrixBound_9).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (liouvilleAux_3 K hN a.F _ _ _ _ _ _ _ _ _ _ _ evalEqZero_3 isIntegralAux_183 hy (by norm_num) (by norm_num)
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
    set u := K.tiA 10 with hu
    have hu1 : 1 ≤ u := hN.oneBound_7 (by norm_num)
    have hlam : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.powEq_4 (a := 10) (i := 0) (j := 10) rfl, RealDep.LamLowDepData.lamEq_3]
    have hDepBound : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.mulLeLam
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : mat2 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hlam]
        have hQ := hN.starPos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hMulEq_110 : (N : ℝ) * K.tiA 60 = K.tiA 40 := by
      rw [hXEq_2, Nat.cast_pow]
      exact hN.powEq_4 (a := 20) rfl
    have hPowEqPowEq_5 : (K.Q : ℝ) ^ 15 * K.tiA 40 = K.tiA 25 := hN.powEq_4 (a := 15) rfl
    have hUnivEqHcard : (Fintype.card (InrD dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardEqBy_41
    have hE : ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.tiA 60 + 1) ≤
        K.tiA 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hMulEq_110, ← hPowEqPowEq_5]
      have := mul_le_mul_of_nonneg_right hUnivEqHcard (by linarith [hN.valPos4 40] : (0 : ℝ) ≤ K.tiA 40 + 1)
      linarith
    have hOrderBound : K.tiA 40 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
    have memComplSingletonIff_5 : K.tiA 25 ≤ u := hN.powLeLeOneInvPosLe (by norm_num)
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
      have hLogEqHdist : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          valLtOne K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.tiA 60 + ((Finset.univ : Finset (InrD dep)).card : ℝ) * (N * K.tiA 60 + 1) +
            1) := by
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
    have hvalAux : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.subMemL 0 (Pi.single b 1) 0) := by
      change A.cardPos2 (a.mv 0) _ = _
      rw [a.exFilter]
      exact A.arActA.one Unit _
    rw [hvalAux] at h
    have hl : (0 : ℝ) ≤ (V.subMemL 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.subA 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M43863 -/
/- 分析素数处的局部对数次数与像缺损。 -/
section
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam Matrix
namespace MatrixSubCond_4
/-- 化简后证明Function.Injective。 -/
theorem injectiveMulVec_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {g : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) : Function.Injective g.mulVec :=
        fun x y h => by
  have := congrArg s.mulVec h
  simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
  exact smul_right_injective _ hc this
/-- 用外延性验证乘积为一。 -/
theorem mulEqOne_67 {F : Type} [Field F] [CharZero F] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * g = c • 1) :
    ((c : F)⁻¹ • matZ F s) * matZ F g = 1 := by
  have hmul : matZ F s * matZ F g = (c : F) • 1 := by
    calc matZ F s * matZ F g = matZ F (s * g) := (Matrix.map_mul (f := Int.castRingHom F)).symm
      _ = (c : F) • 1 := by
        rw [hs]
        ext i j
        simp only [matZ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc), one_smul]
end MatrixSubCond_4
/-- 由线性关系推出MatrixSubCond_4。 -/
theorem evalDistinctMulLeMulOfNonnegLeft (zero : DegSubCond) : MatrixSubCond_4 := by
  intro A ι κ _ _ _ g s c q S hS hc hs hq
  have himgAux := A.dg.evalNe g S hS (MatrixSubCond_4.injectiveMulVec_2 hc hs)
  have diffExp := mul_le_mul_of_nonneg_left (MatCalculus.logBd122 hq) (FMS.valNonneg5 S)
  rw [addLeCard, SMS.Sub.comapSmEqBot (MatrixSubCond_4.mulEqOne_67 hc hs), inf_bot_eq, (zero A).1]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
namespace SubMatrixCond_2
/-- 用外延性验证arAct恒等式。 -/
theorem arithActionEqInl_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : arAct W (matZ R (projLeftMat ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arEqSum, matZ, projLeftMat]
/-- 用外延性验证arAct恒等式。 -/
theorem arithActionMatrix_4 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type}
    [Fintype κ]
    (x : κ → W) : arAct W (matZ R (inclRightMat ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [arEqSum, matZ, inclRightMat]
/-- 用外延性验证交恒等式。 -/
theorem submSystemEq_41 (A : SmMask) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ SMS.Sub.comap (matZ A.F (projLeftMat ι κ)) (⊥ : A.M.Sub ι) =
      SMS.Sub.directSum (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) := by
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.sysActIff, SMS.Sub.dirIffInl, SMS.Sub.subEqBot3,
    Submodule.mem_bot, arithActionEqInl_2, arithActionMatrix_4]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x :=
      fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩
end SubMatrixCond_2
open SubMatrixCond_2 in
/-- 由线性关系推出SubMatrixCond_2。 -/
theorem cutDirectSumSubms : ∀ (_ : DegSubCond), SubMatrixCond_2 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have hkerAux := A.dg.directSum (⊥ : A.M.Sub ι) (X.comap (matZ A.F (inclRightMat ι κ))) (SMS.GeneratedBy.bot ι)
      (SMS.GeneratedBy.comap _ hX)
  rw [(zero A).1] at hkerAux
  rw [addLeCard, submSystemEq_41, hkerAux]
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BigOperatorsLam
variable {A : SmMask} {ι κ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
/-- 用外延性验证arAct恒等式。 -/
private theorem arHom (x : ι → A.M.W) :
    arAct A.M.W (matZ A.F (inclRightMat κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [arEqSum, inclRightMat]
/-- 逐点验证K.map恒等式。 -/
private theorem matrixEqSub_2 (K : A.M.Sub ι) : K.map (matZ A.F (inclRightMat κ ι)) =
    (⊥ : A.M.Sub κ).directSum K :=
  SMS.Sub.aEqB fun y => by
    simp only [SMS.Sub.specIffTop, SMS.Sub.dirIffInl, SMS.Sub.subIff3, arHom]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl
omit [Fintype ι] [Fintype κ] in
/-- 用外延性验证matZ恒等式。 -/
private theorem matrixEq_475 (q : ℤ) (t : Matrix κ ι ℤ) : matZ A.F (q • t) =
    (q : A.F) • matZ A.F t := by
  ext
  simp
/-- 用外延性验证乘积为一。 -/
private theorem matrixEqOne_76 [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRightMat κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply]
/-- 逐点验证交恒等式。 -/
private theorem submSystemEqBot_7 {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ SMS.Sub.comap (matZ A.F (q • inclRightMat κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => SMS.Sub.subIff3.2 ?_
  have h := SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hx.2)
  rw [matrixEq_475, actE, arHom] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)
/-- 逐点验证A.B.globalDefect恒等式。 -/
private theorem matrixEqLog_5 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) {q : ℤ} (hq : q ≠ 0)
    (K : A.M.Sub ι) :
    A.B.globalDefect (q • inclRightMat κ ι) K = FMS.rank K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FMS.rank (K.map (matZ A.F (inclRightMat κ ι))) = FMS.rank K := by
    rw [matrixEqSub_2, FMS.rank_directSum, FMS.rank_bot, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.localReal ℓ (q • inclRightMat κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FMS.rank K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K matrixEqOne_76, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FMS.valNonneg5 _)), mul_assoc]
  rw [NumberFieldPrimesPlaceDegData.globalDefect, funext term, ((hasInt q).mul_right (FMS.rank K)).tsum_eq,
      mul_comm]
/-- 整理多项式得SubMatrixCond。 -/
theorem submSystemSub_15 (smul : PrimesMatrixCond_5) (split : PrimesMatrixCond_8) (zero : DegSubCond) : SubMatrixCond := by
  intro A ι κ _ _ K q hK hq
  rw [addLeCard, submSystemEqBot_7 hq, matrixEq_475,
      SMS.Sub.smulSmulEq (Int.cast_ne_zero.2 hq).isUnit,
    matrixEqLog_5 smul split hq, matrixEqSub_2, A.dg.directSum _ _ (SMS.GeneratedBy.bot κ) hK, (zero A).1,
    (zero A).1]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperators.ElimCondValuationCond
end
end
end
