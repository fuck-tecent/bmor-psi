import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ArtinHasseExponentials2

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

/- P.M25296 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
open Matrix
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
namespace CardCond_9
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentAux_13 {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have hvAux : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hvAux) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]
variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]
/-- 定义inlInr_103的取值规则。 -/
def inlInr_103 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then natDeg w' β (k β') else 0
/-- 以求和定义shift。 -/
def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l
omit [DecidableEq ι] in
/-- 整理多项式得natDeg恒等式。 -/
theorem shiftEqInl (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    natDeg u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * natDeg u α (k β) := by
  simp only [natDeg, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring
/-- 逐点验证TopBotCond。 -/
theorem shiftGt_3 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, natDeg w α (k β) = 0) (i : ι) :
    TopBotCond (shift k i) (Sum.elim w w') fun α => inlInr_103 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, natDeg (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [shiftEqInl]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [natDeg, Fintype.sum_sum_type, inlInr_103]
    · rw [shiftEqInl]
      simp [natDeg, Fintype.sum_sum_type, Fintype.sum_prod_type, inlInr_103, mul_comm]
/-- 用外延性验证MatrixCond_2。 -/
theorem matrixCondInlInr {A : SmMask} (P : A.prodMes) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ) (hw : MatrixCond_2 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det)) :
    MatrixCond_2 P (inlInr_103 (ι := ι) w w' k) := by
  set f : A.psIdl →+* ResGeo.PFC P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hdetAux : (Matrix.of fun β β' => f (natDeg w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => natDeg w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => natDeg w' β (k β')) =
        Matrix.of fun β β' => f (natDeg w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linearIndependentAux_13 (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw hdetAux
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [inlInr_103]
  · simp only [Matrix.of_apply, inlInr_103, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp
variable {n : ℕ}
/-- 定义inlInr_93的取值规则。 -/
def inlInr_93 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0
/-- 定义inlInr_108的取值规则。 -/
def inlInr_108 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0
/-- 逐步推得和式的上界。 -/
theorem inlInr_95 {A : SmMask} (S : SubRead A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : ArithAllDegreesFormCond_12) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.hValueNonneg_3))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, inlInr_93 a i) (.inl α, j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  have h2 : ∀ i β j, |((∑ i' : Fin N, inlInr_93 a i') (.inr (i, β), j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg
/-- 化简后证明TopBotCond。 -/
theorem elimGt_14 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    TopBotCond (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (inlInr_103 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [natDeg, Fintype.sum_sum_type, inlInr_103]⟩
/-- 由h.1推出S.MatrixCondZModCond。 -/
theorem botAux (arithElimInr_2 : Arithmetic.E.NeZeroSubmCond_2) {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.prodMes}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → sm16} {w : σ → 𝒜 → A.psIdl}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.MatrixCondZModCond P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (arithElimInr_2 _ _ _ _ _ hE hp)).trans he⟩
set_option maxRecDepth 4096 in
/-- 清分母后证明幂的上界。 -/
theorem topEqLam {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) :
    100 ≤ L.ε ∧ L.S.lamBinEnt ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2 ≤ L.μ₁ := by
  obtain ⟨⟨hU, hn0Aux, hnU⟩, ⟨hlam, -, realAux_51⟩, -, hZeroLeLogHeight, ⟨hByEq_2, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have U1Core : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have U0A : (0 : ℝ) < L.U := by linarith
  have instIsUltrametricDistMatrix : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast hnU
  have lamEqInl : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hlam
  have primrecAux_3 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos U0A 5]
  have J0A : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.bGt.nonneg
  have hOneLeEq : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hMap_41 := pow_pos U0A 5
  have submonoidAux_8 := pow_pos U0A 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LiftData.ε, le_div_iff₀ hMap_41]
    linarith
  · have hmgCore : L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.lamBinEnt ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        rw [SubRead.lamBinEnt]
        have : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hOneLeEq (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have getAux_2 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lamEqInl
      have e3A : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have e4 : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
      have e5 : 0 ≤ L.S.lamBinEnt := by rw [SubRead.lamBinEnt]; positivity
      calc L.S.lamBinEnt * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 submonoidAux_8.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right e3A J0A
    rw [LiftData.h, le_div_iff₀ submonoidAux_8]
    exact hmgCore
  · rw [LiftData.top, LiftData.h]
    field_simp
  · rw [LiftData.h]
    positivity
  · rw [LiftData.ε]
    field_simp
  · nlinarith
  · have szpiro_3 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have hMap_56 := pow_pos U0A 14
    have NumberFieldIsCMCond := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right szpiro_3 NumberFieldIsCMCond).trans hJ2
    rcases le_or_gt L.S.lamBinEntropy_2 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hMap_56.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2) ≤ (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 := by
        rw [e]
        nlinarith [mul_pos hMap_56 h]
      nlinarith
/-- 由多项式不等式推出指数的上界。 -/
theorem expBound_94 {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hValueNonneg_30, hN, -⟩, -⟩ := hL
  have U1Core : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have submoduleMatrix : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have szpiro_3 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hMap_41 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqBy_312 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hValueNonneg_30])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩
/-- 由线性关系推出所需的g存在。 -/
theorem existsSubgroupEquivSubm {A : SmMask} {n : ℕ} {L : LiftData A n} (hL : L.FieldEqSubmatrixCond) (shiftAux_6 : SubmFamCond)
    (unfoldLeTrans : Arithmetic.E.SubmCond_30) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → sm16) (V : Fin N × σ' → sm16)
    (elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : APF.Ultralimits.sgEquiv, saMvP (submAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have hCardEqBy_63 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, unfoldLeTrans _ _ _ hg fun l v => v (.inl l)⟩)
    ((shiftAux_6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimAux_171).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v hvAux α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := hvAux _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have e3A : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, e3A]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right hCardEqBy_63 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp
/-- 改写后证明S.MatrixCondZModCond。 -/
theorem elimInlInr (typCond_2 : TypCond_2) (lamAux_85 : SubmDecCond) {A : SmMask} {n : ℕ} {S : SubRead A n}
    {P : A.prodMes} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → sm16} (hZImpl : ∀ l, ResGeo.Loc (Z l))
    (V : Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (hkerAux : ∀ α β, natDeg w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : APF.Ultralimits.sgEquiv) (hrep : S.MatrixCondZModCond P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDeg w' β (k β')).det))
    (hoff : saMvP (submAux_21 g Z) (eNNRealId (shift k i) (Sum.elim Z V)) p') :
    S.MatrixCondZModCond P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g • y) e (p - p') := by
  classical
  have hfr : MatrixCond_2 P (inlInr_103 (ι := Fin N) w w' k) := matrixCondInlInr P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (lamAux_85 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' hZImpl hoff (shiftGt_3 w w' k hkerAux i)
  have hs := ((typCond_2 S P (inlInr_103 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (inlInr_93 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [inlInr_93]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [inlInr_93, this]
/-- 逐步推得S.MatrixCondZModCond。 -/
theorem inlInrInl_2 (typCond_2 : TypCond_2) (arithElimInr_2 : Arithmetic.E.NeZeroSubmCond_2) {A : SmMask} {n : ℕ}
    {S : SubRead A n} {P : A.prodMes} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → sm16) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.MatrixCondZModCond P Z (inlInr_103 w w' k) (∑ i : Fin N, inlInr_93 a i) x e p)
    (hgd : valLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.MatrixCondZModCond P Z (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hEImpl := arithElimInr_2 _ _ _ _ _ hE hp
  have bGt := typCond_2 S P (inlInr_103 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.mvPEqEval (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E :=
    (bGt.sub (τ := σ) Sum.inl (inlInr_108 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [inlInr_108]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E)
        ≤ dist (A.reduceFil P x) (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E) +
          dist (S.mvPEqEval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E)
            (S.mvPEqEval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hEImpl) (by rw [(bGt.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl
end CardCond_9
open CardCond_9 in
/-- 逐点验证该结论。 -/
theorem cardCond_10 : TypCondCardCondCond_3 := by
  intro parAux_21 fderivAux_19 typCond_2 lamAux_85 shiftAux_6 hclosedAux onePtD A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c epAux_3 hσ'
    hkerAux hdetAux hDetEq_2 hk liftAux_39 Z hZImpl
  obtain ⟨y, hShift_5, hShift_7⟩ := liftAux_39 Z hZImpl
  obtain ⟨-, -, -, -, unfoldLeTrans, -, -, hShift_4, derivationDetLaw, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithElimInr_2, -, arithAux_377, -, -⟩ := Arithmetic.E.arithElimInr
  obtain ⟨hε, hmgCore, htop, hh, hMulNonnegEq_2, hκ, hμ⟩ := topEqLam hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have htrAux : L.S.algIndepEqZero ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have inlInr : 0 < N := hN ▸ pow_pos (by have := hL.arithAllDegreesFormLe.1; omega) _
  have real33 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose mvPolyAux_205 hIndepEqMono_2 using hZImpl.1
  have submSize_26 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion mvPolyAux_205 : Finset MAI) : Set MAI) := fun l =>
    (hIndepEqMono_2 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem mvPolyAux_205 (Finset.mem_univ l)))
  obtain ⟨V, I', disjointAux_23, hV⟩ := hShift_4 (τ := Fin N × σ') (Finset.univ.biUnion mvPolyAux_205) fun _ => L.x
  have elimAux_171 : LocMes (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := derivationDetLaw Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV disjointAux_23 (fun _ _ _ _ => rfl) submSize_26 hZImpl
      (fun _ => le_rfl) (ResGeo.ExpDep.valEqZero26 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → sm16) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact arithAux_377 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add epAux_3.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨hExpBoundHcard, matrixAux_956⟩ := expBound_94 hL hcard
  have hfam := (shiftAux_6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimAux_171).1 L.S
    (by rintro (l | m); exacts [epAux_3.exists_ne_zero_ne_one l, le_rfl])
  choose g hoff using existsSubgroupEquivSubm hL shiftAux_6 unfoldLeTrans z k Z V elimAux_171 hσ' hk
  have hunit := (parAux_21 L.S).unit _ (L.J ^ 2) hdetAux hDetEq_2
  have hgood : L.S.EvalGtNcard (c * L.μ₁ + 2 * L.J ^ 2) fun P => MatrixCond_2 P (inlInr_103 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.MatrixCondZModCond P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (parAux_21 L.S).mono ((parAux_21 L.S).and hShift_7 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨matrixCondInlInr P w w' k hrep.1 hu, fun i => ?_⟩
    exact elimInlInr typCond_2 lamAux_85 hP hZImpl.1 V w w' k hkerAux a y _ _ _ i (g i) hrep hu (hoff i)
  have hAddEq_114 : ∀ i, A.FamInter L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨hShift_5.1.valStrictBd _, TransIsLtOne.mapTopBot hShift_5.2.1 _, (A.actAbsEq _ hShift_5.1).trans_le hShift_5.2.2⟩
  have hUnivEqHcard : Fintype.card (Fin N) * L.ρ ≤ L.S.ratFuncSubmodule := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.arithAllDegreesFormLe.1; omega)
      (by norm_num))) hL.low.1
  have hstepA : D + c * L.h + L.S.lamBinEnt ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast epAux_3.logLeRk
    have hU2Core : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have hPowEqPowLePowRight_110 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := epAux_3.ht
    rw [htop] at this ⊢
    nlinarith
  have hTopEqPosOfNeZero : 0 ≤ L.top := by rw [htop]; positivity
  have hDEqRange : ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) ≤ L.S.TrdegOverCondition := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, real33]
    have hPowEqPowLePowRight_20 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.lamBinEnt) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left hstepA (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_20 hTopEqPosOfNeZero
      _ ≤ L.S.TrdegOverCondition := hL.low.2.1
  obtain ⟨x, hElimInlInr, hElimInlInr_2⟩ := hclosedAux L.S (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hAddEq_114 hUnivEqHcard hDEqRange hgood
  have hgd : valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := inlInr_95 L.S fderivAux_19 N a L.U (by exact_mod_cast epAux_3.sum)
    have h0 : 0 ≤ valLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [real33, mul_div_assoc', hMulNonnegEq_2]
        ring
      rw [e, real33]
      have hMap_42 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have U1Core : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ hMap_42, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast inlInr)
      (show 0 < L.ε / 5 by linarith)]
  have spanUniv_33 : L.S.SmBd (Sum.elim Z V) (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.algIndepEqZero + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) := by
    refine (parAux_21 L.S).mono hElimInlInr_2 (by simp) fun P hP hrep => ?_
    have h := inlInrInl_2 typCond_2 arithElimInr_2 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [matrixAux_956, hL.arithmeticOrder.1])
    refine botAux arithElimInr_2 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEnt) := hElimInlInr.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have hCardEqBy_49 : L.S.GradedFam (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := hfam P hP
    exact ⟨E, arithElimInr_2 _ _ _ _ _ hE hExpBoundHcard⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := epAux_3.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', hElimInl, hElimInl_2⟩ := onePtD L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.algIndepEqZero + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) (by exact_mod_cast inlInr) hElimInlInr.1 hD spanUniv_33 hCardEqBy_49 elimAux_171.1
    ((ResGeo.ExpDep.valEqZero26 fun ω ⟨α, h⟩ => h rfl).le.trans hL.arithmeticOrder.1.le)
    (elimGt_14 w w' k) epAux_3.card hsum
  have hErrBd : c * L.ε + L.S.algIndepEqZero + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [real33]
    push_cast
    linarith
  exact ⟨y', hElimInl, (parAux_21 L.S).mono hElimInl_2 hm fun P _ h => botAux arithElimInr_2 h hErrBd le_rfl⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M20900 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由线性关系推出L.x为正。 -/
private theorem completionEqPos (hU : L.FieldEqSubmatrixCond) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  linarith [hU.size.2.2.2]
/-- 由多项式不等式推出L.J至少为一。 -/
private theorem oneLeLam_4 (hU : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.arithAllDegreesFormLe.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := completionEqPos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]
/-- 由线性关系推出L.logA非负。 -/
private theorem logNonneg_7 (hU : L.FieldEqSubmatrixCond) : 0 ≤ L.logA := by
  unfold LiftData.logA
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [oneLeLam_4 hU])) (Nat.cast_nonneg _)
/-- 由多项式不等式推出L.SrLam。 -/
private theorem logAux_31 (hU : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.SrLam z a (L.S.κ * D + k' * L.logA) k := by
  refine ⟨hcard, hbig, ha, ?_, hk⟩
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have hJA := oneLeLam_4 hU
  have hValueNonneg_22 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hLeRflEq : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hValueNonneg_22 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.logA ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftData.logA
    have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hLeRflEq hInfinitePlaceEq_2.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftData.top
  nlinarith [mul_le_mul_of_nonneg_left hSigma hl]
/-- 由order推出和式的上界。 -/
private theorem cardLePow_24 (order : RankInjOnCond) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (cardIffValuationEq (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)
/-- 改写后证明MatrixCond_2。 -/
private theorem unfoldLinearIndependentUniqueIffGt (P : A.prodMes) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1
/-- 分情形证明和式恒等式。 -/
private theorem singleAux_25 (j : Fin n) :
    cardIffValuationEq (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [cardIffValuationEq]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [cardIffValuationEq, h', h]
/-- 由线性关系推出L.CosDist。 -/
private theorem mulGt_69 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (basicAux_2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.psIdl)) (fun _ => 0) 0 0).1
        unfoldLinearIndependentUniqueIffGt
    exact ((basicAux_2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := completionEqPos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleAux_25] at hl
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith
/-- 逐点验证L.CosDist。 -/
private theorem mulGt_47 (basic : BaseLiftCond) (basicAux_2 : MatrixCondCond_2) (hU : L.FieldEqSubmatrixCond)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.psIdl) (hδ : δ ≠ 0)
    (diffExp : normFinrank δ ≤ L.J) :
    L.CosDist (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := mulGt_69 basic basicAux_2 hU hB m hm
  have hx := completionEqPos hU
  have hdetAux : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((basicAux_2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hdetAux]; exact hδ) (by rw [hdetAux]; exact diffExp)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.psIdl)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2
/-- 逐点验证CardCondCond_13。 -/
theorem houseBasic : CardCondCond_13 := by
  intro house basic differentiableEq order move_coordinatePartition mvP4 basicAux_2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hHahnSeriesEq hOneEq_12 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := completionEqPos hU
  have hJA := oneLeLam_4 hU
  have hY0Aux : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hHahnSeriesEq
  have diffExp : normFinrank δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hcnt := hR.logLeRk
  have hW := mulGt_47 basic basicAux_2 hU hB (by omega) m hmn δ hδ diffExp
  have hbig : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.exists_ne_zero_ne_one l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardEqFinrank : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hLeTransEq_29 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hInfinitePlaceEqFinrank : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hok : L.SrLam (Sum.elim z fun _ : Unit => 3 * L.x) (cardIffValuationEq (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.logA) (c + 2) :=
    logAux_31 hU _ _ _ _ _ (by omega) hbig (cardLePow_24 order _ hLeTransEq_29 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hFinitePlaceEqLog := ((basicAux_2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hok hW
  have algMap147 : L.MatAlg (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine move_coordinatePartition L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hF1Core, hMap_2⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hF1Core l
    · rw [hMap_2 β]
      simp
  have hAddLeFoldl : L.ParTest (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hCardEqFinrank, hbig, hLeTransEq_29, hInfinitePlaceEqFinrank, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := mvP4 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (inlInr_4 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hAddLeFoldl hm1 algMap147
    hHahnSeriesEq hOneEq_12 hFinitePlaceEqLog
  have hrows : (inlInr_4 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftData.CosDist at hg
  rw [hrows] at hg
  have hdetAux : (Matrix.of fun b b' : Unit => natDeg (fun b => inlInr_4 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, natDeg, Fintype.sum_sum_type, inlInr_4]
  have hMulMemAdjoin :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hLogEq_166 := logAux_31 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (cardIffValuationEq (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hbig
    (cardLePow_24 order _ (fun β => hLeTransEq_29 _) hMulMemAdjoin) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := differentiableEq L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inr b))
    (cardIffValuationEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hLogEq_166 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    (by rw [hdetAux]; exact hδ)
    (by rw [hdetAux]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      cardIffValuationEq (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = cardIffValuationEq (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [cardIffValuationEq]
    · simp [cardIffValuationEq, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.CosDist (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => inlInr_4 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftData.CosDist
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := logNonneg_7 hU
    push_cast
    linarith
  have hupd : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateEqBy : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((basicAux_2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [natDeg, Fintype.sum_sum_type, inlInr_4]) hbig (by omega) hupd
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 化简后证明saMvP。 -/
private theorem arithAllDegreesForm_14 {𝒜 : Type} (Z : 𝒜 → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 逐点验证TopBotCond。 -/
private theorem rowGt_2 {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) :
    TopBotCond (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (IntMetricSpaceMulActionDepClass.int α))
      (fun _ : Unit => K.mvPIffEval σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp
/-- 分情形证明所需的y存在。 -/
private theorem pderivEqEval3 (typCond_2 : TypCond_2) (lamAux_85 : SubmDecCond) (lamAux_84 : DepMatrixDepCond) {A : SmMask}
    {n : ℕ} {K : RealDep A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
    (Z : σ × K.C → sm16) (z : σ → ℝ) (elimAux_171 : LocMes Z (K.filterAux_4 z) 0)
    (hsize : ∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.FamInter (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.tiA 90 * K.lam * K.J)) y ∧
      K.S.EvalGtNcard (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i t) y ((t : ℝ) * K.tiA 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : LocMes (fun I => Z (α, I)) (fun I => z α + cardAux_18 K.x I) 0 :=
    Arithmetic.E.inrE.unfoldMeasure Z (K.filterAux_4 z) 0 elimAux_171 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hlab, hD⟩, B, hB, hrep⟩ := hK.one (IntMetricSpaceMulActionDepClass.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hRangeEqBy_5, hHdist_2, hyDCore, hdist⟩ := A.suppLeDist hfin hlab.exComputableCase t
  refine ⟨y, ⟨hRangeEqBy_5, hHdist_2, hyDCore.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP logHt8 => ?_⟩
  have hframe : MatrixCond_2 P (K.mvPIffEval σ) := ((lamAux_84 K).1 σ).frame P
  have h1 : K.S.MatrixCondZModCond P Z (fun _ : Unit => K.mvPIffEval σ α) (Pi.single ((), j) 1) y₁ (K.tiA 90)
      (100 * K.π) := by
    have := (lamAux_85 K.S P _ _ _ _ _ _ hP (hrep P hP logHt8)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (arithAllDegreesForm_14 _) (rowGt_2 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (lamAux_85 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (lamAux_85 K.S P _ _ _ _ _ _ hP h2).opTgt y ((t : ℝ) * K.tiA 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (typCond_2 K.S P (K.mvPIffEval σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出乘积非负。 -/
private theorem smallBound {A : SmMask} {n : ℕ} {K : RealDep A n} (hN : K.LamLowDepData) {b : Bool} {z : ℝ}
    (h : K.CardAbs b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hValueNonneg_30, hLogLeAbcStatement, hW, hW2Core, hx⟩ := hN.logDetEqMax
  have hJA := hN.valuePos_3
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hJA.le (by norm_num)
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hJA.le (hN.oneLeLam 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.realAux_2 := by simpa [RealDep.CardAbs] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.realAux_5 + i * K.L := by
      simpa [RealDep.CardAbs] using h
    have hL := hN.valuePos_8
    have hSMembership_4 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiL : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hSMembership_4 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.powEq_14, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hJA.le (hN.powBd2 12) (hN.relLe (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have hPowEqDivNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA.le (hN.powBd2 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith
/-- 整理多项式得K.affHt恒等式。 -/
private theorem affineHeightEqSum {A : SmMask} {n : ℕ} (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [RealDep.affHt, Ultralimits.eNNRealLeMetric, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出HeightTransferCond_7。 -/
theorem hsizeHcard_2 : HeightTransferCond_7 := by
  intro parAux_21 typCond_2 lamAux_85 hclosedAux lamAux_84 A n K hK σ _ _ _ Z z a elimAux_171 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    pderivEqEval3 typCond_2 lamAux_85 lamAux_84 hK Z z elimAux_171 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with hXEq_2
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with hSubmCondEqMaxSubm
  have idealAbsNorm_17 : N ≤ K.Q ^ 16 := by
    rw [hXEq_2, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.addBd6
  have hPowEq_183 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast idealAbsNorm_17
  have hSizeLePow : 1 ≤ K.ρ₁ := hN.cardGt2.2.1
  have hk : 1 ≤ K.k := (hN.oneLePow 122).trans hN.nodes.1
  have hLeMulOfPosLeftEq_2 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have real33 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ idealAbsNorm_17
      _ = K.Q ^ 45 * K.ρ₁ := by rw [hSubmCondEqMaxSubm]; ring
      _ ≤ K.ρ₀ := hN.cardGt2.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.oneLePow 28) hSizeLePow
    have hQ := hN.hLe_4
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [hSubmCondEqMaxSubm, this]
    nlinarith
  have hJA := hN.valuePos_3
  have hL := hN.lamStrictBd
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.tiA 90 * K.lam * K.J
    with hCEqAdd
  have hMulEq_73 : ∀ i, A.FamInter R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have hSLeMul_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) =
      K.affHt z a + (∑ i, (a i : ℝ)) * (K.tiA 90 * K.lam * K.J) + N * K.S.lamBinEnt := by
    rw [affineHeightEqSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hCEqAdd, mul_add]
    rfl
  have hmgCore : (N : ℝ) * K.S.lamBinEnt ≤ K.J := by
    calc (N : ℝ) * K.S.lamBinEnt ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.lamBinEnt (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hPowEq_183.trans (hN.relLe (by norm_num)))
            (div_nonneg hJA.le (hN.powBd2 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.powBd2 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hLamEqBy_18 : (∑ i, (a i : ℝ)) * (K.tiA 90 * K.lam * K.J) ≤ K.tiA 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.tiA 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.tiA 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.valPos4 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.tiA 90) * K.lam * K.J := by ring
      _ = K.tiA 62 * K.lam * K.J := by rw [hN.powEq_4 (by norm_num : 90 = 62 + 28)]
  have hLogEq_14 : 100 * K.tiA 62 ≤ K.tiA 60 := hN.mulBoundAux_6 (by norm_num)
  have hmarkedCore : (100 : ℝ) ≤ K.lam := by
    have := hN.powLeF (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.powBd15
  have hLeRflEq_3 : 1 ≤ K.tiA 60 := hN.oneBound_7 le_rfl
  have formalMultilinearSeries_3 : 100 * K.J ≤ K.tiA 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.tiA 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this hJA.le
  have hDEqRange : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) ≤ K.affHt z a + K.tiA 60 * K.lam * K.J := by
    have h1 : 100 * (K.tiA 62 * K.lam * K.J) ≤ K.tiA 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right hLogEq_14 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [hSLeMul_2]
    linarith
  have htermA : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.addBoundPowPosLe
    obtain ⟨hz0Aux, hz2⟩ := smallBound hN (hsize i.1)
    have hκ := K.S.hValueNonneg_3
    exact mul_le_mul (mul_le_mul hj hN.zilberHeights.2 hκ hN.starPos.le) hz2 hz0Aux (by positivity)
  have affineHeightFinsupp : K.affHt z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affineHeightEqSum]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htermA i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.starPos; positivity)
  have hPowBd73 : K.affHt z a + K.tiA 60 * K.lam * K.J ≤ K.D₁ := by
    have hOneEq_13 : K.tiA 60 ≤ K.lam := (hN.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have pointsAux_17 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.powLeF (by norm_num)
    have h1 := hN.oneLeLam 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.tiA 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right hOneEq_13 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.cardGt2.2.2.1
    nlinarith
  have hByEq_95 : K.D₁ ≤ K.D₀ := by
    have hLeTransEq_24 : 0 ≤ K.D₁ := le_trans (by positivity) hN.cardGt2.2.2.1
    have hValueEqZero_15 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left hLeTransEq_24 hValueEqZero_15).trans hN.nodes.2.2.1
  have hMaxBound_2 : ∑ i, ((a i : ℝ) * c i + K.S.lamBinEnt) ≤ K.S.TrdegOverCondition := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.oneLeLam 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.matrixZModEqPow
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.valuePos_12.le h1
    linarith [hN.low.2.1]
  have isLtAux_6 : N * R ≤ K.S.ratFuncSubmodule :=
    (real33.trans hLeMulOfPosLeftEq_2).trans ((Nat.le_mul_of_pos_left _ (hN.oneLePow 200)).trans hN.low.1)
  have hDepGtEq : K.S.EvalGtNcard (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => MatrixCond_2 P (K.mvPIffEval σ) ∧
      ∀ i, K.S.MatrixCondZModCond P Z (K.mvPIffEval σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.tiA 90 + 2)
        (100 * K.π) := by
    have := (parAux_21 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (parAux_21 K.S).mono this le_rfl fun P _ hP =>
      ⟨((lamAux_84 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨hSingle_5, hSingle_6, hxD⟩, hSingle_7⟩ := hclosedAux K.S Z (K.mvPIffEval σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.tiA 90 + 2) (100 * K.π) _ hMulEq_73 isLtAux_6 hMaxBound_2 hDepGtEq
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at hSingle_7
  have hErrBd : ∑ i, ((a i : ℝ) * K.tiA 90 + 2 + K.S.algIndepEqZero) ≤ K.tiA 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.tiA 90 + 2 + K.S.algIndepEqZero) =
        (∑ i, (a i : ℝ)) * K.tiA 90 + N * (2 + K.S.algIndepEqZero) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← hXEq_2]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.tiA 90 ≤ K.tiA 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.valPos4 90).le).trans_eq
        (hN.powEq_4 (by norm_num : 90 = 62 + 28))
    have hOneBound_25 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hSizeLePow)).trans hN.cardGt2.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hOneBound_25)
    have h6Aux := hN.cardGt2.2.2.2
    have hPowEq_130 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.relLe (by norm_num)
    have htrAux : 0 ≤ K.S.algIndepEqZero := Real.sqrt_nonneg _
    have hPowBound_4 : (N : ℝ) * (2 + K.S.algIndepEqZero) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul hPowEq_183 (by linarith [hN.oneBound_26]) (by positivity) (hN.powBd2 16).le
    have := hN.valPos4 62
    linarith
  have hByEq_2 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.lamBinEntropy_2 ≤ K.μ := by
    have hμ := hN.valueNonneg_10
    have hAlgNeZero := hN.lamBinEntropy_2.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hPowEq_183 (div_nonneg hμ (hN.powBd2 20).le)).trans_eq
        (hN.powEq_15 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.powBoundAux_20 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2 := mul_le_mul_of_nonneg_right hPowEq_183 hAlgNeZero
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.powLeF (by norm_num)
    have h5 := hN.lamBinEntropy_2.2.1
    have h6Aux : 100 * ((K.Q : ℝ) ^ 16 * K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 := by
      have := mul_le_mul_of_nonneg_right h4 hAlgNeZero
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := hSingle_7
  refine ⟨x, ⟨hSingle_5, hSingle_6.mono real33, hxD.trans (hDEqRange.trans hPowBd73)⟩,
    ⟨⟨hSingle_5, hSingle_6.mono (by rw [one_mul]; exact real33.trans hLeMulOfPosLeftEq_2), ?_⟩, B, ?_, fun P hP logHt8 => ?_⟩,
    hxD.trans hDEqRange⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (hDEqRange.trans hPowBd73)).trans hByEq_95
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right hByEq_2 (zero_le_one.trans A.one_le_dim))
  · obtain ⟨hfr, hd⟩ := hq P hP logHt8
    refine ⟨hfr, fun E hE => (hd E ?_).trans hErrBd⟩
    simpa using hE
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M15563 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeExp {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (localHeight x) := by
  unfold localHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
/-- 改写后证明MatrixCond_2。 -/
private theorem matrixCondGt_3 {A : SmMask} {C : Type} (ω : C → A.psIdl) (h : ∃ b, ω b = 1)
    (P : A.prodMes) : MatrixCond_2 P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1
/-- 由多项式不等式推出指数的上界。 -/
private theorem evalLeMax {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (cardFinset : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e3A : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have e4 : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have e5 : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [e5, e4]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith
/-- 用归纳法证明L.CosDist。 -/
private theorem elimGt_35 (cardFinset_4 : NumberFieldExpCond_2) (cardFinset_2 : BaseCardCond) {A : SmMask} {n : ℕ}
    (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (hJA : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (realAux_118 : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (hDU : 4 * D ≤ L.U * L.J)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have hByEq_244 : localHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have isCM4 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k succAux_15 =>
    intro hk
    have hValueEqZero_15 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have hLogEqBy_96 : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) isCM4
      linarith
    have hValueEqZero_19 : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) isCM4
      linarith
    have h := cardFinset_2 L hU hbase (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [hcardS]; omega, hbig, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg hLogEqBy_96]; linarith, by omega⟩
      (by rw [hcardS]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero hByEq_244 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (succAux_15 (by omega))
    · have hupd : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [hupd] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [smE] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [natDeg, inlInr_4, Pi.single_apply, phaseAux]
/-- 由整数约束推出L.CosDist。 -/
private theorem addGt_178 (cardFinset_3 : MatrixCondCond_2) {A : SmMask} {n : ℕ} (L : LiftData A n)
    (hU : L.FieldEqSubmatrixCond) {H T : ℝ} (G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.psIdl) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (hbig : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.CosDist (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have mulLeAdd := ((cardFinset_3 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((cardFinset_3 L hU _ _ _ _ _).2 mulLeAdd).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [natDeg, Fintype.sum_sum_type, inlInr_4])
    hbig (by rw [hcardS]; omega) (by intro; simp; omega) (by simp; omega)
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_652 {A : SmMask} {n : ℕ} (L : LiftData A n) (hU : L.FieldEqSubmatrixCond) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have h6Aux : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨hSigma, by exact_mod_cast hU.arithAllDegreesFormLe.2.1, by exact_mod_cast hU.arithAllDegreesFormLe.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0
/-- 用归纳法证明该结论。 -/
theorem hcardPowBound : CardCondHeightTransferCond := by
  intro cardFinset_4 argumentAux_35 cardFinset_5 matrixCond_92 cardFinset_2 argumentAux_25 cardFinset_3 A n L hU H T G c₀ hScEqBy C _ _ ω z honeA
    hω hcard hxz hzJ
  obtain ⟨hSigma, hn1, hnU, hUx, hJx, hPowEqBy_27⟩ := powBoundAux_652 L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have hJ0Aux : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have hFLNePoly : 0 ≤ logFinrank_2 A.F := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.2.1
  have hSizeEq : 4 * H ≤ L.J := hScEqBy.size.1
  have hT0Aux : 0 ≤ T := hScEqBy.size.2.1
  have hMap_7 : 4 * ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T) ≤ L.J :=
    hScEqBy.size.2.2.1
  have hdSCore : 0 ≤ (n : ℝ) ^ 5 * logAux_4 A.F := mul_nonneg (by positivity) hScEqBy.size.2.2.2
  have hn0Aux : 0 < n := hU.arithAllDegreesFormLe.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := hScEqBy.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have hMaxEqMaxLe : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [hScEqBy.count.2]
  have hAddEqAddComm : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have e12Core : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have hcardS : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have cardAux_137 : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have maxNonnegative_9 : ∀ I : Finset (Fin G.r), L.x ≤ smE L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (cardAux_137 I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (cardAux_137 I) hx0
    unfold smE
    nlinarith
  have hbig : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (smE L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [maxNonnegative_9 I, hxz]
  have hByEq_244 : localHeight (1 : A.psIdl) ≤ L.J := by
    have h1 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [hAddEqAddComm]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (cardFinset_3 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (matrixCondGt_3 ω honeA)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hjR : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := argumentAux_25 L hU G c₀ hScEqBy (j + 1) hj
    rw [e12Core] at hX
    have hJLeM : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T with hE
    set logFinrank_13 := L.J - z - logFinrank_2 A.F - T - (4 * (G.r : ℝ) + 3) * L.x with hGerm
    have hAddEqMulNonneg_2 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have hPowEq_223 : L.U ^ 15 * L.x ≤ logFinrank_13 := by linarith
    have hMulEq_127 : logFinrank_13 ≤ 2 * L.J := by linarith
    have cardFinset : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have hZAux := cardFinset_5 L hU (smE L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => phaseAux G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      logFinrank_13 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.psIdl) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : localHeight ((N : A.psIdl) * ω b) ≤ logFinrank_13 + logFinrank_2 A.F := by
            have h1 := (cardFinset_4 (N : A.psIdl) (ω b)).2.2.1
            have h2 := (cardFinset_4 (1 : A.psIdl) 1).2.2.2.2.2.2.1 N logFinrank_13 (by linarith [hPowEq_223]) hN
            linarith [hω b]
          exact evalLeMax (hwt I) ((houseLeExp _).trans (Real.exp_le_exp.mpr hlh)) hGerm cardFinset
            (by linarith) (cardAux_137 I)
        · have h1 : natDeg (fun _ : Unit => phaseAux G.s ∅) α c = (N : A.psIdl) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have real56 := mul_le_mul_of_nonneg_right hnU hJ0Aux
    have hMulLeMulOfNonnegRightEq_32 := mul_le_mul_of_nonneg_right hn1 hJ0Aux
    have hLogEqBy_288 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right hjR hJ0Aux]
    have hEEq_2 : z + E ≤ L.J / 2 := by linarith
    have hAddEqMulNonneg_10 : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have hPowEqLtTwoPowSelf_2 : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) hEEq_2 (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((cardFinset_3 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, hbig, ?_, ?_, ?_⟩
      · rw [hcardS]
        omega
      · refine ((argumentAux_35 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have hInfinitePlaceEq_2 : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.logA ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold LiftData.logA
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg hLogEqBy_288 hAddEqMulNonneg_10)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extAux := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold LiftData.top
        linarith
      · omega
    have hLogNonneg_4 : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg hLogEqBy_288 hAddEqMulNonneg_10
    have hSphereMem := matrixCond_92 L hU (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (inlInr_4 (fun _ : Unit => phaseAux G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) logFinrank_13
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [hcardS]; omega, hbig,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg hLogNonneg_4]; exact hDs, by omega⟩ rfl hZAux hPowEq_223 hMulEq_127 hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at hSphereMem
    have hDj : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * logAux_4 A.F + T) +
        (j : ℝ) * (z + E) - logFinrank_13 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [hGerm, hE]
      push_cast
      ring
    have hAddEq_304 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      (add_nonneg) (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hlowAux := elimGt_35 cardFinset_4 cardFinset_2 L hU G hScEqBy.base.1 ω z _ _ j (by omega) hbig hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [hDj]; exact hAddEq_304)
      (by linarith) hSphereMem j le_rfl
    have hvar := addGt_178 cardFinset_3 L hU G ω z _ _ j (by omega) hbig hj (by omega) hlowAux
    have hsub := ((cardFinset_3 L hU _ _ _ _ _).2 hvar).2.1
    refine ((cardFinset_3 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have hPowBound_74 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at hDj ⊢
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
