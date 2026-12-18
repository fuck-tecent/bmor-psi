import Conjectures.Goldbach.AlreadFourTerm.Abc.HeightTransfer
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M99558 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
def DepSubmodCond (X : mat7) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (sm6 (IhCases ι V) × sm6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p)
      (ζ : Ultralimits.BotCases W n) (σ : ℝ) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ relDep s ζ E σ ∧ ∀ q ∈ 𝒲,
        |RLat.rel (sub4 s ζ E σ y q.1) (sub4 s ζ E σ y q.2) - relDep s ζ E σ * comapA p dep (s.N * σ) y q.1 q.2|
          ≤ η * relDep s ζ E σ
def DepMatrixCond_7 (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (MatrixDepTightData dep X R τ)
def ArithCond_154 (X : mat7) : Prop := (∀ R : UFTopUnif, 0 < R.n → Nonempty (PPM.FSF X R)) → DepMatrixCond_7 X
def DepSubmodCond_2 (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → unifOnA) (𝒲 : List (sm6 (IhCases ι V) × sm6 (IhCases ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, NatAbsMin R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.ForAllA (IhCases.SrLam k) ∧ q.2.ForAllA (IhCases.SrLam k)) → 0 < η →
    ∃ s : UFRep, ∀ᶠ p in R.filterPrimes, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |RLat.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * comapA (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def ArithCond_145 (X : mat7) : Prop := DepSubmodCond X → DepSubmodCond_2 X
def toNatAux_3 {ι V : Type} (Y : V → ι → unifOnA) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat
def DepSmallCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : MatrixDepTightData dep X R τ) (s : UFRep)
    (k : ℕ) {V : Type} (Y : V → ι → unifOnA) (o : V) (small : Set V) (r : SmRules ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, NatAbsMin R τ (Y v)) → Y o = 0 → (∀ v ∈ small, LogMaxCond R (Y v)) →
    r.S.ForAllA (IhCases.SrLam k) → (r.K o).ForAllA (fun a => a.SrLam k ∧ a.saA small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (valSr.fin (toNatAux_3 Y r.z f.ϖ)).SrLam R ∧
      0 < (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R ∧ 2 * (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).LinearIndependentCond_2 R (.fin (toNatAux_3 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        RLat.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (valSr.fin (toNatAux_3 Y r.z f.ϖ)).depth R * f.g *
        (RLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          RLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum
def PrimeValCond (T : FinRules) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J
def ValCond_31 (T : FinRules) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ intHt (M i) ≤ T.k * J i) → ∃ i, PrimeValCond T (J i) (y i) (M i)
def ValCondCond_2 (X : mat7) : Prop := DepMatrixCond_7 X → DepSubmodCond_2 X → DepSmallCond X → ∀ T : FinRules, T.ArBd → ValCond_31 T
end Arithmetic.G
end
end
/- P.M60705 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)
private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
private theorem equivFinE (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := dep) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := dep) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)
private theorem depGtZMod (hB : DepNeZeroDep) (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) {s : UFRep} {σ : ℝ}
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {k : ℕ} {V : Type} (y : V → ι → ℤ)
    (a : IhCases ι V) (ha : a.SrLam k) :
    (depAux_50 d ok hCutEqMin h).Pair ((UFRep.S dep s (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y a) := by
  cases a with
  | t z T θ =>
    obtain ⟨l, hl⟩ := ha.1
    refine .inl ⟨fun l => (((y z l : ℤ) : ZMod (p ^ n)).val : ℤ), T, θ * P.N,
      ⟨⟨(l, 0), (hDepPos_3 l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, hB.depE7 d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ _ T θ, ?_⟩
    change PPM.WCP.natEqPoly p dep _ P.N _ = PPM.WCP.natEqPoly p dep _ P.N _
    rw [hB.depE15 (n := n) (fun l => (hDepPos_3 l).2)]
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨⟨(l, 0), (hDepPos_3 l).1⟩, hl⟩, hB.valMap d ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩ hA hN hΔ ω γ, rfl⟩
end Prime
theorem depHne (hB : DepNeZeroDep) : DepSubmodCond PPM.matrixAux_219 := by
  intro ι _ _ dep n k V 𝒲 η _hne hDepPos_3 hok hη
  have hne' : Nonempty (InrD dep) := ⟨⟨(_hne.some, 0), (hDepPos_3 _hne.some).1⟩⟩
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair dep
  set kw : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with complexAux_8
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ kw := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ kw := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (PPM.WCP.inrE dep) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * kw + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * kw * ε ≤ η := by
    have : ε ≤ η / (C * kw + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff dep) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have ex' : PPM.ValMvP ζ (σ ^ 2) := ex
  have lt : ∀ β : PPM.WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨fromBlocksE⟩ := ex'.blocks (fIff dep) E lt valE2
  let d : CardSubMemH ζ (σ ^ 2) (fIff dep) E := ⟨ex', lt, valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := depAux_50 d ok hCutEqMin h
  have analyticAtA : relDep ⟨A, ε, hA, εpos⟩ ζ E σ = S.X.analyticAtA S.P :=
    congrArg₂ RLat.rel (hB.dep25 d hne' InrGtCond) (hB.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (PPM.WittGeo.coeffCond _ P.N))) ≤
      S.X.analyticAtA S.P - P.r * volume.real (PPM.WittGeo.coeffCond _ P.N) at opTgt
    nlinarith
  · have pr := depGtZMod d ok hCutEqMin h hB hDepPos_3 (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53 (k := k) y
    have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) (IhCases ι V)
      (fun a => (UFRep.S dep ⟨A, ε, hA, εpos⟩ (ptA (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (prodGt2 ζ E σ))
      (Arithmetic.submodSubfield_11 p dep P.N y) q.1 q.2
      ((hok q hq).1.mono fun a ha => pr a ha) ((hok q hq).2.mono fun a ha => pr a ha)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [sub4, PPM.sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end Arithmetic.G
end
end
/- P.M17587 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem zEq_14 (Z : mat2 dep → smVarieties) : rkE dep (0 : ι → unifOnA) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [rkE]
def matrixDep_16 (s : Finset (InrD dep)) (y : ι → unifOnA) (Z : mat2 dep → smVarieties) : mat2 dep → smVarieties
  | (β, false) => if β ∈ s then Z (β, false) + y (InrD.submatId β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)
theorem emptyEqZ (y : ι → unifOnA) (Z : mat2 dep → smVarieties) : matrixDep_16 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrixDep_16]
theorem univEqFinrankEq_2 (y : ι → unifOnA) (Z : mat2 dep → smVarieties) : matrixDep_16 Finset.univ y Z = rkE dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [matrixDep_16, rkE]
theorem insertEq_6 {s : Finset (InrD dep)} {β : InrD dep} (hβ : β ∉ s) (y : ι → unifOnA) (Z : mat2 dep → smVarieties) :
    matrixDep_16 (insert β s) y Z = MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y (InrD.submatId β)) (matrixDep_16 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ, hβ]
    · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, hγ]
  · simp [matrixDep_16, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
theorem finrankEqDep_3 {P : (mat2 dep → smVarieties) → Prop} {y : ι → unifOnA} {Z : mat2 dep → smVarieties} (base : P Z)
    (step : ∀ V β, P V → P (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y (InrD.submatId β)) V)) : P (rkE dep y Z) := by
  rw [← univEqFinrankEq_2]
  induction (Finset.univ : Finset (InrD dep)) using Finset.induction_on with
  | empty => rwa [emptyEqZ]
  | insert β s hβ ih => exact insertEq_6 hβ y Z ▸ step _ β ih
end Frames
section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
def arithmeticAux_12 (hd : ∀ l, dep l ≤ n) (β : InrD dep) : Fin n := ⟨InrD.matDep β, nBd2 hd β⟩
def arithmeticAux_216 (s t : InrD dep → ℝ≥0) (α : mat2 dep) : ℝ≥0 := if α.2 then t α.1 else s α.1
theorem depAux_40 (hd : ∀ l, dep l ≤ n) (s t : InrD dep → ℝ≥0) :
    wt dep (n := n) s t = elimAux_19 (fun α => arithmeticAux_12 hd α.1) (arithmeticAux_216 s t) := by
  funext q
  simp [wt, elimAux_19, elim7, arithmeticAux_12, arithmeticAux_216, Fin.ext_iff]
theorem depEqElim (hd : ∀ l, dep l ≤ n) (s t : InrD dep → ℝ≥0) (β : InrD dep) (j : Fin n) :
    wt dep s t ((β, false), j) = elim7 (arithmeticAux_12 hd β) (s β) j := by
  simp [depAux_40 hd, elimAux_19, arithmeticAux_216]
theorem depEqElim_2 (hd : ∀ l, dep l ≤ n) (s t : InrD dep → ℝ≥0) (β : InrD dep) (j : Fin n) :
    wt dep s t ((β, true), j) = elim7 (arithmeticAux_12 hd β) (t β) j := by
  simp [depAux_40 hd, elimAux_19, arithmeticAux_216]
theorem depAux_22 (s s' t t' : InrD dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp
theorem depAux_36 (ξ : ℝ≥0) (s t : InrD dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp
theorem depAux_38 (hd : ∀ l, dep l ≤ n) {s t : InrD dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [depEqElim hd, elim7] using congrFun h ((β, false), arithmeticAux_12 hd β)
  · simpa [depEqElim_2 hd, elim7] using congrFun h ((β, true), arithmeticAux_12 hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]
def depAux_95 (ϖ : ι) (h1 : dep ϖ = 1) : InrD dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩
theorem depIff_9 {ϖ : ι} (h1 : dep ϖ = 1) {β : InrD dep} : InrD.submatId β = ϖ ↔ β = depAux_95 ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : InrD dep => b.1.1) e
theorem singleEqInr (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : InrD dep → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (depAux_95 ϖ h1, false) then elim7 (arithmeticAux_12 hd (depAux_95 ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = depAux_95 ϖ h1 <;> simp [depEqElim hd, hs, depIff_9 h1, hβ, elim7]
  · simp [wt]
end Weights
theorem valuationLtR {R : UFTopUnif} {X : smVarieties} (h : R.MesUnif X R.logA17) {u : unifOnA} (hu : R.FilterExp2 u)
    (h0 : R.logLeRk2 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.MatDer (u • X) := fun ε hε => by
  refine MeasureRealNonnegMeasureRealMonoTheory.belowAux_2 h.finEqRk _ ?_
  filter_upwards [PPM.FramesWeightsTheory.expBound_21 (PPM.FramesWeightsTheory.tendstoGtLog_4 hu) (h0.trans_lt hε),
    UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hJA
end Arithmetic.G
end
end
/- P.M61670 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM.FramesWeightsTheory (tendstoGtLog_4 tendstoGtLog_5 expBound_21 logEqZero mulEqT
  prodGt_11 filterUpwardsExpBound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
variable {dep} {R : UFTopUnif} {τ : ι → ℝ≥0} {Z : mat2 dep → smVarieties} {y : ι → unifOnA}
theorem depEq_51 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : mat2 dep) :
    R.FilterLogCond (matrixDep_10 dep R τ α) ∧ R.logLeRk2 (matrixDep_10 dep R τ α) = arithmeticAux_216 (fun β => τ (InrD.submatId β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mulEqT (hτ (InrD.submatId β)).1 (hτ (InrD.submatId β)).2, logEqZero]
variable (dep) in
theorem existsMatrixDep (R : UFTopUnif) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : mat2 dep → smVarieties, R.LocMeasureCond_2 Z (matrixDep_10 dep R τ) := by
  obtain ⟨Z, hZImpl, -⟩ := UFTopUnif.elimGt_3 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (depEq_51 (dep := dep) (R := R) hτ α).1
  exact ⟨Z, hZImpl⟩
theorem transLtGt (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : NatAbsMin R τ fun l => (y l : unifOnA) := by
  refine fun l => ⟨UFTopUnif.cGt _, ?_⟩
  exact (UFTopUnif.limsupReal (tendstoGtLog_5 (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))
theorem depthAux_9 (hτ : ∀ l, 0 < τ l) : NatAbsMin R τ (0 : ι → unifOnA) := transLtGt hτ 0
theorem transLt_3 (hτ : ∀ l, 0 < τ l) {x : ι → unifOnA} (h : LogMaxCond R x) : NatAbsMin R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩
theorem mvPolyAux_249 (y : ι → ℤ) : LogMaxCond R fun l => (y l : unifOnA) :=
  fun l => ⟨UFTopUnif.cGt _, UFTopUnif.limsupReal (tendstoGtLog_5 (y l))⟩
theorem depAux_69 (hy : NatAbsMin R τ y) {V : mat2 dep → smVarieties} (h : R.LocMeasureCond_2 V (matrixDep_10 dep R τ)) (β : InrD dep) :
    R.LocMeasureCond_2 (MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval (β, false) (β, true) (y (InrD.submatId β)) V) (matrixDep_10 dep R τ) :=
  MeasureRealNonnegMeasureRealMonoTheory.updateAux h (by simp) (expBound_21 (tendstoGtLog_4 (hy (InrD.submatId β)).1) (hy (InrD.submatId β)).2)
theorem finrankEqDep_2 (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ)) (hy : NatAbsMin R τ y) : R.LocMeasureCond_2 (rkE dep y Z) (matrixDep_10 dep R τ) :=
  finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (matrixDep_10 dep R τ)) h fun _ β hV => depAux_69 hy hV β
theorem finrankEqGt_2 {E} (h : R.FilterPrimesPrimes Z E) :
    R.FilterPrimesPrimes (rkE dep y Z) fun p => rkE dep (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := IdxDiscrete.fEqValueNonnegGt h (Z' := rkE dep y Z) (fun p => matDep7 (residueFieldValSubring p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => surjDep _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [matDep7, rkE, residueFieldValSubring]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
variable (dep) in
def finrankEqDep (Z : mat2 dep → smVarieties) (y : ι → unifOnA) (s t : InrD dep → ℝ≥0) : W.X := W.K (rkE dep y Z) (wt dep s t)
variable (dep) in
def depSubmatrixEq (τ : ι → ℝ≥0) (Z : mat2 dep → smVarieties) (y : ι → unifOnA) : W.X := finrankEqDep dep W Z y (fun β => τ (InrD.submatId β)) 0
variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.LocMeasureCond_2 Z (matrixDep_10 dep R τ))
  (hy : NatAbsMin R τ y)
include hn hd hτ h
section
include hy
theorem depEq_26 (s s' t t' : InrD dep → ℝ≥0) :
    finrankEqDep dep W Z y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t')) := by
  rw [finrankEqDep, depAux_22, W.toLimitGeometry.addEq_24 (.famAux_2 (finrankEqDep_2 h hy)), finrankEqDep, finrankEqDep]
theorem depEq_24 (ξ : ℝ≥0) (s t : InrD dep → ℝ≥0) : finrankEqDep dep W Z y (ξ • s) (ξ • t) = ξ • finrankEqDep dep W Z y s t := by
  rw [finrankEqDep, depAux_36, W.toLimitGeometry.combEqFamEq (.famAux_2 (finrankEqDep_2 h hy)), finrankEqDep]
theorem depIff_2 {s t : InrD dep → ℝ≥0} : finrankEqDep dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← depAux_38 hd]
  refine ⟨PPM.FramesWeightsTheory.aEqZero_7 W.toLimitGeometry (.famAux_2 (finrankEqDep_2 h hy)), fun e => ?_⟩
  rw [finrankEqDep, e, W.toLimitGeometry.valueEqZero_197 (.famAux_2 (finrankEqDep_2 h hy))]
theorem depEq_20 {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (InrD.submatId β) = 0) :
    finrankEqDep dep W Z y s t = finrankEqDep dep W Z 0 s t := by
  rw [finrankEqDep, finrankEqDep, zEq_14]
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (matrixDep_10 dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨depAux_69 hy hV β, ?_⟩).2
  rw [← e, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  rcases hst β with le | zero
  · have size := (depAux_69 hy hV β).addGtLog (β, false)
    rw [MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval, Function.update_self] at size
    have := W.updateEq_2 V (β, false) (β, true) 1 (y (InrD.submatId β)) (wt dep s t) (by simp) (LimitGeometry.FamA.famAux_2 hV).1
      hV.cardCompTendsto (UFTopUnif.cGt 1) (hy (InrD.submatId β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [depEqElim hd, depEqElim_2 hd] using exactsLeRflLe_2 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]
theorem depEq_21 (s t : InrD dep → ℝ≥0) : W.D (finrankEqDep dep W Z y s t) = matA (finrankEqDep dep W Z y s t) (depSubmatrixEq dep W τ Z y) := by
  rw [depSubmatrixEq, finrankEqDep, finrankEqDep, depAux_40 hd (fun β => τ (InrD.submatId β)) 0]
  refine W.matrixEq_245 hn (finrankEqDep_2 h hy) _ (fun α => (depEq_51 hτ α).2.symm) fun α j hj => .inl ?_
  rw [depAux_40 hd]
  exact ite_eq_right hj.ne'
theorem depEqZero_5 (s t : InrD dep → ℝ≥0) : matA (finrankEqDep dep W Z y s 0) (finrankEqDep dep W Z y 0 t) = 0 := by
  rw [finrankEqDep, finrankEqDep, W.toLimitGeometry.matrixEqMin (.famAux_2 (finrankEqDep_2 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]
theorem topDep {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hdpImpl : 𝔭.depth R = 1) : W.toLimitGeometry.Top 𝔭 (depSubmatrixEq dep W τ Z y) := by
  let e : InrD dep ↪ mat2 dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 (finrankEqDep_2 h hy)
  have off : ∀ p : mat2 dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (InrD.submatId β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [depSubmatrixEq, finrankEqDep, W.locLamGt _ e _ evalEqZero_3.1 evalEqZero_3.2 off, depAux_40 hd]
  exact W.topAux_21 hn hWeightedHomogComponent hdpImpl ((finrankEqDep_2 h hy).comp e) (arithmeticAux_12 hd) (t := fun β => τ (InrD.submatId β))
    fun β => ⟨(hτ (InrD.submatId β)).1, (depEq_51 hτ (β, false)).2.symm⟩
omit hτ in
theorem depAux_44 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hdpImpl : 0 < 𝔭.depth R) (s s' t t' : InrD dep → ℝ≥0) :
    W.toLimitGeometry.SmMat3 𝔭 (finrankEqDep dep W Z y s t) (finrankEqDep dep W Z y s' t') :=
  W.toLimitGeometry.matrixPos_3 hWeightedHomogComponent (.famAux_2 (finrankEqDep_2 h hy))
    (W.univAux_4 hn hWeightedHomogComponent hdpImpl _ _ (finrankEqDep_2 h hy) fun _ => trivial) _ _
theorem finEq_2 {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) (hdu : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ ϖ) (e : y ϖ = coeffEqSupp u) {s : InrD dep → ℝ≥0}
    (hs : ∀ β, s β = if InrD.submatId β = ϖ then 1 else 0) :
    W.ν (.fin u) (finrankEqDep dep W Z y s 0) = W.ν (.fin u) (finrankEqDep dep W Z 0 s 0) := by
  have small : R.MatDer (Z (depAux_95 ϖ h1, true)) := by simpa using filterUpwardsExpBound (h.addGtLog (depAux_95 ϖ h1, true)) 1
  have indep := prodGt_11 h (α := (depAux_95 ϖ h1, false)) (γ := (depAux_95 ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.finEq_3 hu hdu (o := arithmeticAux_12 hd (depAux_95 ϖ h1)) rfl (h.addGtLog (depAux_95 ϖ h1, false))
    (h2.trans_eq (depEq_51 hτ (depAux_95 ϖ h1, false)).2.symm) (h.1 (depAux_95 ϖ h1, true)) indep small
  rw [finrankEqDep, finrankEqDep, zEq_14, singleEqInr hd h1 hs, W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 (finrankEqDep_2 h hy)),
    W.toLimitGeometry.iteEqRightIteEqLeftGt (.famAux_2 h)]
  rw [← e] at this
  exact this
end
theorem infEq_2 (hs : W.toLimitGeometry.UFRep) {u : ℕ → ℕ} (hu : (valSr.inf u).SrLam R) (hdu : (valSr.inf u).depth R = 1)
    (hy : LogMaxCond R y) : W.ν (.inf u) (depSubmatrixEq dep W τ Z y) = W.ν (.inf u) (depSubmatrixEq dep W τ Z 0) := by
  have hy' : NatAbsMin R τ y := transLt_3 (fun l => (hτ l).1) hy
  rw [depSubmatrixEq, depSubmatrixEq, finrankEqDep, finrankEqDep, zEq_14]
  set w := wt dep (n := R.n) (fun β : InrD dep => τ (InrD.submatId β)) 0 with hw
  refine (finrankEqDep_3 (P := fun V => R.LocMeasureCond_2 V (matrixDep_10 dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨depAux_69 hy' hV β, ?_⟩).2
  have one := W.infEq_2 hn hs hu hdu (arithmeticAux_12 hd β) (hV.addGtLog (β, false)) (hτ (InrD.submatId β)).1
    (depEq_51 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (InrD.submatId β) i * ·))
    (prodGt_11 hV (γ := (β, true)) (by simp) (y (InrD.submatId β)))
    (valuationLtR (hV.addGtLog (β, true)) (hy (InrD.submatId β)).1 (hy (InrD.submatId β)).2)
  have all := W.toLimitGeometry.distLePow_8 hu (W.univAux_4 hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (depAux_69 hy' hV β) w (depEqElim hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureRealNonnegMeasureRealMonoTheory.mvPDvdEval]
  simpa using all
end Arithmetic.G
end
end
/- P.M07047 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
variable {σ τ : Type} [Fintype σ] [Fintype τ]
def expNeZero_8 (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
end Arithmetic.E
end
end
/- P.M94441 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
def SubmodDisjointCond_4 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z Z' : σ → sm16) (V V' : τ → sm16) (w : τ → ℝ)
  (I I' K K' : Finset MAI),
  DependsMes V w I' → DependsMes V' w K' → Disjoint I I' → Disjoint K K' → (∀ α, DependsOn (Z α) (I : Set MAI)) →
  (∀ α, DependsOn (Z' α) (K : Set MAI)) → castGtNeSec Z = castGtNeSec Z' → castGtNeSec (Sum.elim Z V) = castGtNeSec (Sum.elim Z' V')
end Arithmetic.E
end
end
/- P.M47935 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
def logRel (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * AddNeTopLeAdd.relOver5 ℓ (φ * m.factorization ℓ) U U'
def primesLog_3 (A : AGG) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U'
def submodAux_177 {α : Type} : sm6 α → ℕ
  | .atom _ => 1
  | .sup x y => submodAux_177 x + submodAux_177 y
  | .inf x y => submodAux_177 x + submodAux_177 y
def submodAux_183 {α : Type} (g : α → ℝ) : sm6 α → ℝ
  | .atom a => g a
  | .sup x y => submodAux_183 g x + submodAux_183 g y
  | .inf x y => submodAux_183 g x + submodAux_183 g y
def submodAux_191 (A : AGG) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : sm6 α → ℝ
  | .atom _ => 0
  | .sup x y => submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
def E1Impl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logRel A m φ U U' ∧ logRel A m φ U U' ≤ Real.log m * φ * rel U U'
def EuPl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' hGt_10 : A.M.Sub Unit), 0 ≤ φ →
  logRel A m φ U hGt_10 ≤ logRel A m φ U U' + logRel A m φ U' hGt_10
def SubDegCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
  0 ≤ primesLog_3 A U U' ∧ primesLog_3 A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')
def unifIffSr : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → A.StepGen (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤
      submodAux_177 x * (D + 4)
def IntegralAffineCharts : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η
def PrimesLogCond : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η
def R1A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U →
    A.StepGen U' →
  rkDist (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' ∧
  rkDist (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.locJoinDefect P U U'
def R2A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : sm6 α), x.ForAllA (fun a => A.StepGen (f a)) →
  rkDist (A.red P (x.eval f)) (x.eval V) ≤ submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_191 A P f x
def AlgNumbersIsCMCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submodAux_177 x * (4 + submodAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → submodAux_191 A P f x ≤ submodAux_177 x * η
end Arithmetic.E.BdH
end
end
end
/- P.M54509 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
def NumFieldMvPolyCond_2 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gsReal d b - gsReal d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))
def cardOnePt : Prop := ∀ (L : Type) [CRL L] (y : L2F L) (v : ℝ≥0), 0 < v →
  y.rankMes = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gsReal (Real.sqrt v) c
def GsDist : Prop := ∀ (L : Type) [CRL L] (x w : L2F L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  rkDist (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)
def subringAux_45 : Prop := ∀ (A : AGG) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFil P y) w ≤ e →
  rkDist (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)
end Arithmetic.E.BdH
namespace Arithmetic.E.BdH
def StabSubringCond : Prop := SubDegCond → unifIffSr
def LieSubringCond : Prop := IntegralAffineCharts → SubDegCond → unifIffSr → AlgNumbersIsCMCond
def CoeffNormFamCond : Prop := R1A → R2A
def SubringSublatticeSubCond : Prop := NumFieldMvPolyCond_2 → cardOnePt → GsDist
def SubringSublatticeSubCond_2 : Prop := GsDist → subringAux_45
end Arithmetic.E.BdH
end
end
end
/- P.M36062 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
theorem hUSup : SubDegCond := by
  intro A d U U' hU hU'
  have sup := d.degBd hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (AGG.smsSup hU hU')
  have hi := d.nonpos _ (AGG.smsInf hU hU')
  unfold primesLog_3
  exact ⟨h0, by linarith, by linarith, by linarith⟩
theorem atomDeg : StabSubringCond := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨expAux_15, ha⟩ := hx
    refine ⟨expAux_15, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsSup wyA wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsInf wyA wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
private theorem logBound_65 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)
private theorem logBound_195 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBound_65 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (logBound_65 P))
theorem logMulPos_2 : IntegralAffineCharts := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (logBound_195 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))
theorem logMulPos : PrimesLogCond := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)
private theorem submodForAllData {α : Type} {q : α → Prop} : ∀ {x : sm6 α}, x.ForAllA q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => submodForAllData (x := x) h.1
  | .inf x _, h => submodForAllData (x := x) h.1
private theorem mulBoundAux_251 (lieAux_141 : IntegralAffineCharts) (hI : SubDegCond) (hW : unifIffSr) (A : AGG) (d : ArakDeg A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a))) (hN : (submodAux_177 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((submodAux_177 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submodAux_191 A P f x ≤ ((submodAux_177 x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((submodAux_177 (sm6.sup y z) : ℕ) : ℝ) = submodAux_177 y + submodAux_177 z := by
      change ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submodAux_177 y : ℝ) + submodAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submodAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submodAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BddDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submodAux_177 y : ℝ) + submodAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BddDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BddDegreeCond_3
      have hc : ((hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BddDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submodAux_191 A P f y + submodAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((submodAux_177 (sm6.inf y z) : ℕ) : ℝ) = submodAux_177 y + submodAux_177 z := by
      change ((submodAux_177 y + submodAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submodAux_177 y : ℝ) + submodAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submodAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submodAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BddDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submodAux_177 y : ℝ) + submodAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BddDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BddDegreeCond_3
      have hc : ((hIh ∪ BddDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BddDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submodAux_191 A P f y + submodAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
theorem nonposMulBound : LieSubringCond := by
  intro lieAux_141 hI hW A d α f D η x hx hη
  obtain ⟨a, expAux_15, ha⟩ := submodForAllData hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ expAux_15]
  obtain ⟨B, hB, hP⟩ := mulBoundAux_251 lieAux_141 hI hW A d f D η (submodAux_177 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ submodAux_177 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (submodAux_177 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith
end Arithmetic.E.BdH
end
end
end
/- P.M28245 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
namespace SumSubtypeOfMemLogNatEqSumTheory
theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
end SumSubtypeOfMemLogNatEqSumTheory
open SumSubtypeOfMemLogNatEqSumTheory in
theorem exp5 : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
open SumSubtypeOfMemLogNatEqSumTheory in
theorem e2 : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BdH
end
end
end
/- P.M75175 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
private theorem redEq_13 (A : AGG) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) =
    val U := A.rank_red P U
private theorem redBound_4 (A : AGG) (d : ArakDeg A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.StepGen U) (h' : A.StepGen U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
          Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq]
      using bound
theorem boundRedBound : R1A := by
  intro A d P U U' h h'
  have bound := redBound_4 A d P h h'
  rw [supInfCommEq, subE3 ((A.red P).mono.le_map_sup U U'), subE3 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [redEq_13] at bound below ⊢
  linarith
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
private theorem evalLeLevel (A : AGG) {α : Type} (f : α → A.M.Sub Unit) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a))) : A.StepGen (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact AGG.smsSup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact AGG.smsInf (ih hx.1) (ih' hx.2)
theorem atomRed : CoeffNormFamCond := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show rkDist (A.red P (f a)) (V a) ≤ rkDist (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := addBd39 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBd4 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := addBd31 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1A := ih hx.1
    have i2A := ih' hx.2
    show rkDist (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) y) +
      (submodAux_191 A P f x + submodAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]
end Arithmetic.E.BdH
end
end
end
/- P.M94761 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.E.BdH
open APF
private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
open APF.RLat
theorem lawSqrt : cardOnePt := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := stepEq_35 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h
theorem lawSqrt_2 : SubringSublatticeSubCond := by
  intro hT hV L _ x w v e r b hvAux hr law hd
  have hsvImpl : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvAux)
  have hvalAux := hV L w v hvAux law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have completionE : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hvalAux, hvalAux, e1]
    have h := hT (Real.sqrt v) (a - r) a hsvImpl
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2F L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := L2F.relLeDist p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (relBd2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionE b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := relBd2 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
    have g2 := completionE (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [rel2, mul_div_assoc]
  linarith
end Arithmetic.E.BdH
end
end
/- P.M99827 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
def sr28 : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submodAux_177 x * (4 + submodAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      rkDist (A.red P (x.eval f)) (x.eval V) ≤ submodAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submodAux_177 x * η
theorem expPeriod (r2 : R2A) (prodEqMul : AlgNumbersIsCMCond) : sr28 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prodEqMul A d α f D η x hx hη
  exact ⟨B, hB, fun P logHt8 V => (r2 A d P α f V x (sm6.ForAllA.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P logHt8))⟩
end Arithmetic.E.BdH
end
end
end
/- P.M19531 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Arithmetic.E.BdH
private theorem gaussianRealLeENNReal (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
private theorem sqrtIci (d b b' : ℝ) (hd : 0 < d) (h : b ≤ b') :
    |APF.gsReal d b - APF.gsReal d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hsetAux : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdAux : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Set.Ico_union_Ici_eq_Ici hbdAux]
    exact measure_union (Set.disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : APF.gsReal d b - APF.gsReal d b' =
      (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [APF.gsReal, hsetAux, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 hbdAux)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianRealLeENNReal _ _)).trans (le_of_eq ?_)
  field_simp
theorem leTotalAbsSubComm : NumFieldMvPolyCond_2 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b b' hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b' b hd h
end Arithmetic.E.BdH
end
end
/- P.M39876 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
private theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤
    φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
theorem unfoldLogRel : E1Impl := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
theorem logRelSumAddDistrib : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BdH
end
end
end
/- P.M56936 -/
section
section
noncomputable section
namespace Arithmetic.E.BdH
def LieSubringCond_2 : Prop :=
  E1Impl ∧ EuPl ∧ SubDegCond ∧ unifIffSr ∧ IntegralAffineCharts ∧ PrimesLogCond ∧ AlgNumbersIsCMCond ∧ R1A ∧ R2A ∧ NumFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
end Arithmetic.E.BdH
end
end
end
/- P.M52570 -/
section
section
noncomputable section
namespace Arithmetic.E.BdH
def LieSubringCond_4 : Prop :=
  E1Impl ∧ EuPl ∧ SubDegCond ∧ unifIffSr ∧ IntegralAffineCharts ∧ PrimesLogCond ∧ AlgNumbersIsCMCond ∧ R1A ∧ R2A ∧ sr28 ∧ NumFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
theorem resAux_14 : SubringSublatticeSubCond_2 := fun h A P y w v e r b hvAux hr hl hd =>
    h _ (A.reduceFil P y) w v e r b hvAux hr hl hd
theorem expPeriodRes (e1 : E1Impl) (e2 : EuPl) (i1A : SubDegCond) (w1A : StabSubringCond) (mk : IntegralAffineCharts) (isHomogEqSum : PrimesLogCond) (prodEqMul : LieSubringCond)
    (r1 : R1A)
    (r2 : CoeffNormFamCond) (oneLtVal : NumFieldMvPolyCond_2) (fldNorm : cardOnePt) (evalEqOne : SubringSublatticeSubCond) : LieSubringCond_4 :=
  have w := w1A i1A
  have n := evalEqOne oneLtVal fldNorm
  have m := prodEqMul mk i1A w
  have r := r2 r1
  ⟨e1, e2, i1A, w, mk, isHomogEqSum, m, r1, r, expPeriod r m, oneLtVal, fldNorm, n, resAux_14 n⟩
end Arithmetic.E.BdH
end
end
end
/- P.M03897 -/
section
noncomputable section
namespace Arithmetic.E.BdH
theorem hUSupAtomDeg : LieSubringCond_4 :=
  expPeriodRes unfoldLogRel logRelSumAddDistrib hUSup atomDeg
      logMulPos_2
    logMulPos nonposMulBound boundRedBound atomRed
        leTotalAbsSubComm
    lawSqrt lawSqrt_2
end Arithmetic.E.BdH
end
end
/- P.M54543 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A)
def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.grpPrimes q T n
def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n
def boundCondPrimesLog (A : AGG) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  BdH.primesLog_3 A U U' - Real.log q * A.locJoinDefect q U U'
def inrEqSubmod {k : ℕ} (E : SuppDeg A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.rHBd (0, 1)) + 186 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)
abbrev cardPos2 (A : AGG) (g : renamingGroup MAI) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T
end Arithmetic.E.ValMvP
end
end
/- P.M27980 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
def MvPolyAlgNumbers : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k), E.saMvP (0, 1) → ∀ s :
    Finset Nat.Primes,
  ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ ≤ inrEqSubmod d E
def C2Impl : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.saMvP ((s : ℚ), 1) →
  E.sections (j + 1) ≤ ratIm (BinFm.symMat !![1, -s; 0, 1] (j + 1))
    (BinFm.piSp fun i : Fin (j + 1) => (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k))
def matrixLeSubmod : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k →
    s ≠ 0 → u ∣ s →
  E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
    ((A.pl ℓ).T.subA ((G : ℝ) * padicValInt ℓ u)
        (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))) ≤
    A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))
def evalNeEvalEval : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ),
    2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * BdH.logRel A u G ((E.rHBd (0, 1)).step a)
        ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ inrEqSubmod d E
def PolydiscPointCounting : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q),
  (∀ T, A.grpPrimes q (cardPos2 A g T) (g • n) = A.grpPrimes q T n) ∧
      (∀ T, A.StepGen T → poly2 d q (g • n) (cardPos2 A g T) = poly2 d q n T) ∧
  (∀ y, A.IsFinGenerated y → logAux_2 d q (g • n) (A.toGsGeo.actFil g y) = logAux_2 d q n y) ∧
  ∀ y z, A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z
def T2A : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).intE n = 0 →
    (A.pl q).intE n' = 0 →
  (∀ T, |poly2 d q n T - poly2 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logAux_2 d q n y - logAux_2 d q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.grpPrimes q S n - A.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o) ∧
  (∀ y, A.IsFinGenerated y → -logAux_2 d q n y ≤ Real.log q * dist n L2Pt.o * radius y.negShift) ∧
  ∀ y w : A.M.F, logAux_2 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y - Real.log q * cPair y.negShift w.negShift
def SpanAct : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q), (A.pl q).intE n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logAux_2 d q n (c • L2F.ofLatEl T) = -(c * poly2 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.LogLog C → 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R →
      BinFm.IntStep z R →
    logAux_2 d q n (APF.RMA.box y z) ≤ logAux_2 d q n y + logAux_2 d q n z + C * R * Real.log (2 * R)
def SiegelSetBounds : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit),
    A.StepGen S → A.StepGen T →
  0 ≤ boundCondPrimesLog A q S T ∧ poly2 d q n S + poly2 d q n T + boundCondPrimesLog A q S T ≤
      poly2 d q n (S ⊔ T) + poly2 d q n (S ⊓ T) + 4
def PrimesIntegralEqCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ)
    (a : ℤ),
  (A.pl q).intE n = 0 → A.IsFinGenerated y → BinFm.IntStep y R → 0 < L →
  A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
      BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
      radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
  (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
      Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    logAux_2 d q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - logAux_2 d q n y ≤ L * poly2 d q n (y.step c)
def PrimesSubCond : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U →
    A.StepGen U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → BdH.logRel A m φ U U' ≤ BdH.logRel A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    BdH.logRel A m φ (U ⊔ U') V ≤ BdH.logRel A m φ U V + BdH.logRel A m φ U' V + boundCondPrimesLog A
        q U U' ∧
    BdH.logRel A m φ V (U ⊓ U') ≤ BdH.logRel A m φ V U + BdH.logRel A m φ V U' + boundCondPrimesLog A
        q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * RLat.rel U U' - BdH.logRel A (m f) (φ f) U U') ≤
        boundCondPrimesLog A q U U'
end Arithmetic.E.ValMvP
end
end
/- P.M87777 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
def contEqFderiv {A : AGG} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).isUnitIffEval x) - cPair x.negShift z.negShift
def SgEquivSubH : Prop := ∀ (A : AGG) (g : renamingGroup MAI) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  BdH.logRel A m φ (cardPos2 A g U) (cardPos2 A g U') = BdH.logRel A m φ U U'
def submonoidAux : Prop := ∀ (A : AGG) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * contEqFderiv q Θ x) ≤
      (A.pl q).b T ((A.pl q).isUnitIffEval (APF.RMA.box x Θ))
def idealMvPowerSeries_3 : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.IsFinGenerated w → A.IsFinGenerated Θ →
  BinFm.IntStep w R → BinFm.IntStep Θ R → 0 < N →
  contEqFderiv q (m • Θ) (m • w) ≤ m * (A.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
def ArithCond_191 : Prop := C2Impl → matrixLeSubmod
def ArithCond_153 : Prop := MvPolyAlgNumbers → matrixLeSubmod → evalNeEvalEval
structure PostCarrier : Prop where
  dvdRflAlg : evalNeEvalEval
  t1 : PolydiscPointCounting
  t2 : T2A
  t3A : SpanAct
  univPiFinset : SiegelSetBounds
  ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond
  powBd10 : PrimesSubCond
  t8 : SgEquivSubH
  g1 : submonoidAux
  g2 : idealMvPowerSeries_3
theorem postCarrier_2 (c1 : MvPolyAlgNumbers) (c2 : C2Impl) (ofNat2 : ArithCond_191) (dvdRflAlg : ArithCond_153) (t1 : PolydiscPointCounting) (t2 : T2A) (t3A : SpanAct) (univPiFinset : SiegelSetBounds)
    (ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond) (powBd10 : PrimesSubCond)
    (t8 : SgEquivSubH) (g1 : submonoidAux) (g2 : idealMvPowerSeries_3) : PostCarrier :=
  ⟨dvdRflAlg c1 (ofNat2 c2), t1, t2, t3A, univPiFinset, ltOfLeOfNeSubAddCancel, powBd10, t8, g1, g2⟩
end Arithmetic.E.ValMvP
end
end
/- P.M65945 -/
section
open scoped NNReal
open Filter Topology
noncomputable section
namespace Arithmetic.E.ValMvP
open APF RMA CAT0
private theorem negAddRevEq {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box u.negShift w.negShift) =
    (APF.RMA.box u w).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
theorem powLeMul_27 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (cardAux_126 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (hb0Aux : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcnAux : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have inlInr : 0 < N := by linarith
  have ht0Aux : 0 ≤ 1 / N := by positivity
  have ht1Aux : 1 / N ≤ 1 := by rw [div_le_one inlInr]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have hDl : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have hMulEqSubNonneg : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have hD2Aux : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hMulEqSubNonneg hDl 2
  have ha2Aux : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ hb0Aux hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left ha2Aux hs
    have h2 := mul_le_mul_of_nonneg_left hb2 ht0Aux
    have h3 := mul_le_mul_of_nonneg_left hD2Aux (mul_nonneg ht0Aux hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith
section PlaceA
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
theorem subLeDist_10 (y : L2F 𝔏) (n n' : v.T.toLatSys.X) : |v.b y n - v.b y n'| ≤
    radius y.negShift * dist n n' :=
  (v.intgIdL y y).2.2.1.subLeDist11 n n'
theorem distBound_93 (x Θ : L2F 𝔏) : dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) ≤ radius Θ.negShift := by
  refine ((v.intgIdL _ _).1).trans_eq ?_
  rw [← negAddRevEq, dist_comm, dist4]
theorem matrixBound_52 (x Θ T : L2F 𝔏) :
    v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * (v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift)) ≤
      v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
  set r := radius Θ.negShift with aevalCoeff_6
  set c := v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift
  have hc : 0 ≤ c := by
    have := (v.matEqDist Θ x).1
    rw [matE] at this
    linarith
  have hT0Aux : 0 ≤ radius T.negShift := dist_nonneg
  have hsq : 0 ≤ radius T.negShift * √(2 * c) := mul_nonneg hT0Aux (Real.sqrt_nonneg _)
  have h01Aux := distBound_93 v x Θ
  have hCoeNatCast_3 := subLeDist_10 v T (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x)
  have hCoeNatCast := matLeMul T.negShift Θ.negShift
  rw [← aevalCoeff_6] at h01Aux hCoeNatCast
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01Aux hCoeNatCast
    have h0 : dist (v.isUnitIffEval (APF.RMA.box x Θ)) (v.isUnitIffEval x) = 0 := le_antisymm h01Aux dist_nonneg
    rw [h0, mul_zero] at hCoeNatCast_3
    rw [mul_zero] at hCoeNatCast
    have := abs_le.1 hCoeNatCast_3
    have := abs_le.1 hCoeNatCast
    linarith
  set K := v.b T (v.isUnitIffEval x) - cPair T.negShift x.negShift
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N ≤ v.b T (v.isUnitIffEval (APF.RMA.box x Θ)) := by
    intro N hN cardAux_126
    have inlInr : (0 : ℝ) < N := by linarith
    set p₀ := v.isUnitIffEval x
    set p₁ := v.isUnitIffEval (APF.RMA.box x Θ)
    set filterEq := v.isUnitIffEval (APF.RMA.box x ((N : ℝ≥0) • Θ))
    have hCoeNatCast_2 : (APF.RMA.box x ((N : ℝ≥0) • Θ)).negShift = (APF.RMA.box x.negShift ((N : ℝ≥0) • Θ.negShift)) := by
      rw [← negAddRevEq, L2F.eqNeSimpEq]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one inlInr]; exact hN⟩
    set m := geodesicPt p₀ filterEq (1 / N)
    have hLogEqBy_13 : dist p₁ filterEq ≤ (N - 1) * r := by
      refine ((v.intgIdL _ _).1).trans ?_
      rw [hCoeNatCast_2, ← negAddRevEq]
      refine (distBd _ _ _ _).trans ?_
      have mvPEqLam : dist Θ.negShift ((N : ℝ≥0) • Θ.negShift) = radius Θ.negShift * ((N : ℝ) - 1) := by
        have h := mulMatGe Θ.negShift 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, mvPEqLam, mul_comm]
    have hSqrtEqBy : cPair Θ.negShift x.negShift + N * r ^ 2 ≤ v.b Θ filterEq := by
      refine le_trans ?_ (v.matEqDist Θ _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, matEqPow, NNReal.coe_natCast]
    have hLtOfLeOfLtEq_2 : N * r ^ 2 - c ≤ r * dist p₀ filterEq := by
      have := abs_le.1 (subLeDist_10 v Θ filterEq p₀)
      rw [matE] at hSqrtEqBy
      rw [dist_comm]
      linarith
    have cn := distle p₀ filterEq p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine powLeMul_27 hr hc hN cardAux_126 dist_nonneg ?_ dist_nonneg hLogEqBy_13 hLtOfLeOfLtEq_2 cn
      exact h01Aux
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have mat170 := v.distZero T p₀ filterEq (1 / N) ht
    have hadmAux : cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift ≤ v.b T filterEq := by
      refine le_trans ?_ (v.matEqDist T _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, NNReal.coe_natCast]
    have hlip := abs_le.1 (subLeDist_10 v T m p₁)
    have hMulLeT : radius T.negShift * dist m p₁ ≤ radius T.negShift * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' hT0Aux
    have hMulLeMulOfNonnegLeftEq_14 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) ≤ 1 / N * v.b T filterEq :=
      mul_le_mul_of_nonneg_left hadmAux ht.1
    have e1 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) =
        cPair T.negShift x.negShift / N + cPair T.negShift Θ.negShift := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - cPair T.negShift x.negShift / N := by
      simp only [K]; ring
    rw [e1] at hMulLeMulOfNonnegLeftEq_14
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h
end PlaceA
theorem submonoidAux_19 : submonoidAux := fun A q x Θ T => matrixBound_52 (A.pl q) x Θ T
end Arithmetic.E.ValMvP
end
end
/- P.M27997 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]
theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl
theorem stepEq_31 {A : AGG} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
theorem stepEq_58 {A : AGG} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have toExt19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExt19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have hR0Aux : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have hL0Aux : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i =>
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [stepEq_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm
theorem constEq_7 {A : AGG} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith
theorem subBoundSub : PrimesIntegralEqCond := by
  intro A d q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hStepEqEq := stepEq_58 hlab a L (fun S => d.deg S) d.degEqZero d.degEqZero2
  have fEqSum := stepEq_58 hlab a L (fun S => A.grpPrimes q S n) (subEqZero5 q n)
      (subEqZero4 q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_, ?_, ?_, ?_⟩
  · simp only [ArakDeg.D]
    linarith
  · have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
      have e := L2F.distEqPow3 hm y (L2F.mom1 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
    calc radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift
        ≤ dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (L2F.const (max (min (L2F.mom1 y) (a : ℝ)) (L2F.mom1 y + -((L : ℝ≥0) : ℝ)))) :=
          L2F.distBd72 hm _ _
      _ = dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (L2F.const (L2F.mom1 y) : A.M.F)) := by
              rw [constEq_7]
      _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
      _ = radius y.negShift := center
  · intro P
    apply L2F.ext
    funext c
    rw [AGG.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => poly2 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => poly2 d q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), poly2 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.grpPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [logAux_2, ArakDeg.D]
    rw [stepE5 q existsRangeAtTop.1 hn, stepE5 q hfin.1 hn]
    linarith
end Arithmetic.E.ValMvP
end
end
/- P.M80397 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
theorem factorizationBound_2 (h5 : matrixLeSubmod) {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
      ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PadicPure.rangeA2 E ℓ := by
  set f : ℤ → ℝ := fun a => AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h0] at h
  have hI1 : BinFm.IntStep (E.rHBd ((s : ℚ), 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h1] at h
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0,         e1, CSys.subA]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0, AGG.subEqBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hvAux : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
    intro j _
    have complexAux_9 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [hvAux] at complexAux_9
    have hNeA : A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) ≠ ⊤ :=
      AGG.matNe ℓ (d.summable _ _ (AGG.finA E.toData E.fin (j + 1)))
    simp only [hf, AddNeTopLeAdd.relOver5, AGG.toRealE]
    push_cast
    exact ENNReal.toReal_mono hNeA complexAux_9
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) :=
        Finset.sum_le_sum hinAux
    _ = PadicPure.rangeA2 E ℓ := rfl
theorem boundCondLogRel : ArithCond_153 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => BdH.logRel A u G ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubmod d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
              ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, BdH.logRel, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * PadicPure.rangeA2 E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (factorizationBound_2 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, PadicPure.rangeA2 E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubmod d E := h1 A d k E h0 _
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubmod d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩
end Arithmetic.E.ValMvP
end
end
/- P.M95293 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k)
theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl
theorem logLeDeg_2 (h₀ : E.saMvP (0, 1)) (s : Finset Nat.Primes) (e : ℕ) :
    ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEnt (2 * e + 2) := by
  have word := finA E.toData E.fin
  have part : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) ≤
      A.globalDefect (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) :=
    (summGtLog (d.summable (PadicPure.ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have im : ratIm (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - e) := by
    have h := IsCoprimeInt.evalNeEqStep (p := (0, 1)) E (by rw [hq]; exact h₀) e
    rw [hq] at h
    exact h
  have h₁ := PadicPure.intLeAdd d (word (e + 1))
  have h₂ := PadicPure.degBd5 d (word e)
  have h₄ : lamBinEnt (e + 1 + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  have h₅ : lamBinEnt (2 * e + 1) ≤ lamBinEnt (2 * e + 2) := monotone4 (by omega)
  rw [ArakDeg.intDefect, PadicPure.addEqEvalNe2 E h₀, im] at h₁
  simp only [mul_comm _ (Real.log _)]
  linarith
theorem wordFin : MvPolyAlgNumbers := by
  intro A d k E h₀ s
  have word := finA E.toData E.fin
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have lab : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := IsCoprimeInt.oneInfty (p := (0, 1)) E (by rw [hq]; exact h₀)
    rw [hq] at h
    exact h
  have hD := d.ioc2 (CharZeroInj.triv A) (imSubset E.toData E.fin (0, 1)) lab
  simp only [d.trivE, d.trivEqDeg] at hD
  have lhs : ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ =
      ∑ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s,
          A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ := by
    simp only [PadicPure.rangeA2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valNonneg4 (E.fin v)
  unfold inrEqSubmod
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : d.D (E.rHBd (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, A.localDefect ℓ (PadicPure.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
          (d.deg (E.sections e) - d.deg (E.sections (e + 1))) + d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEnt (4 * E.sumR) := fun e he => by
      have step := logLeDeg_2 d E h₀ s e
      have powLeAdd : lamBinEnt (2 * e + 2) ≤ lamBinEnt (4 * E.sumR) :=
          monotone4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (d.deg (E.sections e) - d.deg (E.sections (e + 1))) =
        d.deg (E.sections 0) - d.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), d.deg ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - e)) =
        -d.D (E.rHBd (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := RedEmptyLeft.logLeDeg E d hR (e := 2 * E.sumR) (by omega) ∅
    simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
    have top := d.nonpos _ (word 0)
    have powLeAdd := PadicPure.logBd9 hR (PadicPure.oneBd4 E hR)
    linarith
end Arithmetic.E.ValMvP
end
end
/- P.M28645 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
theorem stepIocEq_2 {A : AGG} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).intE n = 0) :
    (A.pl q).b (L2F.ofLatEl T) n = A.grpPrimes q T n := by
  have e : (fun a => A.grpPrimes q ((L2F.ofLatEl T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.grpPrimes q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, subEqZero4 q hn, Set.indicator_of_notMem fun h : a ∈ Set.Ioc (0 : ℝ) 1 => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, subEqZero5 q n, Set.indicator_of_notMem fun h : a ∈ Set.Ioc (0 : ℝ) 1 => h.2.not_gt h₁]
  have fin : (Set.range (L2F.ofLatEl T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [L2F.stepEqTop T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [L2F.stepEqS T h₀ h₁]
    · simp [L2F.stepEqBot3 T h₁]
  rw [stepE5 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem boundedDegreeMvPoly_7 {A : AGG} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h
theorem hnLog : T2A := by
  intro A d q n n' hn hn'
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := CSys.ClCmp.distUnit (T := (A.pl q).T) (A.isPurerank q T).1 n n'
    simp only [poly2, grpPrimes]
    rw [show d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.limTop2 (A.realize q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.limTop2 (A.realize q T) n.pt.1 - (A.pl q).T.limTop2
            (A.realize q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL y 0).2.2.2.2 n n' hn hn'
    rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
    simp only [logAux_2]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
    exact mul_le_mul_of_nonneg_left h diffExp
  · have h := ((A.pl q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.pl q).intEqZero
    rw [(A.pl q).valEqZero16, (A.pl q).valEqZero16, sub_zero, sub_zero, stepIocEq_2 q S hn,
        stepIocEq_2 q T hn] at h
    have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
      refine (L2F.distBd2 (A.pl q).totalRank_eq_one _ _).trans_eq ?_
      rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.valNonneg4 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).distBd13 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ diffExp
    simp only [logAux_2]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).matEqDist y w).1 diffExp
    simp only [logAux_2]
    linarith
theorem logLogNatCastNonneg_2 : SpanAct := by
  intro A d q n hn
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR xEqZero sr8 hy hz => ?_⟩
  · have hD := d.natAbsEqMul2 c 0 (L2F.ofLatEl T)
    have hb := (A.pl q).natAbsEqMul c 0 (L2F.ofLatEl T) n
    rw [L2F.natAbsEqX] at hD hb
    simp only [logAux_2, poly2, hD, hb, d.degE, stepIocEq_2 q T hn]
    ring
  · have hy' : StepLog y 1 R := suppMonomialIff.2 hy
    have hz' : StepLog z 1 R := suppMonomialIff.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) xEqZero sr8 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.scalarBd3 one_pos xEqZero sr8 hy' hz' q n hn) diffExp
    have part := (d.summGtLog2 one_pos xEqZero sr8 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (scalarNonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ArakDeg.primesLog] at box
    simp only [mul_add, mul_sub] at col
    simp only [logAux_2]
    linarith
end Arithmetic.E.ValMvP
end
end
/- P.M94310 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
theorem eNNRealToRealMonoLe_3 {A : AGG} (ℓ : Nat.Primes) {φ φ' : ℝ} (hφ : 0 ≤ φ) (h : φ ≤ φ')
    (U U' : A.M.Sub Unit) : AddNeTopLeAdd.relOver5 ℓ φ U U' ≤ AddNeTopLeAdd.relOver5 ℓ φ' U U' :=
  ENNReal.toReal_mono (AddNeTopLeAdd.relNe4 (A.isPurerank ℓ U).1.2.1 (hφ.trans h) _)
    ((A.pl ℓ).T.relBd _ (StrictSupLeSupRight.shiftMonotoneLe h _))
theorem qNotMem {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valEqZero7 m := fun hq =>
  h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))
theorem logBound_430 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {U U' : A.M.Sub Unit}
    (hU : A.StepGen U)
    (hU' : A.StepGen U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤ boundCondPrimesLog A q U U' := by
  have h : Real.log q * A.locJoinDefect q U U' + ∑ ℓ ∈ s, Real.log ℓ * A.locJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hU hU').sum_le_tsum (insert q s) fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_insert hs] at h'
    exact h'
  unfold boundCondPrimesLog BdH.primesLog_3
  linarith
theorem logBound_231 {A : AGG} (d : ArakDeg A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit}
    (hU : A.StepGen U) (hU' : A.StepGen U') :
    Real.log m * φ * rel U U' - BdH.logRel A m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m,
        Real.log ℓ * A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', BdH.SumSubtypeOfMemLogNatEqSumTheory.logEq_13]
  simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
    AddNeTopLeAdd.relLeAdd ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU'
theorem hUUnfold : PrimesSubCond := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · unfold BdH.logRel
    exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ => eNNRealToRealMonoLe_3 ℓ (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ)
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) U U'
  · have hs := logBound_430 d q hU hU' (qNotMem hq)
    have hsup : BdH.logRel A m φ (U ⊔ U') V ≤
        BdH.logRel A m φ U V + BdH.logRel A m φ U' V + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd76 ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    have hinf : BdH.logRel A m φ V (U ⊓ U') ≤
        BdH.logRel A m φ V U + BdH.logRel A m φ V U' + ∑ ℓ ∈ valEqZero7 m,
            Real.log ℓ * A.locJoinDefect ℓ U U' := by
      simp only [BdH.logRel, ← Finset.sum_add_distrib, ← mul_add]
      exact BdH.SumSubtypeOfMemLogNatEqSumTheory.infLeC fun ℓ =>
        AddNeTopLeAdd.addBd75 ℓ d (BdH.SumSubtypeOfMemLogNatEqSumTheory.factorizationNonneg hφ ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) :=
        fun f _ f' _ ne =>
      Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors
        (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
    have hq' : q ∉ Finset.univ.biUnion fun f => valEqZero7 (m f) := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact fun f => qNotMem (hq f)
    refine (Finset.sum_le_sum fun f _ => logBound_231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBound_430 d q hU hU' hq'
end Arithmetic.E.ValMvP
end
end
/- P.M93672 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub APF.CSys
theorem hsSub_2 : ArithCond_191 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subA ((G : ℝ) * padicValInt ℓ u)
      (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimeInt.evalNeEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPurerank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
            (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sId hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2F.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneA _ hC.1 hSSIdMem).2 hC.2.1).trans (subNonnegLe ?_ hSSIdMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimeInt.adjugateEqOne (g := !![1, -s; 0, 1])
        (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoE _ ((A.realize ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [grpOver3 ℓ split, SMS.Sub.hIdL, PadicPure.ev, mat38]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← PadicPure.ev, grpEqUniv]
    refine PadicPure.univLeZ _ _ fun i => ?_
    rw [PadicPure.dep2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicPure.padicInt2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MSys.relBd2 _ _ _ _
    _ = A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl
end Arithmetic.E.ValMvP
end
end
/- P.M56371 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
theorem boxNegShiftEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN
theorem submodHN_3 : idealMvPowerSeries_3 := by
  intro A d q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).intE ((A.pl q).isUnitIffEval (m • w)) = 0 := ((A.pl q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarBd3 one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.pl q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBd13 (APF.RMA.box ((N : ℝ≥0) • w) Θ) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, boxNegShiftEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift)
      (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold contEqFderiv
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius (APF.RMA.box ((N : ℝ≥0) • w) Θ).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith
end Arithmetic.E.ValMvP
end
end
/- P.M08191 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
section appAux_7
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)
theorem appEq_56 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  simp only [SMS.Sub.nId]
  have hp : T.scale (-φ) S ∈ T.C Unit := T.scaleC _ _ hS
  have hi : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degLeN g hn hp]
  unfold CSys.comapNe
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]
theorem supEqApp {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.numEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩
end appAux_7
theorem grpOverMembership_4 (A : AGG) (q : Nat.Primes) (S : A.M.Sub Unit) : A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPurerank q S).1.1
theorem unfoldAppEqEq_2 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q) (S : A.M.Sub Unit) :
    A.grpPrimes q (cardPos2 A g S) (g • n) = A.grpPrimes q S n := by
  unfold AGG.grpPrimes cardPos2
  rw [← A.localAct_realize q g Unit S]
  exact appEq_56 (A.localAct q) g (grpOverMembership_4 A q S) ((A.pl q).T.L_le_C Unit n.pt.2)
theorem scalarColumnImageEq_13 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (y z : A.M.F) :
    A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z := by
  unfold AGG.scalarIm
  apply congrArg (fun f : ℝ → ℝ => ∫ c, f c)
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGsGeo.sgAbsEq2]
  simp only [GsGeo.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a))) fun a =>
      grpOverMembership_4 A q _
  rw [h.1, (A.localAct q).rel g _ (grpOverMembership_4 A q _) _ h.2]
theorem unfoldAct : PolydiscPointCounting := by
  intro A d q g n
  refine ⟨fun S => unfoldAppEqEq_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      scalarColumnImageEq_13 A q g y z⟩
  · unfold poly2
    rw [unfoldAppEqEq_2, cardPos2, d.act g S hS]
  · unfold logAux_2
    rw [d.actAbsEq g hy, (A.placeEq q g y y n).2]
end Arithmetic.E.ValMvP
end
end
/- P.M63555 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub
theorem matrixDet_16 : C2Impl := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matZ ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matZ, Matrix.det_fin_two]
  have pt : oneMat g = ((s : ℚ), 1) := by simp [hg, matZ, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  rw [ratIm, IsCoprimeInt.castRHEq2, ← hg]
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.E.ValMvP
end
end
/- P.M71543 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
theorem appEq_62 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.subA φ (a.app g S) = a.app g (T.subA φ S) := by
  unfold CSys.subA
  rw [a.sup g _ hS _ (T.scaleC _ _ CSys.hSSIdMem), a.app8]
theorem cardPosEq_3 (A : AGG) (ℓ : Nat.Primes) (g : renamingGroup MAI) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AddNeTopLeAdd.relOver5 ℓ φ (cardPos2 A g U) (cardPos2 A g U') = AddNeTopLeAdd.relOver5 ℓ φ U U' := by
  have hU : A.realize ℓ U ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U).1.1
  have hU' : A.realize ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U').1.1
  have hW : (A.pl ℓ).T.subA φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold CSys.subA
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scaleC _ _ CSys.hSSIdMem)
  unfold AddNeTopLeAdd.relOver5 cardPos2
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appEq_62 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ hU _ hW]
theorem unfoldBoundCond : SgEquivSubH := by
  intro A g m φ U U'
  unfold BdH.logRel
  exact Finset.sum_congr rfl fun ℓ _ => by rw [cardPosEq_3]
end Arithmetic.E.ValMvP
end
end
/- P.M10183 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
theorem valueNonneg_120 {A : AGG} (d : ArakDeg A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.StepGen S)
    (hT : A.StepGen T) : 0 ≤ boundCondPrimesLog A q S T := by
  have h : Real.log q * A.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ S T := by
    have h' := (AddNeTopLeAdd.summGtLog3 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold boundCondPrimesLog BdH.primesLog_3
  linarith
theorem valueNonnegDegBound : SiegelSetBounds := by
  intro A d q n S T hS hT
  refine ⟨valueNonneg_120 d q hS hT, ?_⟩
  have hdegAux := d.degBd hS hT
  have hb := AGG.addBd86 q d hS hT n
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb diffExp
  simp only [Fintype.card_unit, Nat.cast_one] at hdegAux
  unfold poly2 boundCondPrimesLog BdH.primesLog_3
  linarith [hb', hdegAux]
end Arithmetic.E.ValMvP
end
end
/- P.M42999 -/
section
namespace Arithmetic.E.ValMvP
theorem bGt : PostCarrier :=
  postCarrier_2 wordFin matrixDet_16 hsSub_2 boundCondLogRel
      unfoldAct
    hnLog logLogNatCastNonneg_2 valueNonnegDegBound subBoundSub hUUnfold unfoldBoundCond
        submonoidAux_19
    submodHN_3
end Arithmetic.E.ValMvP
end
/- P.M19983 -/
section
noncomputable section
namespace Arithmetic
open modularCard
section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem coeffEq (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computableGtPow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c
theorem computableGt_47 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamEqMatrix (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC 22) (coeffEq ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffEq hd (computableGtC 2)))
theorem computableGtLamEq (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamE s (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC (40 * (s + 1))) (coeffEq ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffEq hd (computableGtC 2)))
theorem computableGt_35 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => powEqMul (d a) (r a) s (l a) (m a) (κ a) :=
  coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hd) (computableGtPow hr (computableGtC 4)))
    (coeffEq (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffEq hm (computableGtC 1)) (computableGtC 2))) (coeffEq (coeffEq hl (computableGtC s)) (computableGtC 1)))
      (coeffMemW (computableGtPow (coeffMemW (computableGtC 8) hd) (coeffEq hd (computableGtC 1))) (coeffEq hκ (computableGtC 1))))
theorem computableGtMatrix_2 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (hJA : Computable J) (hQ : Computable Q) : Computable fun a => matrixAux_63 cF (d a) (t a) (J a) (Q a) :=
  coeffEq (coeffEq (coeffEq (coeffMemW (computableGt_47 hd ht) (hc.comp hd (computableGt_47 hd ht))) hJA) hQ) (computableGtC 1)
end Calculus
theorem abcStatementComputableRelativeAbc_7 {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (mvPolyBound : Computable constantSizeC) (isAdicCompleteSpan : Computable blockSize)
    (cc : Computable₂ cF) (hM : ComputableMonotoneCond_4) (hE : ComputableCond_25) (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) : AbcStatement.ComputableRelativeAbc := by
  obtain ⟨B, cBImpl, mBImpl, hB⟩ := hM
  obtain ⟨s, memSupportIffCoeffSum, kf, cm, mat23, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (mat23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (k a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => constantSizeC (blockSize (k a.1 a.2)) := mvPolyBound.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (constantSizeC (blockSize (k a.1 a.2))) := cBImpl.comp h2
  refine ⟨fun d t => matrixAux_63 cF d t ((B (constantSizeC (blockSize (k d t))) + B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)))
    (((B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)) + 1) * blockSize (k d t)),
    computableGtMatrix_2 cc Computable.fst Computable.snd (coeffMemW (coeffEq (coeffEq h3 h3) (computableGtC 1)) h2)
      (coeffMemW (coeffEq (coeffMemW (coeffEq h3 (computableGtC 1)) h2) (computableGtC 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd (hs (lamE s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)
end Arithmetic
end
end
/- P.M54125 -/
section
noncomputable section
namespace Arithmetic.modularCard
theorem orthonormalEqNorm {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hMulMemAdjoin : s ≤ s * w := le_mul_of_one_le_right hs hw
  have hLNonneg : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hLNonneg)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6Aux : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have hdT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) hdT
  have h8Aux := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith
theorem addLeMul_29 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hsMem : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hAlgebraMapEqBy_4 : 0 ≤ d * κ := by positivity
  have hMap_15 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have h6Aux := mul_le_mul_of_nonneg_left h5 hAlgebraMapEqBy_4
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h8Aux := mul_le_mul_of_nonneg_left h7 h0
  have h9Aux := mul_le_mul_of_nonneg_left hMap_15 h0
  have h10Aux := mul_nonneg h0 hS0
  nlinarith
theorem rangeLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, sgEquiv d κ (i + 1) ≤ sgEquiv d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : sgEquiv d κ (j + 1 + 1) = 8 * d * sgEquiv d κ (j + 1) := by unfold sgEquiv; ring
    have := Nat.le_mul_of_pos_left (sgEquiv d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith
theorem subgroupEquivBound {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : sgEquiv d κ i ≤ sgEquiv d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)
theorem addLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ sgEquiv d κ (j + 1) := by
  have := subgroupEquivBound hd κ (show 1 ≤ j + 1 by omega)
  rwa [sgEquiv, pow_one] at this
theorem powLeAdd_13 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ powEqMul d r s l m κ ∧ 50 * d ≤ powEqMul d r s l m κ ∧ ∀ j < d + 1, germFilter d s l m κ j ≤ powEqMul d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := by unfold sm26; positivity
  have h2 : 100 * d * r ^ 4 ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (subgroupEquivBound hd κ hj.le)
theorem gamEq_36 (d r s l m κ : ℕ) (ω : LtA r → ℝ) {J : ℝ} (hJA : 0 < J) (j : ℕ) :
    gam d r s l m κ (fun x => ω x / J) j = gam d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [gam]; ring
  | succ j => simp only [gam, max_div_div_right hJA.le]; ring
theorem gamNonneg_2 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : LtA r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ gam d r s l m κ ω j := by
  have h1 := h LtA.aevalEqCoeff
  have h2 := h LtA.b0A
  have h3 := h LtA.coeffGt
  have h4 := h LtA.equivPerm_2
  have h5 := h LtA.c
  have h6Aux := h LtA.m
  have h7 : 0 ≤ max (ω LtA.a) (max (ω LtA.b) (ω LtA.c)) := (h LtA.a).trans (le_max_left _ _)
  have h8Aux : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [gam]; positivity
  | succ j => simp only [gam]; positivity
theorem mulBoundAux_88 (d t : ℕ) : 8 * d ≤ lamEqMatrix d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold lamEqMatrix
  nlinarith [Nat.zero_le (t * 2 ^ d)]
theorem addLeLamEq (s d t : ℕ) : 2 * s + 1 ≤ lamE s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold lamE
  rw [mul_assoc]
  omega
end Arithmetic.modularCard
end
end
/- P.M35199 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
end
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
end
end Arithmetic.ConstTuple
end
end
/- P.M47935 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BdH
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
theorem logRelEq {R : UFTopUnif} (S : IndepH R) (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) :
    S.logRel m φ U U' = logRel S.A m φ U U' := rfl
def SpecialClosureComplexity : Prop := ∀ (A : AGG) (d : ArakDeg A) (m : ℕ) (φ : ℝ) (U U' V : A.M.Sub Unit), 0 ≤ φ → A.StepGen U → A.StepGen U' →
  logRel A m φ (U ⊔ U') V ≤ logRel A m φ U V + logRel A m φ U' V + primesLog_3 A U U' ∧
  logRel A m φ V (U ⊓ U') ≤ logRel A m φ V U + logRel A m φ V U' + primesLog_3 A U U'
def SubLogCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ → A.StepGen U → A.StepGen U' →
  Real.log m * φ * rel U U' - logRel A m φ U U' ≤ primesLog_3 A U U'
def AdicIndexBounds : Prop := ∀ (A : AGG) (d : ArakDeg A) (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ) (U U' : A.M.Sub Unit),
  (∀ f, 0 ≤ φ f) → Pairwise (fun f f' => Nat.Coprime (m f) (m f')) → A.StepGen U → A.StepGen U' →
  ∑ f, (Real.log (m f) * φ f * rel U U' - logRel A (m f) (φ f) U U') ≤ primesLog_3 A U U'
end Arithmetic.E.BdH
end
end
