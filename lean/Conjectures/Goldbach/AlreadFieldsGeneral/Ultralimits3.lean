import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences2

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

/- P.M21260 -/
/- 用原子格表达式的秩描述维特点的一般位置。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open WittGeo
/-- 由accCard推出x.map。 -/
private theorem mulVecLinAux_3 {α β : Type} {q : β → Prop} {f : α → β} {x : sm6 α} (h : x.ForAllA fun a => q (f a)) :
    (x.map f).ForAllA q := sm6.ForAllA.accCard (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h
/-- 验证a.map。 -/
private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SrLam) : (a.map f).SrLam := by
  cases a <;> exact h
/-- 由多项式不等式推出所需的σ₁存在。 -/
private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {σ : ℝ}
  {E : mat2 n → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E)) {P : BindD}
/-- 由线性关系推出所需的D存在。 -/
private theorem equivFinE (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (PrimeDepDepData p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := PPM.WCP.depAux_17 n) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : PrimeDepDepData p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N)
/-- 组合各分量定义mulPosIffOfPosLeft_2。 -/
abbrev WittGeo.mulPosIffOfPosLeft_2 : ResidueParameter (PPM.WCP.depAux_17 n) := ⟨p, W.M, σ ^ 2, d.midMem, P, ok, D, m, hCutEqMin, h⟩
/-- 由定义得mulPosIffOfPosLeft_2。 -/
private theorem evalEqZero (hn : 0 < n) {s : UFRep} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SrLam) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt2 ζ E σ)) (submSubfield_11 p (ResGeo.PFC p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn ha.1, depE7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, valMap d hA hN hΔ ω γ, rfl⟩
end Prime
/-- 由多项式不等式推出SubmForAllDataCond_2。 -/
theorem sumMemMap : SubmForAllDataCond_2 matrixAux_219 primeSubm_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WCP.depAux_17 n)
  set k : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WCP.inrE (WCP.depAux_17 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff (WCP.depAux_17 n)) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp val primesAux_25
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨fromBlocksE⟩ := ValMvP.blocks ex (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E) (fIffLtN hn) (elimInrFIffGt valE2)
  let d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubm E) := ⟨ex, fIffLtN hn, elimInrFIffGt valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin h
  have analyticAtA : primesAux_25 = S.X.analyticAtA S.P := congrArg₂ RLat.rel (dep25 d InrGtCond) (dep24 d InrGtCond EmptyCarrier hMulEq_53)
  have pair := evalEqZero d ok hCutEqMin h hn (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) _ (fun a => (UFRep.S ⟨A, ε, hA, εpos⟩ n a).eval (prodGt2 ζ E σ))
      (submSubfield_11 p (ResGeo.PFC p) n P.N) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))
      (mulVecLinAux_3 ((hok q hq).1.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
      (mulVecLinAux_3 ((hok q hq).2.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [val, sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    rw [atomSupEq, atomSupEq]
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end APF.PPM
end
end

/- P.M62012 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 取sgEval为Fintype.card (WCP.inrE dep)。 -/
abbrev sgEval {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WCP.inrE dep)
/-- 要求该结论。 -/
def DepCond_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : ResidueParameter dep → ℝ → Prop) : Prop :=
  ∀ S : ResidueParameter dep, S.P.ε ≤ ε₀ → Q S C
/-- 要求系数的上界。 -/
def VolumeRealCond : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + cVCore (Fintype.card B) * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalCond τ (c + s) (N + s)) ≤ volume.real (CoeffEvalCond τ c N) + cVCore (Fintype.card B) * (s / N) * volume.real (coeffCond B N)
/-- 要求所需的t存在。 -/
def DepDepCondCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (coeffEqF (sgEval dep)) 1 fun S C => ∃ t, S.GeneralPositionA t C
/-- 要求系数的上界。 -/
def DepVolumeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ResidueParameter dep),
  S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicCompleteIdeal_2 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N))
/-- 要求所需的V'存在。 -/
def DepPtsCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ResidueParameter dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧
  (1 - maxAux_40 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V'
/-- 要求基数的上界。 -/
def DepElimInrCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : ResidueParameter dep)
  (τ : WCP.inrE dep → ℝ) (c : ℝ), ProbabilityMono.sm3 τ →
  ProbabilityMono.zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
    ProbabilityMono.zMod7 S τ c S.P.N + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P
/-- 要求秩的上界。 -/
def DepGeneralPositionCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : ResidueParameter dep) t,
  S.GeneralPositionA t C₀ → ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), ProbabilityMono.sm3 τ →
  c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
  ProbabilityMono.logLeRk S τ c * rank (S.oneLeVal t) ≤ ProbabilityMono.zMod7 S τ c' S.P.N + maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
/-- 要求基数的上界。 -/
def DepDepCondCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_30 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求秩的上界。 -/
def DepDepCondCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_45 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P
/-- 要求秩的上界。 -/
def DepCondDepCond_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求DepCondDepCond_2。 -/
def DepMaxCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondDepCond_2 dep C₀ (maxAux_28 (sgEval dep) C₀) 1
/-- 要求RLat.rkDist的上界。 -/
def DepDepCondCond_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求RLat.rkDist的上界。 -/
def DepDepCondCond_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_37 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgebraicIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求维数的上界。 -/
def DepCondDepCond {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (finrankAux (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
/-- 要求DepCondDepCond。 -/
def DepMaxCond : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepCondDepCond dep (maxAux_15 (sgEval dep)) 1
/-- 要求基数为正。 -/
def CardMaxSqrtCond : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : BindD, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SrLam j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCond B P.N)
/-- 要求VolumeRealCond。 -/
def ArithConstantFamilyCond_5 : Prop := VolumeRealCond
/-- 要求DepDepCondCond_6。 -/
def ArithConstantFamilyCond_11 : Prop := DepDepCondCond_6
/-- 要求DepVolumeCond。 -/
def ArithConstantFamilyCond_4 : Prop := VolumeRealCond → DepVolumeCond
/-- 要求DepPtsCond。 -/
def ArithConstantFamilyCond_9 : Prop := VolumeRealCond → DepPtsCond
/-- 要求DepElimInrCond。 -/
def ArithConstantFamilyCond_10 : Prop := VolumeRealCond → DepElimInrCond
/-- 要求该结论。 -/
def ArithConstantFamilyCond_6 : Prop := DepElimInrCond → DepGeneralPositionCond
/-- 要求DepDepCondCond_4。 -/
def ArithConstantFamilyCond_13 : Prop := DepVolumeCond → DepDepCondCond_4
/-- 要求DepDepCondCond_7。 -/
def ArithConstantFamilyCond_8 : Prop := DepPtsCond → DepDepCondCond_7
/-- 要求DepMaxCond_2。 -/
def ArithConstantFamilyCond : Prop := DepDepCondCond_4 → DepDepCondCond_7 → DepMaxCond_2
/-- 要求DepDepCondCond_2。 -/
def ArithConstantFamilyCond_2 : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_2
/-- 要求DepDepCondCond_3。 -/
def ArithConstantFamilyCond_3 : Prop := DepMaxCond_2 → DepDepCondCond_4 → DepGeneralPositionCond → DepDepCondCond_3
/-- 要求DepMaxCond。 -/
def ArithConstantFamilyCond_7 : Prop := DepDepCondCond_6 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepMaxCond
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M95917 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
namespace ManyCoeEquivFunOnFiniteSymm
open APF.PPM.WittGeo.RPosPiUnivIcc
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : ResidueParameter dep)
/-- 由线性关系推出基数的上界。 -/
theorem subBound_75 {t t' : WCP.inrE dep → ℕ} (ht : t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ framePre (cellA S) (3 * S.P.Δ) S.P.Δ) : rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ rank (S.oneLeVal t') := by
  rw [frameIffMul (oneBound_81 S)] at ht ht'
  have pos : ∀ β, 0 < cellA S β := fun β => one_pos.trans_le (oneBound_81 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.expLeRange t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.submAux_35 * cellA S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.submAux_35 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift
/-- 化简后证明属于framePre。 -/
theorem framePreEq_14 (a : ℝ) :
    ∑ t ∈ framePre (cellA S) a S.P.Δ, rank (S.oneLeVal t) = rank (S.m.a.G.midFldGt (elimInrDep_7 S a)) := by
  simpa only [top_inf_eq] using (framePreEq_4 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm
/-- 由线性关系推出属于framePre。 -/
theorem framePreLeCard_2 : ∑ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
    5 * Fintype.card (WCP.inrE dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) := by
  simp only [inf_comm _ S.cardEqLinMap]
  rw [← framePreEq_4 S.sub79]
  refine le_trans (powSucc (inf_le_inf_left _ (S.m.a.G.sSubLe ?_))) S.kernel
  intro d hd _ β
  linarith [(aLeComap hd β).2, mulBoundAux_65 S, S.factorialBoundValuePosLe, show S.P.N ≤ S.submAux_35 from Nat.le_ceil _]
/-- 由线性关系推出基数的上界。 -/
theorem framePreLeCard_3 {a : ℝ} (ha : 0 ≤ a) : (framePre (cellA S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := by
  refine (insertLeSubfield (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (powBoundAux_126 (by linarith [S.factorialBoundValuePosLe]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.facBd]) (by linarith [cardLeOne S, cardNonneg S, S.ok.ε_pos])) S.valuePos_41.le
/-- 由线性关系推出基数的上界。 -/
theorem cardLeFramePre_3 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WCP.inrE dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 ≤
      (framePre (cellA S) a S.P.Δ).card := by
  refine le_trans ?_ (cardLeFramePre (oneBound_81 S) ha (by linarith [S.factorialBoundValuePosLe]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (powBoundAux_143 _ (by linarith [S.factorialBoundValuePosLe]) (by linarith [cardDepLe S])
    (by linarith [S.ok.facBd])) S.valuePos_41.le
/-- 清分母后证明所需的t存在。 -/
theorem subLeMul_11 {η : ℝ} (hη : η = (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) :
    ∃ t ∈ framePre (cellA S) (2 * S.P.Δ) S.P.Δ, |rank (S.oneLeVal t) - S.P.r / S.elimInrDep_6| ≤ 5 * η * (S.P.r / S.elimInrDep_6) ∧
      rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ 5 * η * (S.P.r / S.elimInrDep_6) := by
  have hΔ := S.factorialBoundValuePosLe
  have hN := mulBoundAux_65 S
  have hb := cardLeOne S
  have hb₀ := cardNonneg S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 := mul_pos (pow_pos (by linarith) _) S.valuePos_41
  have total : S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) =
      S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) := by field_simp [S.valuePos_41.ne']
  have up : 1 + 2 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WCP.inrE dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WCP.inrE dep) * S.elimInrDep_6) ≤ (framePre (cellA S) a S.P.Δ).card :=
    fun a ha => by linarith [cardLeFramePre_3 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine jLeRk (T₂ := framePre (cellA S) (3 * S.P.Δ) S.P.Δ) (m := fun t => rank (S.oneLeVal t))
    (k := fun t => rank (S.oneLeVal t ⊓ S.cardEqLinMap)) hV (div_pos S.ok.r_pos S.valuePos_41) (by linarith) (by linarith) hε
    (by linarith) (fun _ => valNonneg5 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => subBound_75 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [framePreLeCard_3 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, framePreEq_14, hη]
    exact cardBound_67 le_rfl (by linarith)
  · rw [total, framePreEq_14, hη]
    exact cardBound_60 (by linarith) (by linarith)
  · rw [total]
    refine (framePreLeCard_2 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ManyCoeEquivFunOnFiniteSymm
/-- 由线性关系推出该结论。 -/
theorem depGeneralPosition : ArithConstantFamilyCond_11 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPositionA t (5 * (13 * (Fintype.card (WCP.inrE dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ManyCoeEquivFunOnFiniteSymm.subLeMul_11 S rfl
  rw [RPosPiUnivIcc.frameIffMul (RPosPiUnivIcc.oneBound_81 S)] at ht
  have back : S.elimInrDep_6 * (S.P.r / S.elimInrDep_6) = S.P.r := mul_div_cancel₀ _ S.valuePos_41.ne'
  have bound : S.elimInrDep_6 * (5 * ((13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε) * (S.P.r / S.elimInrDep_6)) =
      5 * (13 * Fintype.card (WCP.inrE dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.valuePos_41, back]
    exact mul_le_mul_of_nonneg_left mass S.valuePos_41.le
  · exact (mul_le_mul_of_nonneg_left ker S.valuePos_41.le).trans_eq bound
section matrixPowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由abs_nonneg推出C₀非负。 -/
theorem valueNonneg_361 {S : ResidueParameter dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
/-- 由多项式不等式推出秩的上界。 -/
theorem submMatrixLeLift (S : ResidueParameter dep) {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
/-- 改写后证明S.X.analyticAtA恒等式。 -/
theorem analyticAtEqSub_2 (S : ResidueParameter dep) : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end matrixPowerSeries
/-- 由多项式不等式推出该结论。 -/
theorem depCount_2 : ArithConstantFamilyCond_13 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep)) := by unfold isAdicCompleteIdeal_2 cVCore; positivity
  show |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤
    2 * (isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep)) + (1 + isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep))) * |C₀| +
      10 * Fintype.card (WCP.inrE dep)) * S.P.ε * S.X.analyticAtA S.P
  generalize isAdicCompleteIdeal_2 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := valueNonneg_361 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValuationBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
/-- 由线性关系推出该结论。 -/
theorem depCount : ArithConstantFamilyCond_8 := by
  intro countAux_10 ι _ _ dep C₀ S _ t ht
  have count := countAux_10 dep
  have hC : 0 ≤ maxAux_40 (Fintype.card (WCP.inrE dep)) := by unfold maxAux_40 cVCore; positivity
  show rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
    (2 * (maxAux_40 (Fintype.card (WCP.inrE dep)) + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2) *
      S.P.ε * S.X.analyticAtA S.P
  generalize maxAux_40 (Fintype.card (WCP.inrE dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := valueNonneg_361 ht
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (submMatrixLeLift S (le_top (a := S.X.psIdl S.P))).2
  have bottomCore := (submMatrixLeLift S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomCore
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValuationBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkCore : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkCore
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [analyticAtEqSub_2 S]
/-- 由线性关系推出该结论。 -/
theorem totDep : ArithConstantFamilyCond := by
  intro tot basAux ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ maxAux_45 (sgEval dep) C₀ := by unfold maxAux_45 maxAux_40 cVCore; positivity
  show |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ (maxAux_30 (sgEval dep) C₀ + maxAux_45 (sgEval dep) C₀ + 2) * S.P.ε * S.X.analyticAtA S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have completionE := basAux dep C₀ S hS t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := submMatrixLeLift S (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := submMatrixLeLift S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ maxAux_45 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [ResidueParameter.existsAlgebraicIndepOnInjective, abs_le]
  constructor <;> linarith [analyticAtEqSub_2 S]
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M39891 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 改写后证明乘积的上界。 -/
theorem realVolume (P : BindD) {B : Type} [Fintype B] (j : B → ℕ) {κ : ℝ} (hκ : 0 < κ) (hε : 0 < P.ε)
    (hε' : 100 * (Fintype.card B + 1) * P.ε ≤ 1) (hA : 0 ≤ P.A) (hΔ : 0 ≤ P.Δ) (hAN : P.A * P.N = P.ε * κ)
    (hN : P.N ^ 2 ≤ P.ε ^ 2 * κ) (hr : P.r = (IntgGeLe.charpolyE j κ fun _ => (P.A, 0)) * P.Δ ^ Fintype.card B)
    {G : Set (B → ℝ)} (hG : ∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) {S : Set (srA B)} (hS : MeasurableSet S)
    (hvol : volume S = ENNReal.ofReal (P.Δ ^ Fintype.card B) * volume G)
    (prodMulDistribHprod : ∀ ω ∈ S, ∀ β, |(ω β).1 - P.A| ≤ 4 * P.N ∧ |(ω β).2| ≤ 4 * P.N) :
    |(exCastSubmat j κ).real S - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G) := by
  have hFiniteRangeEq : volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc (a := 0) (b := fun _ => 4 * P.N)).measure_ne_top
      (measure_mono fun x hx => ⟨fun β => (hG x hx β).1, fun β => (hG x hx β).2⟩)
  have hfin : volume S ≠ ⊤ := hvol ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFiniteRangeEq
  have hRealEqTrue : volume.real S = P.Δ ^ Fintype.card B * volume.real G := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hΔ _), Measure.real]
  have h := IntgGeLe.depLeCard j hκ hS hfin fun ω hω => IntgGeLe.charpolyEqCard j hκ hε hε' hA hAN hN (prodMulDistribHprod ω hω)
  rw [hRealEqTrue] at h
  simpa only [hr, mul_assoc] using h
/-- 清分母后证明基数恒等式。 -/
theorem charpolyEqEq_2 {B : Type} [Fintype B] (j : B → ℕ) (A d : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (d * σ) ^ Fintype.card B * σ ^ Fintype.card B =
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * d ^ Fintype.card B := by
  simp only [IntgGeLe.charpolyE, IntgGeLe.powEq_89 _ hσ, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, mul_pow]
  field_simp
  ring
/-- 清分母后证明指数至少为一。 -/
theorem oneLeMaxSqrt (b n : ℕ) {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ maxSqrt b n ε ∧ 20 * (n : ℝ) ≤ maxSqrt b n ε ∧
      Real.exp (-(maxSqrt b n ε / (4 * n)) ^ 2) * 3 ^ b ≤ ε ^ 2 * ε ^ b := by
  have hn0Aux : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := (b + 2) * Real.log (1 / ε) + b * Real.log 3 with hX
  have hl : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have realAux_36 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hClosedBallMembership : 0 ≤ X := by positivity
  set M : ℝ := max 5 (Real.sqrt X) with hM
  have hA : maxSqrt b n ε = 4 * n * M := rfl
  have hq : maxSqrt b n ε / (4 * n) = M := by
    rw [hA]; exact mul_div_cancel_left₀ M (by positivity)
  have varsX_3 : 5 ≤ M := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · rw [hq]
    have extAux_17 : X ≤ M ^ 2 := by
      have h1 : Real.sqrt X ≤ M := le_max_right _ _
      have h2 := Real.sq_sqrt hClosedBallMembership
      nlinarith [Real.sqrt_nonneg X]
    have hexpAux : Real.exp (-M ^ 2) ≤ Real.exp (-X) := Real.exp_le_exp.2 (by linarith)
    have hvalAux : Real.exp (-X) * 3 ^ b = ε ^ 2 * ε ^ b := by
      have e1 : -X = ((b + 2 : ℕ) : ℝ) * Real.log ε + -((b : ℝ) * Real.log 3) := by
        rw [hX, one_div, Real.log_inv]; push_cast; ring
      rw [e1, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hε, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      have h3 : (3 : ℝ) ^ b ≠ 0 := by positivity
      field_simp
      ring
    calc Real.exp (-M ^ 2) * 3 ^ b ≤ Real.exp (-X) * 3 ^ b := by gcongr
      _ = ε ^ 2 * ε ^ b := hvalAux
/-- 由线性关系推出指数的上界。 -/
theorem expLeCharpolyEq {B : Type} [Fintype B] (j : B → ℕ) (n : ℕ) (A : ℝ) (hjn : ∀ β, j β + 1 ≤ n) :
    (Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n)) ^ Fintype.card B ≤ IntgGeLe.charpolyE j 1 fun _ => (A, 0) := by
  unfold IntgGeLe.charpolyE
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with β hβ
  rw [IntgGeLe.expEq_67 _ one_pos]
  have hj : (1 : ℝ) ≤ (j β : ℝ) + 1 := by
    have := (Nat.cast_nonneg (j β) : (0 : ℝ) ≤ _); linarith
  have hJBound_2 : (j β : ℝ) + 1 ≤ n := by exact_mod_cast hjn β
  have e : (A, (0 : ℝ)).1 ^ 2 + (A, (0 : ℝ)).2 ^ 2 = A ^ 2 := by simp
  rw [e, mul_one]
  have h1 : (2 * Real.pi * (n : ℝ))⁻¹ ≤ (2 * Real.pi * ((j β : ℝ) + 1))⁻¹ := by
    apply inv_anti₀ (by positivity)
    gcongr
  have h2 : Real.exp (-A ^ 2 / 2) ≤ Real.exp (-A ^ 2 / (2 * ((j β : ℝ) + 1))) := by
    apply Real.exp_le_exp.2
    have h3 : A ^ 2 / (2 * ((j β : ℝ) + 1)) ≤ A ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg A) (by norm_num) (by linarith)
    rw [neg_div, neg_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (2 * Real.pi * ((j β : ℝ) + 1))⁻¹]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)
/-- 清分母后证明所需的P存在。 -/
theorem charpolyEqEq_3 {B : Type} [Fintype B] (j : B → ℕ) {ε n A ρ : ℝ} (hε : 0 < ε)
    (hε' : 100 * (Fintype.card B + 1) * ε ≤ 1) (hn : 0 < n) (hjn : ∀ β, (j β : ℝ) + 1 ≤ n)
    (hA₁ : 1 ≤ A) (hAn : 20 * n ≤ A)
    (finsuppSingle_53 : Real.exp (-(A / (4 * n)) ^ 2) * 3 ^ Fintype.card B ≤ ε ^ 2 * ε ^ Fintype.card B)
    (hρ : 0 < ρ) (htailAux_3 : 5 * (ε / A) ≤ ρ)
    (htail : (∑ β, ((j β : ℝ) + 1)) / ρ ^ 2 ≤
      ε ^ 2 * ((IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * (ε * (ε / A)) ^ Fintype.card B)) :
    ∀ σ, max 3 (8 / (ε * (ε * (ε / A)))) ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧
      P.ε = ε ∧ P.SrLam j (σ ^ 2) ∧
      (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * (ε / A)) ^ Fintype.card B * ((ε / A) / Fintype.card B) ^ Fintype.card B
        ≤ P.r * volume.real (coeffCond B P.N) := by
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hA : 0 < A := one_pos.trans_le hA₁
  set ν := ε / A with hν
  have hDivPos3 : 0 < ν := by positivity
  have hDivLeSelfEq_2 : ν ≤ ε := div_le_self hε.le hA₁
  have hMulEqMulDivCancel : A * ν = ε := by rw [hν]; field_simp
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hc₀ : 0 < c := mul_pos (Finset.prod_pos fun β _ => IntgGeLe.valuePos_56 _ one_pos _) (by positivity)
  intro σ hValuationGt
  have hLeMaxLeftEq_16 : 3 ≤ σ := (le_max_left _ _).trans hValuationGt
  have hσ : 0 < σ := by linarith
  have hbig : 8 ≤ σ * (ε * (ε * ν)) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hValuationGt)
  let P : BindD :=
    { A := A * σ, N := ν * σ, Δ := ε * (ν * σ), R := ρ * σ, ε := ε, s := A * σ / (2 * n)
      r := (IntgGeLe.charpolyE j (σ ^ 2) fun _ => (A * σ, 0)) * (ε * (ν * σ)) ^ b }
  have hr : P.r * σ ^ b = c := by simpa only [P, hc, hb, mul_assoc] using charpolyEqEq_2 j A (ε * ν) hσ
  have hr₀ : 0 < P.r := (mul_pos_iff_of_pos_right (pow_pos hσ b)).1 (hr ▸ hc₀)
  have hN : 0 < P.N := mul_pos hDivPos3 hσ
  have hΔ : 0 < P.Δ := mul_pos hε hN
  have hNBound_11 : P.Δ ≤ P.N := mul_le_of_le_one_left hN.le hε₁
  have hflatA := @realVolume P B _ j (σ ^ 2) (by positivity) hε hε' (mul_pos hA hσ).le hΔ.le
    (show A * σ * (ν * σ) = ε * σ ^ 2 by rw [← hMulEqMulDivCancel]; ring)
    (show (ν * σ) ^ 2 ≤ ε ^ 2 * σ ^ 2 by rw [mul_pow]; gcongr) rfl
  refine ⟨P, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine
      { ε_pos := hε, cardDepLe := hε', variableChangeEq := rfl, cartanMatrixPosDef := mul_pos hA hσ
        facBd := show 8 ≤ ε * (ε * (ν * σ)) by linarith
        hMulBound_2 := show 5 * (ν * σ) ≤ ρ * σ by nlinarith
        r_pos := hr₀
        hMulBound_9 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_6 hG) (P.volumeEqENNReal_2 hΔ.le hG) ?_
        hMulBound_18 := fun G hG hG' => hflatA hG' (P.measurableSetSubring_5 hG) (P.volumeEqENNReal_5 hΔ.le hG) ?_
        tail := ?_
        hValueNonneg_16 := show 0 ≤ A * σ / (2 * n) by positivity
        completionE := fun β => ?_
        small := ?_ }
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rintro ω ⟨hvAux, hx⟩ β
      have h₁ := hvAux β
      have h₂ := hG' _ hx β
      simp only [morGt, BindD.y, abs_le] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · refine (IntgGeLe.realLeSum j (by positivity) (mul_pos hρ hσ)).trans ?_
      have h₁ : P.r * P.Δ ^ b = c * (ε * ν) ^ b := by
        rw [← hr]
        simp only [P, mul_pow]
        ring
      rw [h₁, mul_pow, mul_div_mul_right _ _ (by positivity)]
      exact htail
    ·
      have hq : 5 * σ ≤ A * σ / (4 * n) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have h₁ : A * σ / n ≤ (P.A + P.Δ) / (j β + 1) :=
        div_le_div₀ (add_pos (mul_pos hA hσ) hΔ).le (le_add_of_nonneg_right hΔ.le) (by positivity) (hjn β)
      have h₂ : P.N ≤ σ := mul_le_of_le_one_left hσ.le (hDivLeSelfEq_2.trans hε₁)
      have h₃ : A * σ / n = 4 * (A * σ / (4 * n)) := by field_simp
      have h₄ : P.s = 2 * (A * σ / (4 * n)) := by
        simp only [P]
        field_simp
        norm_num
      linarith
    · have h₁ : -P.s ^ 2 / (4 * σ ^ 2) = -(A / (4 * n)) ^ 2 := by
        simp only [P]
        field_simp
        norm_num
      rw [h₁, show P.Δ = ε * P.N from rfl, mul_pow 3, mul_pow ε, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right finsuppSingle_53 (pow_nonneg hN.le _)
  · have h₁ : c * (ν / b) ^ b = P.r * (P.N / b) ^ b := by
      rw [← hr, mul_assoc, ← mul_pow]
      congr 2
      simp only [P]
      ring
    rw [h₁]
    exact mul_le_mul_of_nonneg_left (cardLeVolume hN) hr₀.le
/-- 清分母后证明CardMaxSqrtCond。 -/
theorem cardMulNonneg : CardMaxSqrtCond := by
  intro B _ j n ε hε hε' hn hjn
  set b := Fintype.card B with hb
  have hε₁ : ε ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hε.le]
  have hn0Aux : (0 : ℝ) < n := by exact_mod_cast hn
  have hJBound_2 : ∀ β, (j β : ℝ) + 1 ≤ n := fun β => by exact_mod_cast hjn β
  obtain ⟨hA₁, hAn, finsuppSingle_53⟩ := oneLeMaxSqrt b n hn hε hε₁
  have helimAux := expLeCharpolyEq j n (maxSqrt b n ε) hjn
  have hA : 0 < maxSqrt b n ε := by linarith
  have hDivPos3 : 0 < maxSqrtExp b n ε := div_pos hε hA
  have hMaxSqrtEq : maxSqrtExp b n ε = ε / maxSqrt b n ε := rfl
  set A := maxSqrt b n ε with hAEqAdd
  set ν := maxSqrtExp b n ε with hν
  set c := (IntgGeLe.charpolyE j 1 fun _ => (A, 0)) * (ε * ν) ^ b with hc
  have hclAux : expMaxSqrt b n ε ≤ c := mul_le_mul_of_nonneg_right helimAux (by positivity)
  have hcl0 : 0 < expMaxSqrt b n ε := by
    have h1 : 0 < Real.exp (-A ^ 2 / 2) / (2 * Real.pi * n) := by positivity
    exact mul_pos (pow_pos h1 _) (pow_pos (mul_pos hε hDivPos3) _)
  have hsum : (∑ β, ((j β : ℝ) + 1)) ≤ b * n := by
    calc (∑ β, ((j β : ℝ) + 1)) ≤ ∑ _β : B, (n : ℝ) := Finset.sum_le_sum fun β _ => hJBound_2 β
      _ = b * n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set D := ε ^ 2 * (expMaxSqrt b n ε * (ε * ν) ^ b) with hD
  have hD0 : 0 < D := mul_pos (pow_pos hε 2) (mul_pos hcl0 (pow_pos (mul_pos hε hDivPos3) _))
  set Y := (b * n : ℝ) / D with hY
  have hY0Aux : 0 ≤ Y := div_nonneg (by positivity) hD0.le
  have hMaxSqrtEqMax : maxSqrt_2 b n ε = max (5 * ν) (Real.sqrt Y) := rfl
  have kAux : 0 < maxSqrt_2 b n ε := lt_of_lt_of_le (by positivity : (0:ℝ) < 5 * ν) ((le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm)
  have hMaxSqrtEqBy : Y ≤ maxSqrt_2 b n ε ^ 2 := by
    have h1 : Real.sqrt Y ≤ maxSqrt_2 b n ε := (le_max_right (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
    have h2 := Real.sq_sqrt hY0Aux
    nlinarith [Real.sqrt_nonneg Y]
  have htail : (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
    calc (∑ β, ((j β : ℝ) + 1)) / maxSqrt_2 b n ε ^ 2 ≤ (b * n : ℝ) / maxSqrt_2 b n ε ^ 2 :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ ≤ D := by
          rw [div_le_iff₀ (by positivity)]
          have hPowEqLtTwoPowSelf_2 : D * Y = b * n := by rw [hY]; field_simp
          nlinarith
      _ ≤ ε ^ 2 * (c * (ε * (ε / A)) ^ b) := by
          rw [hD, ← hMaxSqrtEq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hclAux (by positivity)) (by positivity)
  have htailAux_3 : 5 * (ε / A) ≤ maxSqrt_2 b n ε := by rw [← hMaxSqrtEq]; exact (le_max_left (5 * ν) (Real.sqrt Y)).trans_eq hMaxSqrtEqMax.symm
  have hvAux : 0 < (ν / b) ^ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h]
    · positivity
  refine ⟨hA, mul_pos hcl0 hvAux, fun σ hσ => ?_⟩
  obtain ⟨P, h1, h2, h3, h4, h5, h6Aux⟩ := charpolyEqEq_3 j hε hε' hn0Aux hJBound_2 hA₁ hAn finsuppSingle_53 kAux htailAux_3 htail σ hσ
  refine ⟨P, h1, h2, h3, h4, h5, le_trans ?_ h6Aux⟩
  show expMaxSqrt b n ε * (ν / b) ^ b ≤ c * ((ε / A) / b) ^ b
  rw [← hMaxSqrtEq]
  exact mul_le_mul_of_nonneg_right hclAux hvAux.le
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M51700 -/
/- 比较高斯几何中的秩和维特坐标空间的维数比。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamilyCore
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 由线性关系推出该结论。 -/
theorem depWide : ArithConstantFamilyCond_2 := by
  intro depAux_140 encardBoundDep encardBd2
  intro ι _ _ dep C₀ S hε t h z T θ hT
  have hτ := ProbabilityMono.submGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmLe S t (ProbabilityMono.distSubmLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgebraicIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submDep_11 z T θ')) (S.subDep t (S.submDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith
/-- 由线性关系推出该结论。 -/
theorem depSubm_3 : ArithConstantFamilyCond_3 := by
  intro depAux_140 encardBound_21 encardBd2
  intro ι _ _ dep C₀ S hε t h ω γ hω mulReal
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  show _ ≤ maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (encardBound_21 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := encardBd2 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  have split : maxAux_37 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_30 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P := by
    simp only [maxAux_37, sgEval]; ring
  rw [split]
  linarith
section depAux_167
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
/-- 由S.h.bas推出维数恒等式。 -/
theorem finrankEqCard_14 (S : ResidueParameter dep) :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
/-- 化简后证明基数为正。 -/
theorem cardPos_13 (S : ResidueParameter dep) : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
/-- 由线性关系推出基数非负。 -/
theorem cardNonneg_11 (S : ResidueParameter dep) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    0 ≤ finrankAux b b' ∧ finrankAux b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrankEqCard_14 S))
  rw [finrankAux]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
/-- 清分母后证明维数的上界。 -/
theorem analyticAtFinrank_2 (S : ResidueParameter dep) (t : WCP.inrE dep → ℕ)
    (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |finrankAux b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (finrankAux b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 (cardPos_13 S)
  obtain ⟨low, high⟩ := cardNonneg_11 S b b'
  have factor : finrankAux b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (finrankAux b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      finrankAux b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [finrankEqCard_14 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
/-- 借助单调性证明乘积的上界。 -/
theorem analyticAtBound_2 (S : ResidueParameter dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
/-- 由定义得S.X.psIdl等条件同时成立。 -/
theorem subDepLeMax_2 (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (dep : ι → ℕ) (C₀ : ℝ) (S : ResidueParameter dep) (hS : S.P.ε ≤ 1)
    (t : WCP.inrE dep → ℕ) (ht : S.GeneralPositionA t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgebraicIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (depAux_144 dep C₀ S hS t ht z T θ hT).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (depAux_143 dep C₀ S hS t ht ω γ h₁ h₂).trans (analyticAtBound_2 S (le_max_right _ _))⟩
end depAux_167
/-- 整理多项式得该结论。 -/
theorem depMax : ArithConstantFamilyCond_7 := by
  intro depAux_141 depAux_144 depAux_143 depAux_140 encardBound_21
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) with hC
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, S.Pair (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgebraicIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have hp := subDepLeMax_2 depAux_144 depAux_143 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgebraicIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' h₁ h₂ =>
    (depAux_140 dep _ S hS t ht Z' h₁ h₂).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgebraicIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (finrankAux (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end Arithmetic.E.ConstantFamilyCore
end
end

/- P.M45997 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由S.X构造valLePow3。 -/
abbrev valLePow3 : LocalGeometry R where
  X := S.X
  isoWithEq g x y := Subtype.ext (S.filterEq_18 g x.1 y.1)
  projectiveVarieties_8 g t x := Subtype.ext (S.filterEq_7 g t x.1)
  mat11 g x y := S.matrixEq_389 g x.1 y.1
  D := S.D
  valNonneg4 := S.valNonneg4
  natAbsEqMul2 := S.natAbsEqMul2
  antisymmInvSmulSmulEq := S.antisymmInvSmulSmulEq
  lowerSemicontinuousAux := S.lowerSemicontinuousAux
  bdd := S.isBddGtFm
  clip := S.truncate
  hClipMemBdd a x := S.filterMemLam a x.1 x.2
  repLeastLe := S.repLeastLe
  shortLipschitzWithLe := S.shortLipschitzWithLe
  tendstoGtAtTop_11 := S.tendstoGtAtTop_11
  bdd_smul _ t _ h := lam5.smul h t
  κ := S.κ
  hValuePos_7 := S.hValuePos_7
  K := S.K
  combEq_2 := S.combEq_2
  locLamGt := S.locLamGt
  impSmulGt := S.impSmulGt
  impLocEq := S.impLocEq
  updateEq_2 := S.updateEq_2
  mulBoundAux_50 := S.mulBoundAux_50
  B 𝔭 := (S.surjIffVal 𝔭).B
  ν 𝔭 := (S.surjIffVal 𝔭).ν
  limTop 𝔭 := (S.surjIffVal 𝔭).limTop
  subgroupEquiv_5 _ g x h := (S.bGt h).subgroupEquiv_5 g x
  hDistBound _ x y h := (S.bGt h).hDistBound x y
  hDistEq_3 _ x h := (S.bGt h).hDistEq_3 x
  distZero _ x h := (S.bGt h).distZero x
  valueEqZero_54 _ x h := (S.bGt h).valueEqZero_54 x
  natAbsEqMul _ t x p h := (S.bGt h).natAbsEqMul t x p
  subgroupEquiv_6 _ g x p h := (S.bGt h).subgroupEquiv_6 g x p
  subLeDist_3 _ x y p q h := (S.bGt h).subLeDist_3 x y p q
  matrixBound_9 _ x z h := (S.bGt h).matrixBound_9 x z
  hDistBound_4 _ x p h := (S.bGt h).hDistBound_4 x p
  col := S.depthBound_5
  distLeE := S.distLeE
end IndepH
end APF.Ultralimits
end
end

/- P.M31496 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 取sa3为ℕ → S.A.M.Sub Unit。 -/
abbrev sa3 : Type := ℕ → S.A.M.Sub Unit
/-- 由CRL.subGt推出所需的N存在。 -/
theorem subGt : ∃ (N : Type) (_ : CRL N), Nonempty (CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) N) :=
  CRL.subGt R.U _ 1 fun _ => S.A.mass.le
/-- 取SubGtCarrier为S.subGt.choose。 -/
def SubGtCarrier : Type := S.subGt.choose
/-- 给出CRL的实例。 -/
instance : CRL S.SubGtCarrier := S.subGt.choose_spec.choose
/-- 由some构造hyperfilterNeMul。 -/
def hyperfilterNeMul : CRL.UFProd R.U (fun _ => S.A.M.Sub Unit) S.SubGtCarrier := S.subGt.choose_spec.choose_spec.some
/-- 取idlInc为S.hyperfilterNeMul.cls。 -/
abbrev idlInc : LatticeHom S.sa3 S.SubGtCarrier := S.hyperfilterNeMul.cls
/-- 由map_sup'推出并恒等式。 -/
theorem idealInc (T T' : S.sa3) : S.idlInc (T ⊔ T') = S.idlInc T ⊔ S.idlInc T' := S.idlInc.map_sup' _ _
/-- 由map_inf'推出交恒等式。 -/
theorem idealInc2 (T T' : S.sa3) : S.idlInc (T ⊓ T') = S.idlInc T ⊓ S.idlInc T' := S.idlInc.map_inf' _ _
/-- 由surj构造matAckMem。 -/
def matAckMem (T : S.SubGtCarrier) : S.sa3 := (S.hyperfilterNeMul.surj T).choose
/-- 由surj推出S.idlInc恒等式。 -/
theorem idealInclusionEqT (T : S.SubGtCarrier) : S.idlInc (S.matAckMem T) = T := (S.hyperfilterNeMul.surj T).choose_spec
/-- 由S.lam构造hySumMem。 -/
def hySumMem (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i
/-- 由mvPIffHyperfilter构造supId。 -/
def supId (x : S.X) : L2F S.SubGtCarrier := S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem (S.rep x))
/-- 汇集word、deg等数据。 -/
structure mat24 (T : S.sa3) : Prop where
  word : ∀ i, S.A.StepGen (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)
/-- 由S.lam构造lamAbs。 -/
def lamAbs (T : S.sa3) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • L2F.ofLatEl (T i)).shift (-(⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ))
open Classical in
/-- 按条件分段定义isAlgIsRing。 -/
def isAlgIsRing (T : S.sa3) : S.X := if h : ∃ x : S.X, S.RepresentsFn (S.lamAbs T) x.1 then h.choose else 0
/-- 逐点定义rHEqSupp。 -/
def rHEqSupp (T : S.sa3) : ℝ := ultralimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)
/-- 取P₀为.inf (u₀ R)。 -/
abbrev P₀ (R : UFTopUnif) : valSr := .inf (u₀ R)
/-- 由S.valLePow3.limTop构造indepCond。 -/
def indepCond (x z : S.X) : ℝ := S.valLePow3.limTop (P₀ R) x (S.valLePow3.ν (P₀ R) z)
/-- 由S.rHEqSupp构造matrixPowerSeries。 -/
def matrixPowerSeries (z : S.X) (T : S.sa3) : ℝ := S.rHEqSupp T + S.indepCond (S.isAlgIsRing T) z
/-- 要求S.mat24等条件同时成立。 -/
def valPrimes (z : S.X) (T : S.sa3) : Prop := S.mat24 T ∧ S.matrixPowerSeries z T = 0
/-- 以求和定义withZeroMultiplicative。 -/
def withZeroMultiplicative (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)
/-- 以求和定义logRel。 -/
def logRel (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.realize ℓ U) ((S.A.pl ℓ).T.subA (φ * m.factorization ℓ) (S.A.realize ℓ U'))).toReal
/-- 逐点定义lengthA。 -/
def lengthA (u : ℕ → ℕ) (g : ℝ) (T T' : S.sa3) : ℝ :=
  ultralimit R.U fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)
/-- 由Nat.Primes构造arithActionSubring。 -/
abbrev arithActionSubring : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit
/-- 汇集tm、opTgt等数据。 -/
structure SubalgebraMatrixTendstoLamData (T : S.sa3) (V : S.arithActionSubring) : Prop where
  tm : S.mat24 T
  opTgt : Tendsto (fun p : ℕ × Nat.Primes => RLat.rkDist (S.A.red p.2 (T p.1)) (V p)) R.filterPrimes (𝓝 0)
end IndepH
/-- 要求y.step的上界。 -/
def StepCond_4 {L : Type*} [CRL L] (y y' : L2F L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a
end APF.Ultralimits
end
end

/- P.M82282 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.L2F
open RMA
variable {L : Type*} [CRL L] {T K : L} {x : L2F L} {c : ℝ}
/-- 化简后证明交的上界。 -/
private theorem stepBoundAux_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatEl T).step a ⊓ (ofLatEl K).step b ≤ (ofLatEl (T ⊔ K)).step a ⊓ (ofLatEl (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ofLatEl T).anti h)).trans ?_)
  · simp only [stepEqBot2]
    split_ifs <;> simp
  · simp only [stepEqBot2]
    split_ifs <;> simp
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem iInfMonoEq (T K : L) : (APF.RMA.box (ofLatEl T) (ofLatEl K)) = (APF.RMA.box (ofLatEl (T ⊔ K)) (ofLatEl (T ⊓ K))) := by
  refine xEqY7 (fun c => ?_) ?_
  · rw [stepEqIcc, stepEqIcc]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (stepBoundAux_41 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact stepBoundAux_41 K T h
  · simp only [addE, matIdEq, RLat.val_sup_add_val_inf, le_refl]
end APF.L2F
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 化简后证明APF.totalRank为一。 -/
theorem oneEq_61 : APF.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam4 (by simpa only [TransIsLtOne.matE7] using tendsto_const_nhds)
/-- 改写后证明距离恒等式。 -/
private theorem distEq_160 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.hySumMem y i) (S.hySumMem y' i) = dist (y i) (y' i) / S.lam i := by
  rw [hySumMem, hySumMem, RMA.distE, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
/-- 整理多项式得RMA.cPair恒等式。 -/
private theorem matrixEq_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RMA.cPair (S.hySumMem y i) (S.hySumMem y' i) = RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, mat4, matE2, NNReal.coe_inv, NNReal.coe_natCast]
  ring
/-- 改写后证明S.hySumMem恒等式。 -/
private theorem lamEq_87 (y : ℕ → S.A.M.F) (i : ℕ) : (S.hySumMem y i).mom1 = (y i).mom1 / S.lam i := by
  rw [hySumMem, L2F.mul2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
/-- 由线性关系推出S.hySumMem恒等式。 -/
private theorem stepEq_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [hySumMem, L2F.stepBd ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
/-- 由线性关系推出L2F.FilterDist。 -/
private theorem lowIntFilterUpwards {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    L2F.FilterDist R.U (S.hySumMem y) := by
  refine .lowInt (a + 1) ?_
  filter_upwards [h, S.lamBound_3] with i hi h₁
  refine ((hi.exComputableCase.smul _).mono ?_).lamE2
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith
/-- 化简后证明L2F.FilterDist。 -/
private theorem RepresentsFn.lamGt (h : S.RepresentsFn y x.1) : L2F.FilterDist R.U (S.hySumMem y) := by
  refine .rootFilter fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', lowIntFilterUpwards lab, ?_⟩
  simp only [distEq_160]
  exact (h.tendstoGtDist rep).eventually_le_const close
/-- 化简后证明L2F.FilterDist等条件同时成立。 -/
theorem RepresentsFn.supEqEq_11 (h : S.RepresentsFn y x.1) : L2F.FilterDist R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPIffHyperfilter (S.hySumMem y) = S.supId x := by
  refine ⟨h.lamGt, dist_eq_zero.1 ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtDist h.lamGt (RepresentsFn.lamGt (S.inlCondRep x))
  simp only [distEq_160] at lim
  exact (tendsto_nhds_unique lim (h.tendstoGtDist (S.inlCondRep x))).trans (dist_self _)
/-- 化简后证明S.supId。 -/
theorem supEq_8 : MetricSpaceMatrixSlData S.supId := by
  refine ⟨fun x z => ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtLim (RepresentsFn.lamGt (S.inlCondRep x)) (RepresentsFn.lamGt (S.inlCondRep z))
  simp only [matrixEq_551] at lim
  exact tendsto_nhds_unique lim (RepresentsFn.tendstoGtLim (S.inlCondRep x) (S.inlCondRep z))
/-- 化简后证明S.supId为零。 -/
theorem supEqEqZero (x : S.X) : (S.supId x).mom1 = 0 := by
  have lim := S.hyperfilterNeMul.tendstoGtLim2 (RepresentsFn.lamGt (S.inlCondRep x))
  simp only [lamEq_87] at lim
  exact tendsto_nhds_unique lim (S.inlCondRep x).1.mean.tendsto_div_nhds_zero
/-- 改写后证明Function.Injective。 -/
theorem injSup : Function.Injective S.supId := fun x z h =>
  dist_eq_zero.1 (by rw [← supEq_8.distEq_32, h, dist_self])
/-- 由2推出S.idlInc的上界。 -/
private theorem monotoneInc (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idlInc T ≤ S.idlInc T' :=
  S.hyperfilterNeMul.clsIffTendsto.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (relEqZero hi).symm))
/-- 由线性关系推出S.idlInc的上界。 -/
theorem RepresentsFn.idealInclusionLeCls (h : S.RepresentsFn y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.idlInc (fun i => (y i).step (b i)) ≤ (S.supId x).step β := by
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine le_iInf₂ fun c hc => monotoneInc ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)
/-- 由线性关系推出S.supId的上界。 -/
theorem RepresentsFn.supEqLeIdealInclusion (h : S.RepresentsFn y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.supId x).step β ≤ S.idlInc fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.supEqEq_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine (iInf₂_le c hc').trans (monotoneInc ?_)
  filter_upwards [hb.eventually_le_const hc, S.lamBound_3] with i hi h₁
  rw [stepEq_64 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)
/-- 由tendstoFilter推出乘积的上界。 -/
private theorem cLeLam_2 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendstoGtLam_3.atTop_mul_atTop₀ UFTopUnif.tendstoFilter).eventually_ge_atTop c
/-- 由线性关系推出所需的C存在。 -/
private theorem mat24.filterLeDeg (h : S.mat24 T) (h' : S.mat24 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', cLeLam_2 (S := S) 4] with i hi hi' four
  have main := S.d.degBd (h.word i) (h'.word i)
  have polyMvP2 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith
/-- 由AGG.smsSup推出S.mat24。 -/
theorem mat24.smEqTop (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊔ T') :=
  ⟨fun i => AGG.smsSup (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (AGG.smsInf (h.word i) (h'.word i))))⟩
/-- 由AGG.smsInf推出S.mat24。 -/
theorem mat24.degLeN (h : S.mat24 T) (h' : S.mat24 T') : S.mat24 (T ⊓ T') :=
  ⟨fun i => AGG.smsInf (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (AGG.smsSup (h.word i) (h'.word i))))⟩
/-- 由线性关系推出所需的C存在。 -/
private theorem mat24.filterLeLam (h : S.mat24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith
/-- 沿滤子验证Tendsto。 -/
theorem mat24.tendstoGtDeg (h : S.mat24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.rHEqSupp T)) := by
  obtain ⟨C, hC⟩ := h.filterLeLam
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, cLeLam_2 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]
/-- 化简后证明BinFm.IntStep。 -/
private theorem ceilNonposOne (U : S.A.M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by simp), L2F.stepEqBot3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2F.stepEqBot2, low, high]
/-- 由h₀推出属于Set.Icc。 -/
private theorem lamMemIcc (T : S.sa3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FMS.rank (T i) := CRL.padicNonneg (T i)
  have h₁ : FMS.rank (T i) ≤ 1 := (CRL.leTopNonnegLe (T i)).trans_eq (TransIsLtOne.matE7 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩
/-- 由线性关系推出BinFm.IntStep。 -/
theorem supportMonomialLam (T : S.sa3) (i : ℕ) : BinFm.IntStep (S.lamAbs T i) (S.lam i) := by
  have lab := (ceilNonposOne (T i)).smul (S.lam i)
  have shift := lamMemIcc T i
  refine ⟨?_, ?_, lab.exComputableCase.high _ ?_⟩
  · simpa only [lamAbs, Int.cast_neg] using (lab.natAbsA (-⌊(S.lam i : ℝ) * FMS.rank (T i)⌋)).1
  · rw [lamAbs, L2F.natAbsEqStep, L2F.arLeftMat, L2F.zEqCone]
    split_ifs
    · exact L2F.constEqTop2 (by linarith [shift.2])
    · exact L2F.stepEqTop _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]
/-- 整理多项式得S.lamAbs恒等式。 -/
private theorem fractEq_2 (T : S.sa3) (i : ℕ) : (S.lamAbs T i).mom1 = Int.fract (S.lam i * FMS.rank (T i)) := by
  rw [lamAbs, L2F.natAbsEqAdd, L2F.mul2, L2F.matIdEq, TransIsLtOne.matE7, Int.fract, FMS.subCardEq,
    NNReal.coe_natCast]
  ring
/-- 改写后证明S.d.D恒等式。 -/
private theorem lamEq_47 (T : S.sa3) (i : ℕ) : S.d.D (S.lamAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamAbs, S.d.natAbsEqMul2, S.d.degE, NNReal.coe_natCast, mul_neg]
/-- 整理多项式得S.IntLog。 -/
private theorem mat24.wordSmul (h : S.mat24 T) : S.IntLog (S.lamAbs T) := by
  refine ⟨fun i => ((AGG.IsFinGenerated.adjTop (h.word i)).smul _).natAbsA _, ⟨S.lam, supportMonomialLam T, TransIsLtOne.lamEqFilter S⟩,
    TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [fractEq_2, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.filterLeLam
    refine .of_bound C ?_
    filter_upwards [hC, TransIsLtOne.lamPos S] with i hi pos
    rw [lamEq_47, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)
/-- 改写后证明S.RepresentsFn。 -/
theorem mat24.inlCond_3 (h : S.mat24 T) : S.RepresentsFn (S.lamAbs T) (S.isAlgIsRing T).1 := by
  obtain ⟨w, hw⟩ := h.wordSmul.idealBd2 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (supportMonomialLam T i).exComputableCase.filterLeB (Nat.cast_nonneg _) (TransIsLtOne.matE7 S.A).le⟩
  have bdd : w ∈ S.lam5 1 := ⟨_, hw, .of_forall fun i => by simpa using supportMonomialLam T i⟩
  have ex : ∃ x : S.X, S.RepresentsFn (S.lamAbs T) x.1 := ⟨⟨w, lam5.powDvdIdeal bdd⟩, hw⟩
  rw [isAlgIsRing, dite_eq_left ex]
  exact ex.choose_spec
/-- 由线性关系推出S.ht恒等式。 -/
theorem mat24.negCongrEq (h : S.mat24 T) : S.ht (S.lamAbs T) = -S.rHEqSupp T := by
  refine subEqZeroAbsNonposIffGt (h.tendstoGtDeg.neg.congr' ?_)
  filter_upwards [S.lamBound_3] with i h₁
  rw [lamEq_47, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]
/-- 由h.inlCond_3推出S.D的上界。 -/
theorem mat24.inlCondTransEqLe (h : S.mat24 T) : S.D (S.isAlgIsRing T) ≤ -S.rHEqSupp T := (S.csInfLeInlCondLe h.inlCond_3).trans_eq h.negCongrEq
/-- 逐点验证S.hySumMem恒等式。 -/
private theorem natAbsEq_27 (T : S.sa3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamAbs T) i =
    (L2F.ofLatEl (T i)).shift (-(((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine L2F.ext (funext fun a => ?_)
  rw [stepEq_64 _ hi, lamAbs, L2F.natAbsEqStep, L2F.natAbsEqStep, L2F.stepBd ne, NNReal.coe_natCast]
  congr 1
  field_simp
/-- 清分母后证明Tendsto。 -/
private theorem tendstoGtLam_29 (T : S.sa3) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FMS.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.idlInc T))) := by
  have small := TransIsLtOne.tendstoGtLam_5 S (f := fun i => Int.fract (S.lam i * FMS.rank (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.hyperfilterNeMul.tendstoGtTop8 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.lamBound_3] with i h₁
  rw [Int.fract, FMS.subCardEq]
  field_simp
  ring
/-- 改写后证明S.supId恒等式。 -/
theorem mat24.supEqEqIdealInclusion (h : S.mat24 T) : S.supId (S.isAlgIsRing T) = (L2F.ofLatEl (S.idlInc T)).negShift := by
  rw [← h.inlCond_3.supEqEq_11.2, S.hyperfilterNeMul.limsupMonoEq (S.lamBound_3.mono fun _ => natAbsEq_27 T),
    (S.hyperfilterNeMul.natAbsEq_18 (S.hyperfilterNeMul.cls3 T).1 (tendstoGtLam_29 T).neg).2, (S.hyperfilterNeMul.cls3 T).2, L2F.negShift,
    L2F.matIdEq]
/-- 改写后证明MetricCone.cPair恒等式。 -/
theorem mat24.matrixEq_370 (h : S.mat24 T) (x : S.X) : MetricCone.cPair (S.isAlgIsRing T) x = RMA.cPair (L2F.ofLatEl (S.idlInc T)) (S.supId x) := by
  rw [← supEq_8.cPair, h.supEqEqIdealInclusion, L2F.negShift, L2F.mat33, supEqEqZero, mul_zero, add_zero]
/-- 改写后证明距离的上界。 -/
theorem mat24.distLeIdealInclusion (h : S.mat24 T) (h' : S.mat24 T') : dist (S.isAlgIsRing T) (S.isAlgIsRing T') ^ 2 ≤ rkDist (S.idlInc T) (S.idlInc T') := by
  rw [← supEq_8.distEq_32, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, ← L2F.dist19]
  exact pow_le_pow_left₀ dist_nonneg (L2F.distBd2 oneEq_61 _ _) 2
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem addEqNegAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 改写后证明box恒等式。 -/
theorem mat24.supEqBoxEq (h : S.mat24 T) (h' : S.mat24 T') :
    ((APF.Ultralimits.MetricCone.box (S.isAlgIsRing T) (S.isAlgIsRing T')) : S.X) = (APF.Ultralimits.MetricCone.box (S.isAlgIsRing (T ⊔ T')) (S.isAlgIsRing (T ⊓ T'))) := by
  refine injSup ?_
  rw [supEq_8.box, supEq_8.box, h.supEqEqIdealInclusion, h'.supEqEqIdealInclusion, (h.smEqTop h').supEqEqIdealInclusion, (h.degLeN h').supEqEqIdealInclusion, addEqNegAddRevEq, addEqNegAddRevEq,
    S.idealInc, S.idealInc2, L2F.iInfMonoEq]
end IndepH
end APF.Ultralimits
end
end

/- P.M69696 -/
/- 借助坐标重排研究随机变量的独立性。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.InfLeSupIsLat
open RMA
section Order
variable {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] {r : ℕ} {Y Z : ℤ → L}
/-- 改写后证明属于Finset.Ioc。 -/
private theorem iocBound_15 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) := by
  have total : ∀ a b, a ∈ Set.range Y ∪ Set.range Z → b ∈ Set.range Y ∪ Set.range Z → a ≤ b ∨ b ≤ a := by
    rintro _ _ (⟨i, rfl⟩ | ⟨i, rfl⟩) (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (le_total j i).imp (fun h => hY.anti h) fun h => hY.anti h
    · exact hc i j
    · exact (hc j i).symm
    · exact (le_total j i).imp (fun h => hZImpl.anti h) fun h => hZImpl.anti h
  have main := NumRk10.iocBd hY hZImpl (q := 2 * r) Nat.lt_two_pow_self.le h0
    (fun a => a ∈ Set.range Y ∪ Set.range Z) (fun j => ⟨.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩⟩)
    (fun a b ha hb => ?_) (fun a b ha hb => ?_) χ h₀ 0 fun a b ha hb => ?_
  · simpa only [mul_zero, sub_zero] using main
  · rcases total a b ha hb with h | h
    · rwa [sup_of_le_right h]
    · rwa [sup_of_le_left h]
  · rcases total a b ha hb with h | h
    · rwa [inf_of_le_left h]
    · rwa [inf_of_le_right h]
  · rcases total a b ha hb with h | h
    · rw [sup_of_le_right h, inf_of_le_left h, sub_zero, add_comm]
    · rw [sup_of_le_left h, inf_of_le_right h, sub_zero]
/-- 改写后证明属于Finset.Ioc。 -/
private theorem iocEq_20 (hY : NumRk10.AntiTopInfLeRightLe r Y) (hZImpl : NumRk10.AntiTopInfLeRightLe r Z) (h0 : Y (-r) = Z (-r))
    (hc : ∀ i j, Y i ≤ Z j ∨ Z j ≤ Y i) (χ : L → ℝ) (h₀ : χ ⊥ = 0) :
    ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i) =
      ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) := by
  refine le_antisymm ?_ (iocBound_15 hY hZImpl h0 hc χ h₀)
  have neg := iocBound_15 hY hZImpl h0 hc (fun a => -χ a) (by rw [h₀, neg_zero])
  simpa only [← neg_add, Finset.sum_neg_distrib, neg_le_neg_iff] using neg
end Order
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y y' : M.F} {ρ ρ' : ℕ}
/-- 用归纳法证明属于Finset.Ioc。 -/
private theorem iocEq_21 (h : BinFm.IntStep y ρ) (φ : M.Sub Unit → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ), φ (y.step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + k * (φ ⊤ + φ ⊥) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : Finset.Ioc (-((ρ + (k + 1) : ℕ) : ℤ)) (ρ + (k + 1) : ℕ) = insert (-((ρ + k : ℕ) : ℤ))
        (insert (((ρ + k : ℕ) : ℤ) + 1) (Finset.Ioc (-((ρ + k : ℕ) : ℤ)) (ρ + k : ℕ))) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hk := h.mono (Nat.le_add_right ρ k)
    rw [split, Finset.sum_insert (by simp only [Finset.mem_Ioc, Finset.mem_insert]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih, Int.cast_neg, Int.cast_add, Int.cast_one,
      Int.cast_natCast, hk.2.1, hk.2.2]
    push_cast
    ring
/-- 由线性关系推出属于Finset.Ioc。 -/
theorem iocEq_11 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (φ : M.Sub Unit → ℝ) :
    ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ (((APF.RMA.box (y) (y'))).step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) := by
  have my := suppMonomialIff.2 (h.mono (Nat.le_add_right ρ ρ'))
  have hMsE := suppMonomialIff.2 (h'.mono (Nat.le_add_left ρ' ρ))
  have floor : ⌊((ρ + ρ' : ℕ) : ℝ) / 1⌋₊ = ρ + ρ' := by rw [div_one, Nat.floor_natCast]
  obtain ⟨hY, top⟩ := my.stepEqTop3 one_pos floor.le
  obtain ⟨hZImpl, top'⟩ := hMsE.stepEqTop3 one_pos floor.le
  have merge := iocEq_20 hY hZImpl (top.trans top'.symm) (fun i j => hc _ _) (fun U => φ U - φ ⊥) (sub_self _)
  have conv := fun i => my.stepEqIcc one_pos hMsE i
  simp only [floor] at conv
  simp only [NumRk10.conv, ← conv] at merge
  have wide := iocEq_21 h φ ρ'
  have hIocEqEq_4 := iocEq_21 h' φ ρ
  have hIocEqEq_3 := iocEq_21 (h.box h') φ (ρ + ρ')
  rw [add_comm ρ' ρ] at hIocEqEq_4
  rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat] at hIocEqEq_3
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc,
    nsmul_eq_mul, wide, hIocEqEq_4, hIocEqEq_3] at merge
  have count : (2 * ((ρ + ρ' : ℕ) : ℤ) - -(2 * ((ρ + ρ' : ℕ) : ℤ))).toNat =
      2 * (((ρ + ρ' : ℕ) : ℤ) - -((ρ + ρ' : ℕ) : ℤ)).toNat := by omega
  rw [count, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add (R := ℝ)] at merge
  linarith
end OneMod
section BoundCond
variable {L : Type*} [CRL L] {y y' w w' : L2F L}
/-- 要求w.step恒等式。 -/
def Step5 (w y : L2F L) : Prop := ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, w.step a = y.step b
/-- 由inr推出StepCond_4。 -/
theorem Step5.stepCond_7 (h : Step5 w y) (h' : Step5 w' y') (hc : StepCond_4 y y') : StepCond_4 w w' := fun a b => by
  rcases h a with e | e | ⟨c, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' b with e' | e' | ⟨c', e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · exact e ▸ e' ▸ hc c c'
/-- 验证Step5。 -/
theorem Step5.natAbsA (h : Step5 w y) (c : ℝ) : Step5 (w.shift c) y := fun a => h (a - c)
/-- 改写后证明Step5。 -/
theorem stepCond_21 (y : L2F L) (a : ℝ≥0) : Step5 (y.truncate a) y := fun b => by
  rw [L2F.stepE]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨b, rfl⟩), .inr (.inl rfl)]
/-- 改写后证明Step5。 -/
theorem stepCond_11 (y : L2F L) (t : ℝ≥0) : Step5 (t • y) y := fun b => by
  rw [L2F.arLeftMat, L2F.zEqCone, L2F.constEqBot]
  split_ifs
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨_, rfl⟩)]
/-- 改写后证明StepCond_4。 -/
theorem stepCond_14 {U U' : L} (h : U' ≤ U) : StepCond_4 (L2F.ofLatEl U) (L2F.ofLatEl U') := fun a b => by
  rw [L2F.stepEqBot2, L2F.stepEqBot2]
  split_ifs <;> simp [h]
end BoundCond
section Ultralimits
variable {A : AGG} (d : ArakDeg A) {y y' : A.M.F} {ρ ρ' : ℕ}
/-- 化简后证明d.D恒等式。 -/
private theorem iocEq_5 (xEqZero : A.IsFinGenerated y) (h : BinFm.IntStep y ρ) :
    d.D y = -∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, d.deg (y.step i) := by
  simpa only [d.trivE, d.trivEqDeg] using d.ioc2 (AGG.CharZeroInj.triv A) xEqZero h
/-- 改写后证明d.D恒等式。 -/
theorem addBound_47 (xEqZero : A.IsFinGenerated y) (closeA : A.IsFinGenerated y') (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') :
    d.D ((APF.RMA.box (y) (y'))) = d.D y + d.D y' := by
  rw [iocEq_5 d (xEqZero.box closeA) (h.box h'), iocEq_5 d xEqZero h, iocEq_5 d closeA h', iocEq_11 h h' hc, neg_add]
/-- 由iocEq_11推出和式恒等式。 -/
theorem logBoundEq_4 (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ') (hc : StepCond_4 y y') (z : A.M.F) (r : ℕ) (t : ℚ) :
    d.logBd16 ((APF.RMA.box (y) (y'))) z (ρ + ρ') r t = d.logBd16 y z ρ r t + d.logBd16 y' z ρ' r t :=
  iocEq_11 h h' hc fun U =>
    d.suppGtLog (AGG.sub37 z r) (mat110 t r) U - FMS.rank U * (z.mom1 * Real.log |(t : ℝ)|)
/-- 改写后证明A.scalarIm恒等式。 -/
theorem scalarColumnImageEq_10 (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) : A.scalarIm ℓ (L2F.ofLatEl U) (L2F.ofLatEl U') = A.locJoinDefect ℓ U U' := by
  have m := suppMonomialIff.2 (ceilNonposOne U)
  have m' := suppMonomialIff.2 (ceilNonposOne U')
  have levels : Finset.Ioc (-(2 * (1 : ℕ) : ℤ)) (2 * (1 : ℕ)) = {-1, 0, 1, 2} := by decide
  have hIccEq_5 : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [AGG.scalarEqIoc ℓ one_pos m m']
  simp only [m.stepEqIcc one_pos m', div_one, Nat.floor_natCast, levels, hIccEq_5]
  norm_num [L2F.stepEqBot2, AGG.subEqBot, AGG.locJoinDefect]
  rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, (A.pl ℓ).T.rel_eq_zero_of_le (le_sup_of_le_right le_sup_left),
    (A.pl ℓ).T.rel_eq_zero_of_le le_rfl, sup_comm U', sup_comm (A.realize ℓ U')]
  simp only [ENNReal.toReal_zero, zero_add, add_zero]
/-- 整理多项式得d.primesLog恒等式。 -/
theorem primesLogEqDeg {U U' : A.M.Sub Unit} (h : A.StepGen U) (h' : A.StepGen U') (t : ℝ≥0) (c c' : ℝ) :
    d.primesLog ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c') = t * (d.deg (U ⊔ U') + d.deg (U ⊓ U') -
      d.deg U - d.deg U' - ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U') := by
  have box : (APF.RMA.box ((t • L2F.ofLatEl U).shift c) ((t • L2F.ofLatEl U').shift c')) =
      (t • ((APF.RMA.box (L2F.ofLatEl (U ⊔ U')) (L2F.ofLatEl (U ⊓ U'))))).shift (c' + c) := by
    rw [L2F.natAbsE2, boxMidEqL, L2F.natAbsE2, boxMidEqL, L2F.natAbsE, ← boxE, L2F.iInfMonoEq]
  have chain := addBound_47 d (AGG.IsFinGenerated.adjTop (h.sup h')) (AGG.IsFinGenerated.adjTop (h.inf h')) (ceilNonposOne _) (ceilNonposOne _)
    (stepCond_14 inf_le_sup)
  simp only [ArakDeg.primesLog, box, d.natAbsEqMul2, chain, d.degE, AGG.scalarColumnImageEq_6, AGG.scalarColumnImageEq_5, scalarColumnImageEq_10,
    mul_left_comm _ (t : ℝ), tsum_mul_left]
  ring
/-- 由线性关系推出所需的w存在。 -/
theorem distBd29 (xEqZero : A.IsFinGenerated y) (hy : BinFm.IntStep y ρ) (a : ℝ≥0) : ∃ w, A.IsFinGenerated w ∧ d.D w ≤ d.D y ∧
    dist w (y.truncate a).negShift ≤ 2 ∧ BinFm.IntStep w (2 * ⌈(a : ℝ)⌉₊) ∧ Step5 w y := by
  have hm := TransIsLtOne.matE7 A
  set n := ⌈(a : ℝ)⌉₊
  set m := (y.truncate n).mom1
  have mean : |m| ≤ n := TransIsLtOne.subZeroLattice hm (L2F.lowEqLeft y n) (Nat.cast_nonneg n)
  have low : -(n : ℤ) ≤ ⌈-m⌉ := by
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2, Int.le_ceil (-m)])
  have high : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate n).shift (⌈-m⌉ : ℤ), (xEqZero.inlLeDist n).natAbsA _, (TransIsLtOne.natAbs5 d _ _).trans_le (d.negLeNegMonoLe xEqZero n),
    ?_, ((TransIsLtOne.lowCeilLe hy n).natAbsA _).mono (by omega), (stepCond_21 y n).natAbsA _⟩
  have shift : dist ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift ≤ 1 := by
    have e : (y.truncate n).shift (⌈-m⌉ : ℤ) = (y.truncate n).negShift.shift (⌈-m⌉ + m) := by
      rw [L2F.negShift, L2F.natAbsE]
      congr 1
      ring
    rw [e, L2F.dist14 hm, abs_le]
    constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
  have level : dist (y.truncate n).negShift (y.truncate a).negShift ≤ 1 := by
    refine (L2F.distBd2 hm _ _).trans ((TransIsLtOne.distLeSub hm y n a).trans ?_)
    rw [NNReal.coe_natCast, abs_le]
    constructor <;> linarith [Nat.le_ceil (a : ℝ), Nat.ceil_lt_add_one a.coe_nonneg]
  linarith [dist_triangle ((y.truncate n).shift (⌈-m⌉ : ℤ)) (y.truncate n).negShift (y.truncate a).negShift]
end Ultralimits
end APF.Ultralimits.InfLeSupIsLat
end
end

/- P.M22195 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 由h.box推出BinFm.IntStep等条件同时成立。 -/
theorem iocEq_10 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : BinFm.IntStep y ρ) (h' : BinFm.IntStep y' ρ')
    (hc : StepCond_4 y y') (φ : S.A.M.Sub Unit → ℝ) :
    BinFm.IntStep ((APF.RMA.box (y) (y'))) (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ (((APF.RMA.box (y) (y'))).step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', InfLeSupIsLat.iocEq_11 h h' hc φ⟩
/-- 沿滤子验证S.ht恒等式。 -/
theorem RepresentsFn.addEq_210 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) : S.ht (fun i => (APF.RMA.box (y i) (y' i))) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine subEqZeroAbsNonposIffGt (((IntLog.tendstoBound_3 h.1).1.add (IntLog.tendstoBound_3 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.addBound_47 S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]
/-- 由线性关系推出所需的w存在。 -/
private theorem RepresentsFn.distBd29 (h : S.RepresentsFn y x.1) (a : ℕ) : ∃ w, S.RepresentsFn w (S.truncate a x).1 ∧
    (∀ i, BinFm.IntStep (w i) (2 * a * S.lam i)) ∧ ∀ i, InfLeSupIsLat.Step5 (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hvAux, le, close, -⟩ := RepresentsFn.truncate h a
  choose w fin hD opTgt int steps using fun i => InfLeSupIsLat.distBd29 S.d (h.1.fin i) (lab i) (a * S.lam i)
  have isIntIff : ∀ i, BinFm.IntStep (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (OfBoundTransIsLittleO.cBound_12 hvAux fin isIntIff ?_ (TransIsLtOne.tendstoGtLam_5 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, isIntIff, steps⟩
  · simpa only [Nat.cast_mul] using (TransIsLtOne.lamEqFilter S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).truncate (a * S.lam i)).negShift, close i, opTgt i]
  · filter_upwards [(IntLog.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TransIsLtOne.lamPos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi
/-- 沿滤子验证Tendsto。 -/
private theorem tendstoGtLam_30 {w : ℕ → S.A.M.F} (h : S.RepresentsFn y x.1) (hw : S.RepresentsFn w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, BinFm.IntStep (y i) (ρ i)) (isIntIff : ∀ i, BinFm.IntStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logBd16 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.indepCond x z)) := by
  have ok : (P₀ R).SrLam R := valRingEqOne.1
  have lim := (S.infAux_3 ok).logBd16 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, isIntIff i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.logPos_7] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm
/-- 借助单调性证明S.indepCond恒等式。 -/
private theorem addEq_452 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.indepCond ((APF.Ultralimits.MetricCone.box (S.truncate a x) (S.truncate a x'))) (S.truncate a z) =
      S.indepCond (S.truncate a x) (S.truncate a z) + S.indepCond (S.truncate a x') (S.truncate a z) := by
  obtain ⟨v, hvAux, int, steps⟩ := h.distBd29 a
  obtain ⟨v', hv', isIntIff, steps'⟩ := h'.distBd29 a
  obtain ⟨w, hw, hDistBound_29, -⟩ := (S.inlCondRep z).distBd29 a
  have mulReal : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have fueterPolyaConjectureStatement := tendstoGtLam_30 (x := (APF.Ultralimits.MetricCone.box (S.truncate a x) (S.truncate a x'))) (hvAux.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (isIntIff i)) hDistBound_29 (fun i => le_of_eq (by ring)) mulReal
  refine tendsto_nhds_unique fueterPolyaConjectureStatement (((tendstoGtLam_30 hvAux hw int hDistBound_29 mulReal mulReal).add
    (tendstoGtLam_30 hv' hw isIntIff hDistBound_29 mulReal mulReal)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [InfLeSupIsLat.logBoundEq_4 S.d (int i) (isIntIff i) ((steps i).stepCond_7 (steps' i) hi), add_div]
/-- 由bGt推出S.indepCond恒等式。 -/
theorem RepresentsFn.addEq_196 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (y i) (y' i)) (z : S.X) : S.indepCond ((APF.Ultralimits.MetricCone.box (x) (x'))) z = S.indepCond x z + S.indepCond x' z := by
  have bGt := S.bGt (valRingEqOne (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.truncate a x) atTop (𝓝 x) := fun x =>
    (S.tendstoGtAtTop_11 x).comp tendsto_natCast_atTop_atTop
  have point := (bGt.continuousAux_27.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => (APF.Ultralimits.MetricCone.box (S.truncate a x) (S.truncate a x'))) atTop (𝓝 ((APF.Ultralimits.MetricCone.box (x) (x')))) :=
    (MetricCone.contGt.tendsto (x, x')).comp (f := fun a : ℕ => (S.truncate a x, S.truncate a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (bGt.tendstoGtLam_9 box point)
    (((bGt.tendstoGtLam_9 (clip x) point).add (bGt.tendstoGtLam_9 (clip x') point)).congr fun a =>
      (addEq_452 h h' hc z a).symm)
/-- 由tsum_nonneg推出对数非负。 -/
private theorem primesNonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 由mono推出乘积至少为一。 -/
private theorem oneLeLam_4 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.lamBound_22.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2
/-- 由线性关系推出Tendsto。 -/
theorem mat24.tendstoGtPrimes (h : S.mat24 T) (h' : S.mat24 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.withZeroMultiplicative T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendstoTendstoGt R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', oneLeLam_4 (S := S)] with i hi hi' one
  have sup := S.d.degBd (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (primesNonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]
/-- 由线性关系推出T'非负。 -/
theorem mat24.valueNonneg_75 (h : S.mat24 T) (h' : S.mat24 T') : 0 ≤ S.withZeroMultiplicative T T' :=
  ge_of_tendsto (h.tendstoGtPrimes h') ((oneLeLam_4 (S := S)).mono fun _ one =>
    div_nonneg (primesNonneg _ _) (by linarith))
/-- 由线性关系推出Tendsto。 -/
private theorem mat24.tendstoGtLam_26 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun i => S.d.primesLog (S.lamAbs T i) (S.lamAbs T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.rHEqSupp (T ⊔ T') + S.rHEqSupp (T ⊓ T') - S.rHEqSupp T - S.rHEqSupp T' - S.withZeroMultiplicative T T')) := by
  refine ((((((h.smEqTop h').tendstoGtDeg.add (h.degLeN h').tendstoGtDeg).sub h.tendstoGtDeg).sub h'.tendstoGtDeg).sub
    (h.tendstoGtPrimes h'))).congr' ?_
  filter_upwards [S.lamBound_3] with i one
  rw [lamAbs, lamAbs, InfLeSupIsLat.primesLogEqDeg S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]
/-- 由stepCond_11推出StepCond_4。 -/
private theorem natAbsAux_12 (le : T' ≤ T) (i : ℕ) : StepCond_4 (S.lamAbs T i) (S.lamAbs T' i) :=
  ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _).stepCond_7 ((InfLeSupIsLat.stepCond_11 _ _).natAbsA _) (InfLeSupIsLat.stepCond_14 (le i))
/-- 由线性关系推出和式的上界。 -/
theorem mat24.addBound_204 (h : S.mat24 T) (h' : S.mat24 T') (z : S.X) :
    S.matrixPowerSeries z T + S.matrixPowerSeries z T' + S.withZeroMultiplicative T T' ≤ S.matrixPowerSeries z (T ⊔ T') + S.matrixPowerSeries z (T ⊓ T') := by
  have col := depthLeE (c := 1) valRingEqOne.1 rfl (S.valLePow3.ν (P₀ R) z) h.inlCond_3 h'.inlCond_3
    (fun i => (one_mul (S.lam i)).symm ▸ supportMonomialLam T i) (fun i => (one_mul (S.lam i)).symm ▸ supportMonomialLam T' i)
    (.of_forall fun _ => le_rfl) (h.tendstoGtLam_26 h')
  rw [valRingEqOne.2, one_mul, h.supEqBoxEq h'] at col
  have chain := (h.smEqTop h').inlCond_3.addEq_196 (h.degLeN h').inlCond_3 (.of_forall (natAbsAux_12 inf_le_sup)) z
  change S.indepCond _ z + S.indepCond _ z - S.indepCond _ z ≤ _ at col
  simp only [matrixPowerSeries]
  linarith
/-- 改写后证明S.valLePow3.UFRep。 -/
theorem evalIff (S : IndepH R) : S.valLePow3.UFRep := by
  intro u u' ξ finIdx x z hu hu' e
  have size : R.logLeRk2 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact valRingEqOne.2
  have mvP4 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (valSr.inf u).SrLam R → (𝔡 : ℝ) = (valSr.inf u).depth R →
      (valSr.inf u).depth R * (S.surjIffVal _).limTop x ((S.surjIffVal (.inf u)).ν (ξ • z)) =
        S.infLog (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu hFractionalIdealDistinct_2 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (hFractionalIdealDistinct_2 ▸ hu.2.2 u rfl)).ne'
    rw [S.valRingEq_3 (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) valRingEqOne.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← hFractionalIdealDistinct_2, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (valSr.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 hFractionalIdealDistinct_2
  lift (valSr.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with liftValRing_2 liftValRing
  rw [hFractionalIdealDistinct_2, liftValRing]
  refine (mvP4 ξ 𝔡 hu hFractionalIdealDistinct_2).trans (Eq.trans ?_ (mvP4 finIdx liftValRing_2 hu' liftValRing).symm)
  rw [show ξ * 𝔡 = finIdx * liftValRing_2 by exact_mod_cast e]
end IndepH
end APF.Ultralimits
end
end

/- P.M10802 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {u : ℕ → ℕ} {g : ℝ}
section Index
variable {m : ℕ} {φ : ℝ} {U U' hGt_10 : S.A.M.Sub Unit}
/-- 整理多项式得对数恒等式。 -/
private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 由sum_le_sum推出属于Real.log。 -/
private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 由mul_nonneg推出乘积非负。 -/
private theorem factorizationNonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 由sum_nonneg推出S.logRel非负。 -/
theorem valueNonneg_193 : 0 ≤ S.logRel m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 改写后证明S.logRel的上界。 -/
theorem logBound_177 (hφ : 0 ≤ φ) : S.logRel m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [logEq_13]
  exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
/-- 化简后证明S.logRel的上界。 -/
theorem addBound_390 (hφ : 0 ≤ φ) : S.logRel m φ U hGt_10 ≤ S.logRel m φ U U' + S.logRel m φ U' hGt_10 := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
/-- 化简后证明并的上界。 -/
theorem logBound_314 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ (U ⊔ U') hGt_10 ≤
    S.logRel m φ U hGt_10 + S.logRel m φ U' hGt_10 + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd76 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
/-- 化简后证明交的上界。 -/
theorem logBound_276 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') : S.logRel m φ hGt_10 (U ⊓ U') ≤
    S.logRel m φ hGt_10 U + S.logRel m φ hGt_10 U' + ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd75 ℓ S.d (factorizationNonneg hφ ℓ) h h' hGt_10
/-- 改写后证明对数的上界。 -/
theorem logBound_330 (hφ : 0 ≤ φ) (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    Real.log m * φ * rel U U' - S.logRel m φ U U' ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', logEq_13]
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.relLeAdd ℓ S.d (factorizationNonneg hφ ℓ) h h'
/-- 由mul_nonneg推出对数非负。 -/
private theorem logNonneg_37 (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 由summGtLog3推出属于Real.log。 -/
theorem logLePrimes_2 (h : S.A.StepGen U) (h' : S.A.StepGen U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.locJoinDefect ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' :=
  (AddNeTopLeAdd.summGtLog3 S.d h h').sum_le_tsum s fun ℓ _ => logNonneg_37 ℓ
/-- 改写后证明对数的上界。 -/
private theorem logLePrimes_4 (h : S.A.StepGen U) (h' : S.A.StepGen U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.logRel (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.locJoinDefect ℓ U U' := by
  classical
  have disjointSpan : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => valEqZero7 (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecEq => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hDecEq)
  refine (Finset.sum_le_sum fun f _ => logBound_330 (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disjointSpan]
  exact logLePrimes_2 h h' _
end Index
/-- 由mono推出乘积为正。 -/
private theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.lamBound_22.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)
/-- 由mul_nonneg推出乘积非负。 -/
private theorem lamNonneg_7 (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)
/-- 沿滤子验证a'的上界。 -/
private theorem aBound_8 {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.lamPos] with i hi pos using div_le_div_of_nonneg_right hi pos.le
/-- 清分母后证明Tendsto。 -/
private theorem tendstoGtLog3 (hu : (valSr.fin u).SrLam R) (g : ℝ) (T T' : S.sa3) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T'))) := by
  refine ((hu.tendstoGtLog.mul_const g).mul (S.hyperfilterNeMul.tendstoGtRel T T')).congr' ?_
  filter_upwards [S.lamBound_22] with i ⟨h₁, h₂⟩
  simp only [valSr.u]
  field_simp
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGtLam_21 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) : Tendsto
    (fun i => S.logRel (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.lengthA u g T T')) := by
  refine tendstoTendstoGt R.U (C := (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') + 1) ?_
  filter_upwards [(tendstoGtLog3 hu g T T').eventually_le_const (lt_add_one _), S.lamPos] with i hi pos
  rw [abs_of_nonneg (div_nonneg valueNonneg_193 pos.le)]
  exact (div_le_div_of_nonneg_right (logBound_177 (lamNonneg_7 hg i)) pos.le).trans hi
/-- 由aBound_8推出S.lengthA的上界。 -/
theorem finBd (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' : S.sa3) :
    S.lengthA u g T T' ≤ (valSr.fin u).depth R * g * rel (S.idlInc T) (S.idlInc T') :=
  aBound_8 (tendstoGtLam_21 hu hg T T') (tendstoGtLog3 hu g T T') (.of_forall fun i => logBound_177 (lamNonneg_7 hg i))
/-- 由aBound_8推出S.lengthA的上界。 -/
theorem tBound_2 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (T T' T'' : S.sa3) :
    S.lengthA u g T T'' ≤ S.lengthA u g T T' + S.lengthA u g T' T'' :=
  aBound_8 (tendstoGtLam_21 hu hg T T'')
    (((tendstoGtLam_21 hu hg T T').add (tendstoGtLam_21 hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => addBound_390 (lamNonneg_7 hg i))
/-- 由线性关系推出S.lengthA恒等式。 -/
theorem keyBdEq (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) {V V' : S.sa3} (e : S.idlInc T = S.idlInc V) (e' : S.idlInc T' = S.idlInc V') :
    S.lengthA u g T T' = S.lengthA u g V V' := by
  have key : ∀ {T T' V V' : S.sa3}, S.idlInc T = S.idlInc V → S.idlInc T' = S.idlInc V' → S.lengthA u g T T' ≤ S.lengthA u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := finBd hu hg T V
      have h₂ := finBd hu hg V' T'
      rw [relEqZero e.le, mul_zero] at h₁
      rw [relEqZero e'.ge, mul_zero] at h₂
      linarith [tBound_2 hu hg T V T', tBound_2 hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)
/-- 改写后证明并的上界。 -/
theorem mat24.addBound_115 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g (T ⊔ T') V ≤ S.lengthA u g T V + S.lengthA u g T' V + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg (T ⊔ T') V)
    ((((tendstoGtLam_21 hu hg T V).add (tendstoGtLam_21 hu hg T' V)).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_314 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
/-- 改写后证明交的上界。 -/
theorem mat24.addBound_124 (h : S.mat24 T) (h' : S.mat24 T') (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V : S.sa3) :
    S.lengthA u g V (T ⊓ T') ≤ S.lengthA u g V T + S.lengthA u g V T' + S.withZeroMultiplicative T T' :=
  aBound_8 (tendstoGtLam_21 hu hg V (T ⊓ T'))
    ((((tendstoGtLam_21 hu hg V T).add (tendstoGtLam_21 hu hg V T')).add (h.tendstoGtPrimes h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (logBound_276 (lamNonneg_7 hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (logLePrimes_2 (h.word i) (h'.word i) _)))
/-- 化简后证明和式的上界。 -/
theorem mat24.finBound_3 (h : S.mat24 T) (h' : S.mat24 T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    ∑ f, ((valSr.fin (u f)).depth R * g f * rel (S.idlInc T) (S.idlInc T') - S.lengthA (u f) (g f) T T') ≤ S.withZeroMultiplicative T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendstoGtLog3 (hu f).1 (g f) T T').sub (tendstoGtLam_21 (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact aBound_8 lim (h.tendstoGtPrimes h') (coprime.mono fun i hi =>
    logLePrimes_4 (h.word i) (h'.word i) (fun f => lamNonneg_7 (hu f).2 i) hi)
end IndepH
end APF.Ultralimits
end
end

/- P.M44660 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {V V' : S.arithActionSubring} {w : S.TorH}
/-- 由S.A.rank_red推出val恒等式。 -/
private theorem red9 (P : Nat.Primes) (U : S.A.M.Sub Unit) : val (S.A.red P U) = val U := S.A.rank_red P U
/-- 用外延性验证并的上界。 -/
private theorem redBound_4 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    val (S.A.red P (U ⊔ U')) - val (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have fin := AGG.matNe P
    (S.d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (AGG.smsSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := S.A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (AGG.dirSp U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FMS.relEqSub le, ← AGG.toRealE, ← AGG.mat86] at bound
  simpa only [AGG.dirSp, cast, S.A.red_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, FMS.subCardEq] using bound
/-- 由线性关系推出并的上界。 -/
theorem redBound_8 (P : Nat.Primes) {U U' : S.A.M.Sub Unit} (h : S.A.StepGen U) (h' : S.A.StepGen U') :
    rkDist (S.A.red P (U ⊔ U')) (S.A.red P U ⊔ S.A.red P U') ≤ S.A.locJoinDefect P U U' ∧
    rkDist (S.A.red P (U ⊓ U')) (S.A.red P U ⊓ S.A.red P U') ≤ S.A.locJoinDefect P U U' := by
  have bound := redBound_4 P h h'
  rw [supInfCommEq, subE3 ((S.A.red P).mono.le_map_sup U U'), subE3 ((S.A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (S.A.red P U) (S.A.red P U')
  simp only [red9] at bound below ⊢
  linarith
/-- 借助单调性证明属于S.A.locJoinDefect。 -/
private theorem mat24.primesLePow (h : S.mat24 T) (h' : S.mat24 T') : ∀ᶠ i in (R.U : Filter ℕ),
    ∀ s : Finset Nat.Primes, ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P ≤ R.J i ^ 4 := by
  filter_upwards [(h.tendstoGtPrimes h').eventually_le_const (lt_add_one _), TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R,
    R.hU S.lamLeExp, (R.hJA.mono_left R.hU).eventually_ge_atTop (S.withZeroMultiplicative T T' + 1)] with i hi one hJA range exists_ne_zero_ne_one s
  have lam : (S.lam i : ℝ) ≤ R.J i :=
    le_trans range ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans_eq (Real.rpow_one _))
  rw [div_le_iff₀ (by positivity)] at hi
  calc ∑ P ∈ s, S.A.locJoinDefect P (T i) (T' i) * Real.log P
      = ∑ P ∈ s, Real.log P * S.A.locJoinDefect P (T i) (T' i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ (S.withZeroMultiplicative T T' + 1) * (S.lam i * R.J i) := (logLePrimes_2 (h.word i) (h'.word i) s).trans hi
    _ ≤ R.J i * (R.J i * R.J i) := by gcongr
    _ = R.J i ^ 3 := by ring
    _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJA (by norm_num)
/-- 由nonneg推出Tendsto。 -/
private theorem mat24.tendstoGtFilterPrimes_2 (h : S.mat24 T) (h' : S.mat24 T') :
    Tendsto (fun p : ℕ × Nat.Primes => S.A.locJoinDefect p.2 (T p.1) (T' p.1)) R.filterPrimes (𝓝 0) := by
  have nonneg : ∀ i P, 0 ≤ S.A.locJoinDefect P (T i) (T' i) := fun _ _ => ENNReal.toReal_nonneg
  have top := (tendsto_pow_atTop two_ne_zero).comp ((R.hJA.mono_left R.hU).comp R.tendstoFilterPrimes)
  exact squeeze_zero' (.of_forall fun _ => nonneg _ _)
    (R.powBoundAux_58 _ (.of_forall nonneg) (h.primesLePow h')) (tendsto_const_nhds.div_atTop top)
/-- 由线性关系推出并的上界。 -/
private theorem addBd39 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊔ a') (b ⊔ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBd4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relLeAddLe2 a b a']
/-- 由线性关系推出交的上界。 -/
private theorem addBd31 {L : Type*} [Lattice L] [RLat L] (a a' b b' : L) :
    rkDist (a ⊓ a') (b ⊓ b') ≤ rkDist a b + rkDist a' b' := by
  have right := relLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBd4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relLeAddLe a b a']
/-- 化简后证明T'。 -/
theorem SubalgebraMatrixTendstoLamData.smEqTop (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊔ T') (V ⊔ V') := by
  refine ⟨h.tm.smEqTop h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).1 (addBd39 _ _ _ _))
/-- 化简后证明T'。 -/
theorem SubalgebraMatrixTendstoLamData.degLeN (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') : S.SubalgebraMatrixTendstoLamData (T ⊓ T') (V ⊓ V') := by
  refine ⟨h.tm.degLeN h'.tm, squeeze_zero (fun _ => valNonneg8 _ _) (fun p => ?_)
    (by simpa using (h.tm.tendstoGtFilterPrimes_2 h'.tm).add (h.opTgt.add h'.opTgt))⟩
  exact (relBd4 _ _ _).trans
    (add_le_add (redBound_8 p.2 (h.tm.word p.1) (h'.tm.word p.1)).2 (addBd31 _ _ _ _))
/-- 由tendstoGtTop8推出Tendsto。 -/
private theorem tendstoGtRed (T : S.sa3) :
    Tendsto (fun p : ℕ × Nat.Primes => val (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  ((S.hyperfilterNeMul.tendstoGtTop8 T).comp R.tendstoFilterPrimes).congr fun p => (red9 p.2 _).symm
/-- 由tendstoGtRed推出Tendsto。 -/
private theorem SubalgebraMatrixTendstoLamData.tendstoGtTop8 (h : S.SubalgebraMatrixTendstoLamData T V) : Tendsto (fun p => val (V p)) R.filterPrimes (𝓝 (val (S.idlInc T))) :=
  (tendstoGtRed T).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => subBd _ _) h.opTgt)
/-- 化简后证明Tendsto。 -/
theorem SubalgebraMatrixTendstoLamData.tendstoGtRel (h : S.SubalgebraMatrixTendstoLamData T V) (h' : S.SubalgebraMatrixTendstoLamData T' V') :
    Tendsto (fun p => rel (V p) (V' p)) R.filterPrimes (𝓝 (rel (S.idlInc T) (S.idlInc T'))) := by
  simp only [relEqSub2, ← idealInc]
  exact (h.smEqTop h').tendstoGtTop8.sub h'.tendstoGtTop8
/-- 由eventually推出S.lam的上界。 -/
private theorem lamStrictBd : ∀ᶠ p in R.filterPrimes, (0 : ℝ) < S.lam p.1 :=
  R.tendstoFilterPrimes.eventually ((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0)
/-- 由congr'推出Tendsto。 -/
private theorem tendstoGtLam6 (c : ℝ) : Tendsto (fun i => c * S.lam i / S.lam i) (R.U : Filter ℕ) (𝓝 c) :=
  tendsto_const_nhds.congr' (((TransIsLtOne.tendstoGtLam_2 S).eventually_gt_atTop 0).mono fun _ pos =>
    (mul_div_cancel_right₀ c pos.ne').symm)
/-- 沿滤子验证Tendsto。 -/
private theorem SuccH.tendstoGtRel4 {w' : S.TorH} (e : S.SuccH w w') {a b : ℕ × Nat.Primes → ℝ} {α β : ℝ}
    (ha : Tendsto (fun p : ℕ × Nat.Primes => a p / S.lam p.1) R.filterPrimes (𝓝 α))
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) (lt : β < α) :
    Tendsto (fun p => rel ((w p).step (a p)) ((w' p).step (b p))) R.filterPrimes (𝓝 0) := by
  have completionE := ha.sub hb
  have lim := (e.tendsto_div_nhds_zero.div completionE (sub_pos.2 lt).ne').pow 2
  rw [zero_div, zero_pow two_ne_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => relNonneg _ _) ?_ lim
  filter_upwards [completionE.eventually_const_lt (sub_pos.2 lt), lamStrictBd (S := S)] with p hp pos
  rw [← sub_div, div_pos_iff_of_pos_right pos] at hp
  have traceBound_2 := L2F.relLeDist (w p) (w' p) (a p) hp
  rw [sub_sub_cancel, ← le_div_iff₀' (by positivity), ← div_pow] at traceBound_2
  rwa [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ pos.ne']
section PerfectOnePt
variable (h : S.KillingSm x w) {β γ : ℝ} {b : ℕ × Nat.Primes → ℝ}
  (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β))
include h hb
/-- 化简后证明Tendsto。 -/
private theorem KillingSm.tendstoGtRel_13 (lt : β < γ) (hT : S.idlInc T ≤ (S.supId x).step γ) :
    Tendsto (fun p => rel (S.A.red p.2 (T p.1)) ((w p).step (b p))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨c, low, high⟩ := exists_between lt
  have first := (S.hyperfilterNeMul.clsIffTendsto.1 (hT.trans (RepresentsFn.supEqLeIdealInclusion hy (tendstoGtLam6 c) high))).comp R.tendstoFilterPrimes
  have second := SuccH.tendstoGtRel4 e ((tendstoGtLam6 c).comp R.tendstoFilterPrimes) hb low
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl)
/-- 化简后证明Tendsto。 -/
private theorem KillingSm.tendstoGtRel_16 (lt : γ < β) (hT : (S.supId x).step γ ≤ S.idlInc T) :
    Tendsto (fun p => rel ((w p).step (b p)) (S.A.red p.2 (T p.1))) R.filterPrimes (𝓝 0) := by
  obtain ⟨y, hy, e⟩ := h
  have first := SuccH.tendstoGtRel4 (SuccH.symm e) hb ((tendstoGtLam6 γ).comp R.tendstoFilterPrimes) lt
  have second := (S.hyperfilterNeMul.clsIffTendsto.1 ((RepresentsFn.idealInclusionLeCls hy (tendstoGtLam6 γ) le_rfl).trans hT)).comp R.tendstoFilterPrimes
  refine squeeze_zero (fun _ => relNonneg _ _) (fun p => ?_) (by simpa using first.add second)
  exact (relBd2 _ _ _).trans (add_le_add le_rfl (relBd5 (S.A.red p.2).mono (red9 p.2) _ _))
/-- 改写后证明val的上界。 -/
private theorem KillingSm.supEqLeG (lt : β < γ) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : val ((S.supId x).step γ) ≤ G := by
  have lim := hG.add (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)
  rw [add_zero] at lim
  rw [← S.idealInclusionEqT ((S.supId x).step γ)]
  refine le_of_tendsto_of_tendsto' (tendstoGtRed _) lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
/-- 改写后证明val的上界。 -/
private theorem KillingSm.gLeSupEq (lt : γ < β) {G : ℝ}
    (hG : Tendsto (fun p => val ((w p).step (b p))) R.filterPrimes (𝓝 G)) : G ≤ val ((S.supId x).step γ) := by
  have lim := (tendstoGtRed (S.matAckMem ((S.supId x).step γ))).add (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)
  rw [add_zero, S.idealInclusionEqT] at lim
  refine le_of_tendsto_of_tendsto' hG lim fun p => ?_
  exact sub_le_iff_le_add'.1 ((subEqRel _ _).trans_le (sub_le_self _ (relNonneg _ _)))
end PerfectOnePt
/-- 改写后证明和式的上界。 -/
private theorem relStrictBound {ε : ℝ} (h : rel (S.idlInc T) (S.idlInc T') < ε) {e : ℕ × Nat.Primes → ℝ}
    (he : Tendsto e R.filterPrimes (𝓝 0)) :
    ∀ᶠ p in R.filterPrimes, rel (S.A.red p.2 (T p.1)) (S.A.red p.2 (T' p.1)) + e p < ε := by
  have lim := ((S.hyperfilterNeMul.tendstoGtRel T T').comp R.tendstoFilterPrimes).add he
  rw [add_zero] at lim
  exact (lim.eventually_lt_const h).mono fun p hp =>
    (add_le_add (relBd5 (S.A.red p.2).mono (red9 p.2) _ _) le_rfl).trans_lt hp
/-- 由线性关系推出step。 -/
theorem KillingSm.stepGt_5 (h : S.KillingSm x w) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) (hT : S.mat24 T)
    (e : S.idlInc T = (S.supId x).step β) {b : ℕ × Nat.Primes → ℝ}
    (hb : Tendsto (fun p : ℕ × Nat.Primes => b p / S.lam p.1) R.filterPrimes (𝓝 β)) :
    S.SubalgebraMatrixTendstoLamData T fun p => (w p).step (b p) := by
  have drop : ∀ {a c : ℝ}, c ≤ a → rel ((S.supId x).step c) ((S.supId x).step a) =
      val ((S.supId x).step c) - val ((S.supId x).step a) := fun le => by
    rw [rel, inf_eq_right.2 ((S.supId x).anti le)]
  refine ⟨hT, ?_⟩
  simp only [rel2]
  rw [← add_zero 0]
  refine Tendsto.add (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
    (tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (relNonneg _ _), fun ε hε => ?_⟩)
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (lt_mem_nhds (sub_lt_self _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi β))).exists
    have small : rel (S.idlInc T) (S.idlInc (S.matAckMem ((S.supId x).step γ))) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_13 hb lt (S.idealInclusionEqT _).le)] with p hp
    exact (relBd2 _ _ _).trans_lt hp
  ·
    obtain ⟨γ, opTgt, lt⟩ := (((hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio β))).exists
    have small : rel (S.idlInc (S.matAckMem ((S.supId x).step γ))) (S.idlInc T) < ε := by
      rw [e, S.idealInclusionEqT, drop (le_of_lt lt)]
      linarith
    filter_upwards [relStrictBound small (h.tendstoGtRel_16 hb lt (S.idealInclusionEqT _).ge)] with p hp
    exact (relBd2 _ _ _).trans_lt ((add_comm _ _).trans_lt hp)
/-- 用外延性验证乘积恒等式。 -/
private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
/-- 沿滤子验证Continuous。 -/
theorem KillingSm.continuousGtSupEq (h : S.KillingSm x w) (hx : x ≠ 0)
    (hw : ∀ᶠ p in R.filterPrimes, (w p).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (w p) ^ 2).toNNReal) :
    Continuous fun c => val ((S.supId x).step c) := by
  have ne : radius x ≠ 0 := fun e => hx (dist_eq_zero.1 e)
  have cont : Continuous (gsReal (radius x)) := continuous_iff_continuousAt.2 fun c =>
    (CongrUnder.contAtGt2 ne c).comp (f := fun c => (radius x, c)) (by fun_prop)
  have level : ∀ c : ℝ, Tendsto (fun p : ℕ × Nat.Primes => c * S.lam p.1 / S.lam p.1) R.filterPrimes (𝓝 c) :=
    fun c => (tendstoGtLam6 c).comp R.tendstoFilterPrimes
  have lim : ∀ c, Tendsto (fun p => val ((w p).step (c * S.lam p.1))) R.filterPrimes (𝓝 (gsReal (radius x) c)) := fun c => by
    refine ((CongrUnder.contAtGt2 ne c).tendsto.comp (h.tendstoGtLam.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [hw, lamStrictBd (S := S)] with p law pos
    exact (stepEq_35 pos law c).symm
  refine cont.congr fun γ => le_antisymm
    (le_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi γ))) ?_)
    (ge_of_tendsto ((cont.tendsto γ).mono_left (nhdsWithin_le_nhds (s := Set.Iio γ))) ?_)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.gLeSupEq (level c) hc (lim c)
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact h.supEqLeG (level c) hc (lim c)
end IndepH
end APF.Ultralimits
end
end

/- P.M46456 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 汇集exact、normal等数据。 -/
structure FSF (X : mat7) (R : UFTopUnif) extends IndepH R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) a,
    LocU (fun ω α => E α ω) →
      (ζ p E a).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (ζ p E a) ^ 2).toNNReal
end APF.PPM
end
end

/- P.M80970 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
/-- 用幂运算定义mvPolyAux_269。 -/
def mvPolyAux_269 (r : ℕ) : MvPolynomial (LtA r) ℤ :=
  rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2))
/-- 用幂运算定义mvPolyAux_246。 -/
def mvPolyAux_246 (r : ℕ) : MvPolynomial (LtA r) ℤ :=
  rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2))
end Arithmetic.A
end
end
