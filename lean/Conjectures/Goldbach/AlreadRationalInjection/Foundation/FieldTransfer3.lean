import Conjectures.Goldbach.AlreadRationalInjection.Foundation.GeneralPosition

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：复用有理数根基界及数域判别式估计的移植成果，重排依赖，适配 4.36.0，补充中文说明。
每节编号对应 Arithmetic/project-13/src 中同名原文件，供第三项目的有理数单射证明使用。
-/

/-! 把格、消失阶与显式常数估计转到数域。 -/

/- P.M29992 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 构造满足乘方条件的 s₀。 -/
theorem hNeIsHomog : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ sm123 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := existsPrimeCharP
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := submodDistinct hP hP0
  have hExpLeN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := depIffSupp.1 (submodLeAdd h1) a ha
    rw [depIffSupp2.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (depA 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hExpLeN
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (rMemSm hγ (grpDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := submodMembership_23 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this
end APF.PPM.WCP
end
end

/- P.M62012 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.PPM APF.PPM.WittGeo
open FMS SMS
/-- 以 Fintype.card (WCP.inrE dep) 定义此量。 -/
abbrev sgEval {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WCP.inrE dep)
/-- 要求满足 Q S C。 -/
def DepCond_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : SrCan dep → ℝ → Prop) : Prop :=
  ∀ S : SrCan dep, S.P.ε ≤ ε₀ → Q S C
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/
def VolumeRealCond : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCond B (N + s)) ≤ (1 + cVImpl (Fintype.card B) * (s / N)) * volume.real (coeffCond B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalH τ (c + s) (N + s)) ≤ volume.real (CoeffEvalH τ c N) + cVImpl (Fintype.card B) * (s / N) * volume.real (coeffCond B N)
/-- 用存在条件刻画与ℕ有关的性质。 -/
def DepDepCondCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (coeffEqF (sgEval dep)) 1 fun S C => ∃ t, S.GeneralPositionA t C
/-- 规定乘方所需满足的全称条件。 -/
def DepVolumeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep),
  S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicIdeal2 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N))
/-- 要求存在满足有限类型的基数条件的 V'。 -/
def DepPtsCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧
  (1 - maxAux_40 (sgEval dep) * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V'
/-- 规定有限类型的基数所需满足的全称条件。 -/
def DepElimInrCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SrCan dep)
  (τ : WCP.inrE dep → ℝ) (c : ℝ), ProbabilityMono.sm3 τ →
  ProbabilityMono.zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
    ProbabilityMono.zMod7 S τ c S.P.N + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P
/-- 规定秩所需满足的全称条件。 -/
def DepGeneralPositionCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : SrCan dep) t,
  S.GeneralPositionA t C₀ → ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), ProbabilityMono.sm3 τ →
  c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
  ProbabilityMono.logLeRk S τ c * rank (S.oneLeVal t) ≤ ProbabilityMono.zMod7 S τ c' S.P.N + maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
def DepDepCondCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_30 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
def DepDepCondCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_45 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
def DepCondDepCond_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 规定ℕ所需满足的全称条件。 -/
def DepMaxCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondDepCond_2 dep C₀ (maxAux_28 (sgEval dep) C₀) 1
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
def DepDepCondCond_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 要求以 C * S.P.ε * S.X.analyticAtA S.P 为上界。 -/
def DepDepCondCond_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_37 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submodDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P
/-- 规定维数所需满足的全称条件。 -/
def DepCondDepCond {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCond_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
/-- 规定ℕ所需满足的全称条件。 -/
def DepMaxCond : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepCondDepCond dep (maxAux_15 (sgEval dep)) 1
/-- 要求 0 < maxSqrt (Fintype.card B) n ε 等条件。 -/
def CardMaxSqrtCond : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : BindD, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SrLam j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCond B P.N)
/-- 引入条件 VolumeRealCond。 -/
def ArithConstantFamilyCond_5 : Prop := VolumeRealCond
/-- 引入条件 DepDepCondCond_6。 -/
def ArithConstantFamilyCond_11 : Prop := DepDepCondCond_6
/-- 要求满足 DepVolumeCond。 -/
def ArithConstantFamilyCond_4 : Prop := VolumeRealCond → DepVolumeCond
/-- 要求满足 DepPtsCond。 -/
def ArithConstantFamilyCond_9 : Prop := VolumeRealCond → DepPtsCond
/-- 要求满足 DepElimInrCond。 -/
def ArithConstantFamilyCond_10 : Prop := VolumeRealCond → DepElimInrCond
/-- 要求满足 DepGeneralPositionCond。 -/
def ArithConstantFamilyCond_6 : Prop := DepElimInrCond → DepGeneralPositionCond
/-- 要求满足 DepDepCondCond_4。 -/
def ArithConstantFamilyCond_13 : Prop := DepVolumeCond → DepDepCondCond_4
/-- 要求满足 DepDepCondCond_7。 -/
def ArithConstantFamilyCond_8 : Prop := DepPtsCond → DepDepCondCond_7
/-- 要求满足 DepMaxCond_2。 -/
def ArithConstantFamilyCond : Prop := DepDepCondCond_4 → DepDepCondCond_7 → DepMaxCond_2
/-- 要求满足 DepDepCondCond_2。 -/
def ArithConstantFamilyCond_2 : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_2
/-- 要求满足 DepDepCondCond_3。 -/
def ArithConstantFamilyCond_3 : Prop := DepMaxCond_2 → DepDepCondCond_4 → DepGeneralPositionCond → DepDepCondCond_3
/-- 要求满足 DepMaxCond。 -/
def ArithConstantFamilyCond_7 : Prop := DepDepCondCond_6 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepMaxCond
end Arithmetic.E.ConstantFamily
end
end

/- P.M46456 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
/-- 将 exact、normal组织成一组数据。 -/
structure FSF (X : mat7) (R : UFTopUnif) extends IndepH R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) a,
    LocU (fun ω α => E α ω) →
      (ζ p E a).rankMes = ProbabilityTheory.gaussianReal 0 (RMA.radius (ζ p E a) ^ 2).toNNReal
end APF.PPM
end
end

/- P.M60705 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
open APF.PPM.WittGeo (CardSubMemH SrCan BindD distLeAdd WittDualLift fIff evalEqZero3 eval3 forAllDataGtPair volumeEq atTopAux_4 depSurj saMvP2 atomSupEq
  oneBd17)
section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff dep) E) {P : BindD}
variable (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := dep) m.a.T D P.N)
/-- 用p定义 depAux_50。 -/
abbrev depAux_50 : SrCan dep := ⟨p, W.M, κ, d.midMem, P, ok, D, m, hCutEqMin, h⟩
end Prime
end Arithmetic.G
end
end

/- P.M95527 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 用乘方定义 LtA。 -/
abbrev LtA (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace LtA
variable {r : ℕ}
/-- 以 .inl 0 定义此量。 -/
abbrev coeffGt : LtA r := .inl 0
/-- 以 .inl 1 定义此量。 -/
abbrev equivPerm_2 : LtA r := .inl 1
/-- 以 .inl 2 定义此量。 -/
abbrev aevalEqCoeff : LtA r := .inl 2
/-- 以 .inl 3 定义此量。 -/
abbrev b0A : LtA r := .inl 3
/-- 以 .inl 4 定义此量。 -/
abbrev a : LtA r := .inl 4
/-- 以 .inl 5 定义此量。 -/
abbrev b : LtA r := .inl 5
/-- 以 .inl 6 定义此量。 -/
abbrev c : LtA r := .inl 6
/-- 以 .inl 7 定义此量。 -/
abbrev m : LtA r := .inl 7
/-- 以 .inl 8 定义此量。 -/
abbrev s : LtA r := .inl 8
/-- 以 .inl 9 定义此量。 -/
abbrev t : LtA r := .inl 9
/-- 以 .inl 10 定义此量。 -/
abbrev maxLeRange : LtA r := .inl 10
/-- 以 .inr (.inl i) 定义此量。 -/
abbrev q (i : Fin 3) : LtA r := .inr (.inl i)
/-- 以 .inr (.inr (v, j)) 定义此量。 -/
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : LtA r := .inr (.inr (v, j))
end LtA
/-- 以 ∏ j, X (LtA.u v j) ^ ex r j 定义此量。 -/
def rkEqSm (r : ℕ) (v : Fin 3) : MvPolynomial (LtA r) ℤ := ∏ j, X (LtA.u v j) ^ ex r j
/-- 用连乘积定义 mvP4。 -/
def mvP4 (r : ℕ) : MvPolynomial (LtA r) ℤ := ∏ v, ∏ j, X (LtA.u v j) ^ (ex r j - 1)
/-- 用乘方定义 rel。 -/
def rel (r : ℕ) : Fin 7 → MvPolynomial (LtA r) ℤ :=
  ![X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)),
    X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)),
    X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff,
    X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A,
    X LtA.c - (X LtA.a + X LtA.b),
    X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a),
    X LtA.maxLeRange - mvP4 r]
/-- 用ℕ定义 mvPIffVal。 -/
def mvPIffVal (r : ℕ) : ℕ → LtA r
  | 0 => LtA.maxLeRange
  | _ + 1 => LtA.c
/-- 以 8 * (m + 1) ^ 2 定义此量。 -/
def sm26 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
/-- 以 (8 * d) ^ j * (κ + 1) 定义此量。 -/
def sgEquiv (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
/-- 用ℕ定义 germFilter。 -/
def germFilter (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => sm26 m * (l - (2 * s + 1))
  | j + 1 => sgEquiv d κ (j + 1)
/-- 用ℕ定义 gam。 -/
def gam (d r s l m κ : ℕ) (τ : LtA r → ℝ) : ℕ → ℝ
  | 0 => d * sm26 m * ((τ LtA.aevalEqCoeff + τ LtA.b0A) * (l + s) + (τ LtA.coeffGt + τ LtA.equivPerm_2) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) +
      ((d - 1) * τ LtA.c + τ LtA.m) * ∑ i ∈ Finset.range (j + 1), (sgEquiv d κ (i + 1) : ℝ)
/-- 用乘方定义 powEqMul。 -/
def powEqMul (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1))
/-- 给出 submodAux_180 的逐点定义。 -/
def submodAux_180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ)
    (g : ℕ → ℕ) :
    ℕ → Submodule K (psIdl K fun _ : LtA r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aevalId p (fun _ : LtA r × Fin d => m + 1) K (y, x.2)) (rel r x.1))
        (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p _ K (X (mvPIffVal r j, i))) ^ g j
/-- 用存在条件刻画与连乘积有关的性质。 -/
def CardPrimeCond : Prop :=
  ∀ s l m κ d r k : ℕ, IsDomIsUnit s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      grpOver p _ (ResGeo.PFC p) (∏ i, X (LtA.c, i) ^ e i * X (LtA.m, i) ^ e' i) ∈
        submodAux_180 p (ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) (d + 1)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 以 Real.log (max 1 (house (x : F))) 定义此量。 -/
def varLocalHeight (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
/-- 以 1 + Real.log |(discr F : ℝ)| 定义此量。 -/
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
/-- 将 rel、ne 等组织成一组数据。 -/
structure RelAevalAllRelData (d r : ℕ) (δ h o : ℝ) (z : LtA r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z LtA.c ≠ 0 ∧ z LtA.m ≠ 0
  all : ∀ x, varLocalHeight (z x) ≤ 10 * d * h
  facBd : ∀ x ∈ ({LtA.aevalEqCoeff, LtA.b0A, LtA.a, LtA.b, LtA.c} : Set (LtA r)), varLocalHeight (z x) ≤ h + o
  unit : varLocalHeight (z LtA.coeffGt) ≤ h / r + o ∧ varLocalHeight (z LtA.equivPerm_2) ≤ h / r + o
  small : varLocalHeight (z LtA.m) ≤ o
  notBallCountable : d * (h - o) ≤ intHt (Algebra.norm ℤ (z LtA.c))
  lo : d * (varLocalHeight (z LtA.aevalEqCoeff) + varLocalHeight (z LtA.b0A) + h * (δ - 6 / r) - o) ≤ intHt (Algebra.norm ℤ (z LtA.maxLeRange))
  hi : intHt (Algebra.norm ℤ (z LtA.maxLeRange)) ≤ 10 * d * h
end Field
/-- 要求存在 h 使 AbcStatement.ht x ≤ h。 -/
def NumFieldLmulCharpolyCond (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x →
      cF d r * logDiscr F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : LtA r → 𝓞 F), AbcStatement.ht x ≤ h ∧ RelAevalAllRelData d r (δ / 2 ^ (d + 2)) h (cF d r * logDiscr F) z
/-- 以 22 * (t + 2) * 2 ^ (d + 2) 定义此量。 -/
def lamEqMatrix (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
/-- 以 40 * (s + 1) * (t + 2) * 2 ^ (d + 2) 定义此量。 -/
def lamE (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
/-- 用矩阵定义 matrixAux_63。 -/
def matrixAux_63 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := lamEqMatrix d t * cF d (lamEqMatrix d t) + J₀ + Q + 1
/-- 规定矩阵所需满足的全称条件。 -/
def MaxCandidateOrderCond : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), NumFieldLmulCharpolyCond cF → CardPrimeCond → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d →
      IsDomIsUnit s (lamE s d t) m κ →
    NumFieldFinrankCond_11 d (LtA (lamEqMatrix d t)) (Fin 7) (m + 1) (d + 1) (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ) J₀ Q →
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t J₀ Q)
end Arithmetic.modularCard
end
end
end

/- P.M23309 -/
section
section
noncomputable section
namespace Arithmetic
open modularCard
/-- 要求 (∀ k, k ^ 2 ≤ blockSize k) 等条件。 -/
def BlockSizeCardCond (blockSize : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    NumFieldFinrankCond_11 d ι κ n s k J₀ ((Q + 1) * blockSize k)
/-- 用多项式估计证明有限类型的基数的比较关系。 -/
theorem cardLeAdd_4 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (LtA r) ≤ powEqMul d r s l m κ ∧ 7 ≤ powEqMul d r s l m κ ∧ d + 1 ≤ powEqMul d r s l m κ ∧ m + 1 ≤
        powEqMul d r s l m κ := by
  have h1 : m + 1 ≤ sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := by
    have : m + 1 ≤ sm26 m := by unfold sm26; nlinarith
    nlinarith [Nat.zero_le (sgEquiv d κ (d + 1)), Nat.zero_le (sm26 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (LtA r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = sm26 m * (l + s + 1) + sgEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [powEqMul, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6Aux : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8Aux : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9Aux : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
/-- 用多项式估计证明 2 ≤ lamEqMatrix d t。 -/
theorem unfoldLe (d t : ℕ) : 2 ≤ lamEqMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamEqMatrix
  nlinarith
/-- 证明 AbcStatement.logarithmicRadical x 非负。 -/
theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
/-- 证明 AbcStatement.RelativeAt 0 ε A。 -/
theorem mvPEqZero2 (ε A : ℝ) : AbcStatement.RelativeAt 0 ε A := fun _F _ _ h => absurd h Module.finrank_pos.ne'
end Arithmetic
end
end
end

/- P.M11848 -/
section
section
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
/-- 要求 (∃ s, f = monomial s 1) 等条件。 -/
def MonomTotalDegreeCond (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
/-- 要求 f.totalDegree ≤ n 等条件。 -/
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c
/-- 化简后得到关于多元多项式的断言。 -/
theorem mvPolyAux_621 : MonomTotalDegreeCond (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
/-- 逐步推得 MonomTotalDegreeCond f n'。 -/
theorem MonomTotalDegreeCond.mono (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : MonomTotalDegreeCond f n' := ⟨hf.1, hf.2.trans h⟩
/-- 逐步推得 MonomTotalDegreeCond (f * g) (n + n')。 -/
theorem MonomTotalDegreeCond.mul (hf : MonomTotalDegreeCond f n) (hg : MonomTotalDegreeCond g n') : MonomTotalDegreeCond (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
/-- 用归纳法证明 MonomTotalDegreeCond (f ^ e) (e * n)。 -/
theorem MonomTotalDegreeCond.pow (hf : MonomTotalDegreeCond f n) (e : ℕ) : MonomTotalDegreeCond (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolyAux_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
/-- 分情况证明 Bd f n' 1。 -/
theorem MonomTotalDegreeCond.valLePow (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
/-- 逐步推得 Bd (f - g) n (c + c')。 -/
theorem Bd.midFldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
/-- 逐步推得 Bd f n c'。 -/
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 证明 varLocalHeight x 非负。 -/
theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)
/-- 给出 |((Algebra.norm ℤ x : ℤ) : ℝ)| 的上界。 -/
theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤
    house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
/-- 给出 intHt (Algebra.norm ℤ x) 的上界。 -/
theorem normLeFinrank (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * varLocalHeight x := by
  unfold intHt varLocalHeight
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity)
      (max_le (one_le_pow₀ (le_max_left _ _)) ((normLeHouse_2 x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
end Field
end Arithmetic.modularCard
end
end
end

/- P.M85888 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 用对数定义 logNorm。 -/
def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|
/-- 用绝对范数定义 uniqueFactorMonoidAux。 -/
def uniqueFactorMonoidAux {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)
/-- 规定维数所需满足的全称条件。 -/
def MaxDerivationCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x) ∧
      (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|
/-- 规定绝对范数所需满足的全称条件。 -/
def NumFieldFinrankCond_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))
/-- 要求 Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I 等条件。 -/
def PrimePowerGroupingBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorMonoidAux I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)
/-- 规定对数所需满足的全称条件。 -/
def NumMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y
end Arithmetic.F
end
end

/- P.M44652 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 给出 evalNe2 的逐点定义。 -/
def evalNe2 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))
end Arithmetic
end
end
end

/- P.M44363 -/
section
namespace Arithmetic.E
open modularCard
/-- 以 P (2 * k * D (20 * k ^ 4)) 定义此量。 -/
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
/-- 用乘方定义 constantH。 -/
def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.E
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
/-- 要求存在 s 使 s.A ≤ F k。 -/
def DepCardCond_2 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : UFRep, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
        |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ
/-- 要求 ℕ, Computable F 等条件。 -/
def ComputableMonotoneCond_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DepCardCond_2 F
/-- 规定和所需满足的全称条件。 -/
def RulesSumCond (T : FinRules) (len : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e
end Arithmetic.E
end
end

/- P.M09089 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open APF APF.Ultralimits
open APF.PPM (sm6 UFRep)
/-- 要求 v₀ ≤ G.relDep s ζ E σ 等条件。 -/
def PrimeNeZeroCond_87 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
    (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relDep s ζ E σ ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
      PPM.WittGeo.saMvP2 x + PPM.WittGeo.saMvP2 x' ≤ k →
      |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
        1 / k * G.relDep s ζ E σ
/-- 用存在条件刻画与乘方有关的性质。 -/
def DepCond_14 : Prop := G.DepNeZeroDep → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → DepCondDepCond dep C 1 → ε ≤ 1 → 100 * ((sgEval dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : PPM.WittGeo.BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.SrLam (PPM.WittGeo.fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (PPM.WittGeo.coeffCond (PPM.WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_87 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))
/-- 规定乘方所需满足的全称条件。 -/
def MaxMinMaxCond : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ maxAux_15 b ∧ maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧
    maxAux_15 b * k * minMax_2 b k ≤ 1 / k
/-- 要求 1 ≤ maxSqrt b n (minMax_2 b k) 等条件。 -/
def ComparisonConstantMaxCond : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ maxSqrt b n (minMax_2 b k) ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (minMax_2 b k / maxSqrt b n (minMax_2 b k)) ∧
  maxSqrt b n (minMax_2 b k) ≤ comparisonConstant b n k ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (maxMaxSqrt b n (minMax_2 b k) / 2) ∧
  max (maxMaxSqrt_2 b n (minMax_2 b k)) (maxMaxSqrt_3 b n (minMax_2 b k)) ≤ comparisonConstant b n k
/-- 要求满足 ComparisonConstantMaxCond。 -/
def ArithConstantFamilyCond_12 : Prop := MaxMinMaxCond → ComparisonConstantMaxCond
/-- 限制 comparisonConstant b n k 的上界。 -/
def ComparisonConstantComputable : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant b n k ≤ comparisonConstant b' n' k'
/-- 引入条件 Computable comparisonConstantDiagonal。 -/
def ComputableComparisonConstant : Prop := Computable comparisonConstantDiagonal
end Arithmetic.E.ConstantFamily
end
end

/- P.M28530 -/
section
namespace Arithmetic.E.MonicCond
/-- 以 4 ^ ((l + b + 1) / 2) - 1 定义此量。 -/
def mBImpl (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
/-- 以 6 定义此量。 -/
def boundedDegreeMvPoly_6 : ℕ := 6
/-- 以 22 定义此量。 -/
def mvPolyBound : ℕ := 22
/-- 用和定义 isAdicIdeal2。 -/
def isAdicIdeal2 : ℕ := boundedDegreeMvPoly_6 + 1 + 2 * mvPolyBound
/-- 以 isAdicIdeal2 + 3 定义此量。 -/
def submodAux_50 : ℕ := isAdicIdeal2 + 3
/-- 以 mBImpl boundedDegreeMvPoly_6 l 定义此量。 -/
def inlAux_6 (l : ℕ) : ℕ := mBImpl boundedDegreeMvPoly_6 l
end Arithmetic.E.MonicCond
end

/- P.M98974 -/
section
open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCond
open APF.PPM.WCP
/-- 用存在条件刻画与和式有关的性质。 -/
def ArithMonicCondCond_4 (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
        (fun a => WVD.ProjH.wt (WVD.wittVector_8 p i) a < l * T)
      + ∑ i : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_10 p)
          (fun a => (l + c) * T < WVD.ProjH.wt (WVD.wittVector_8 p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WVD.eNNRealLeMetric (m := m) x (WVD.wittVector_18 p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i,
              e i < WVD.ProjH.wt (WVD.wyA p i0) a))
    < WVD.eNNRealLeMetric (n := n) (m := m) x (WVD.wittVector_10 p) (fun _ => True)
/-- 规定乘方所需满足的全称条件。 -/
def ArithMonicCondCond_6 (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, ArithMonicCondCond_4 n q (b + 1 + 2 * c') (mBImpl b l) l
/-- 要求满足 ArithMonicCondCond_6 n q b c'。 -/
def LiftCountCond : Prop := ∀ n q b c' : ℕ, ArithMonicCondCond_6 n q b c'
/-- 要求存在 P 使 WVD.elim2 B' m (l * T) ((l + c) * T) T P。 -/
def PrimeCharPCond_189 (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WVD.elim2 B' m (l * T) ((l + c) * T) T P
/-- 要求满足 PrimeCharPCond_189 n q c m l。 -/
def ArithMonicCondCond_3 : Prop := ∀ n q c m l : ℕ, ArithMonicCondCond_4 n (q + 1) c m l → PrimeCharPCond_189 n q c m l
/-- 要求存在 P 使 P ≠ 0。 -/
def PrimeInfiniteCond_3 (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s
/-- 要求满足 PrimeInfiniteCond_3 (c + 2) m l。 -/
def ArithMonicCondCond_2 : Prop := ∀ c m l : ℕ, PrimeCharPCond_189 2 3 c m l → PrimeInfiniteCond_3 (c + 2) m l
end Arithmetic.E.MonicCond
end
end

/- P.M26213 -/
section
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
/-- 将加法移到幂塔底层，证明数值只会增大。 -/
theorem towerBoundAux_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith
/-- 对幂塔的层数归纳，证明它随初值单调。 -/
theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundAux_2 h y c)
/-- 以初值给出幂塔的下界。 -/
theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundAux_2 h 0 y)
/-- 用附加两层指数的幂塔作上界，并保留可调整的偏移量。 -/
def BelowA (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)
variable {h y c c' a b : ℕ}
/-- 增大偏移量时，原来的上界条件仍然成立。 -/
theorem BelowA.mono (ha : BelowA h y c a) (hc : c ≤ c') : BelowA h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
/-- 较小的数沿用较大的数的幂塔界。 -/
theorem BelowA.lam2 (ha : BelowA h y c a) (hb : b ≤ a) : BelowA h y c b := hb.trans ha
/-- 把一次指数的上界嵌入两层指数的界。 -/
theorem belowAux (ha : a ≤ 2 ^ (y + c)) : BelowA h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
/-- 初值至少为二十时可吸收不超过二的二十次幂的常数。 -/
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowA h y 0 a :=
  belowAux (ha.trans (Nat.pow_le_pow_right two_pos hy))
/-- 以幂指数作为偏移量的增量，控制已有界的数的乘方。 -/
theorem BelowA.pow (ha : BelowA h y c a) (e : ℕ) : BelowA h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_
      (Nat.pow_le_pow_right two_pos (towerBoundAux_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
/-- 取两个偏移量的最大值再加二，控制乘积。 -/
theorem BelowA.mul (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a * b) :=
  (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
/-- 放宽公共的偏移量以控制和。 -/
theorem BelowA.add (ha : BelowA h y c a) (hb : BelowA h y c' b) :
    BelowA h y (max c c' + 2) (a + b) := by
  refine (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
/-- 把偏移量并入初值，保持原幂塔不变。 -/
theorem BelowA.isTranscendenceBasisA (ha : BelowA h y c a) : BelowA h (y + c) 0 a := ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
omit hy hk
end LamStmt
open LamStmt
end Arithmetic.E
end

/- P.M43051 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLeTheory
open APF MvPolynomial NumberField
section House
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 house (x * y) ≤ house x * house y。 -/
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 证明 house x 非负。 -/
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 给出 house (∑ a ∈ s, f a) 的上界。 -/
theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明 house ((n : F)) ≤ |(n : ℝ)|。 -/
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后得到 house (1 : F) ≤ 1。 -/
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明 house (x ^ e) ≤ house x ^ e。 -/
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end House
end HouseNormMulLeTheory
end Arithmetic
end
end
end

/- P.M37527 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLeTheory
open NumberField Polynomial
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 house (x * y) ≤ house x * house y。 -/
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 证明 house x 非负。 -/
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 给出 house (∑ a ∈ s, g a) 的上界。 -/
theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s,
    house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明 house ((n : F)) ≤ |(n : ℝ)|。 -/
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后得到 house (1 : F) ≤ 1。 -/
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明 house (x ^ e) ≤ house x ^ e。 -/
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end NormMulLeNormSumLeTheory
end Arithmetic
end
end
end

/- P.M93498 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 给出 wittVectorAevalEq_2 的逐点定义。 -/
def wittVectorAevalEq_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    psIdl K (fun _ : ι × Fin d => n) →ₐ[K] psIdl K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p
        (fun _ : ι × Fin d => n) K (q.1, a))
end Arithmetic
end
end
end

/- P.M26400 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace UnpairedMulOneDivCancelTheory
/-- 用多项式估计证明乘方的比较关系。 -/
theorem oneLePow_17 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := oneLePow_17 a ha n
    nlinarith
/-- 用多项式估计证明 (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b。 -/
theorem powBoundAux_1589 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := oneLePow_17 _ (by linarith) c
  nlinarith
/-- 用线性估计证明 maxAux_15 b 非负。 -/
theorem maxNonneg_7 (b : ℕ) : 0 ≤ maxAux_15 b := by
  have h : 0 ≤ maxAux_30 b (coeffEqF b) := by unfold maxAux_30 isAdicIdeal2 cVImpl; positivity
  unfold maxAux_15
  have := le_max_right (max (max (maxAux_22 b (coeffEqF b)) (maxAux_37 b (coeffEqF b))) (maxAux_28 b (coeffEqF b))) (maxAux_30 b (coeffEqF b))
  linarith
/-- 给出 maxAux_15 b 的上界。 -/
theorem maxLePow_25 (b : ℕ) (hb : 1 ≤ b) : maxAux_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := powBoundAux_1589 b hb
  have hc0 : |coeffEqF b| = 65 * (b : ℝ) + 5 := by
    unfold coeffEqF
    rw [abs_of_nonneg (by positivity)]
    ring
  have hB2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right hB2 (by linarith)
  have pairIdentity : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3A : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : maxAux_30 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_30, isAdicIdeal2, cVImpl, hc0]; nlinarith
  have indepAux_40 : maxAux_28 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_28, maxAux_30, maxAux_45, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hLogBd47 : maxAux_22 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_22, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have loc62 : maxAux_37 b (coeffEqF b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [maxAux_37, maxAux_28, maxAux_30, maxAux_45, maxAux_35, maxAux_26, isAdicIdeal2, maxAux_40, cVImpl, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLogBd47 loc62) indepAux_40) hT
  unfold maxAux_15
  nlinarith
/-- 逐步推得 0 < minMax_2 b k 等条件。 -/
theorem minMaxPos (b k : ℕ) (hk : 1 ≤ k) : 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧ maxAux_15 b * k * minMax_2 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := maxNonneg_7 b
  have hTotalLePow : 0 ≤ maxAux_15 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < maxAux_15 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < minMax_2 b k := by unfold minMax_2; exact lt_min one_pos (lt_min h1 h2)
  have e1 : minMax_2 b k ≤ 1 := by unfold minMax_2; exact min_le_left _ _
  have e2 : minMax_2 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3A : minMax_2 b k ≤ (1 / (k : ℝ)) / (maxAux_15 b * k + 1) := by
    unfold minMax_2; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left e3A hTotalLePow
    have h4 : maxAux_15 b * k * ((1 / (k : ℝ)) / (maxAux_15 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith
/-- 用乘方定义 mat52。 -/
def mat52 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
/-- 用和定义 matrixAux_63。 -/
def matrixAux_63 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * mat52 b k + 2 * b)
/-- 用乘方定义 computableGt_20。 -/
def computableGt_20 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * mat52 b k ^ (b + 2)) ^ (8 * n ^ 2)
/-- 用乘方定义 computableGtMatrix。 -/
def computableGtMatrix (b n k : ℕ) : ℕ := 7 * n * computableGt_20 b n k * b * mat52 b k ^ 3 * matrixAux_63 b n k ^ 2
/-- 求出 comparisonConstant b n k 的等价表达式。 -/
theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * mat52 b k ^ 3 * matrixAux_63 b n k * computableGtMatrix b n k ^ (2 * b) + 100 := rfl
/-- 借助整数运算证明 a ^ m ≤ a' ^ m'。 -/
theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)
section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbbImpl : b ≤ b') (hnn : n ≤ n') (hkkImpl : k ≤ k')
include hb hk in
/-- 借助整数运算证明 mat52 b k 为正。 -/
theorem matrixPos_14 : 0 < mat52 b k := by
  unfold mat52
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbbImpl hkkImpl in
/-- 利用单调性证明 mat52 b k ≤ mat52 b' k'。 -/
theorem matrixBound_254 : mat52 b k ≤ mat52 b' k' := by
  unfold mat52
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbbImpl
  gcongr
include hb hk hbbImpl hnn hkkImpl in
/-- 利用单调性证明 matrixAux_63 b n k ≤ matrixAux_63 b' n' k'。 -/
theorem matrixBound_232 : matrixAux_63 b n k ≤ matrixAux_63 b' n' k' := by
  unfold matrixAux_63
  have := matrixBound_254 hb hbbImpl hkkImpl
  gcongr
include hb hn hk in
/-- 借助整数运算证明 matrixAux_63 b n k 为正。 -/
theorem matrixPos_15 : 0 < matrixAux_63 b n k := by
  unfold matrixAux_63
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
/-- 证明 computableGt_20 b n k 为正。 -/
theorem computableGtPos : 0 < computableGt_20 b n k := by
  unfold computableGt_20
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) _
include hb hk hbbImpl hnn hkkImpl in
/-- 给出 computableGt_20 b n k 的上界。 -/
theorem computableGtBound_2 : computableGt_20 b n k ≤ computableGt_20 b' n' k' := by
  unfold computableGt_20
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : mat52 b k ^ (b + 2) ≤ mat52 b' k' ^ (b' + 2) := pm (matrixPos_14 hb hk) (matrixBound_254 hb hbbImpl hkkImpl) (by omega)
  have h3 : 3 ^ (25 + b) * mat52 b k ^ (b + 2) ≤ 3 ^ (25 + b') * mat52 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (matrixPos_14 hb hk) _)) h3 h4
include hb hn hk in
/-- 借助整数运算证明 computableGtMatrix b n k 为正。 -/
theorem valuePos_172 : 0 < computableGtMatrix b n k := by
  unfold computableGtMatrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (computableGtPos hb hk)) (by omega)) (pow_pos (matrixPos_14 hb hk) _)) (pow_pos (matrixPos_15 hb hn hk) _)
include hb hn hk hbbImpl hnn hkkImpl in
/-- 给出 computableGtMatrix b n k 的上界。 -/
theorem unfoldMatrixBoundLe : computableGtMatrix b n k ≤ computableGtMatrix b' n' k' := by
  unfold computableGtMatrix
  have h1 := computableGtBound_2 (n := n) (n' := n') hb hk hbbImpl hnn hkkImpl
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  gcongr
include hb hn hk hbbImpl hnn hkkImpl in
/-- 给出 comparisonConstant b n k 的上界。 -/
theorem comparisonConstantBound : comparisonConstant b n k ≤ comparisonConstant b' n' k' := by
  rw [comparisonConstantEqMatrix, comparisonConstantEqMatrix]
  have h2 := matrixBound_254 hb hbbImpl hkkImpl
  have h3 := matrixBound_232 hb hk hbbImpl hnn hkkImpl
  have h4 : computableGtMatrix b n k ^ (2 * b) ≤ computableGtMatrix b' n' k' ^ (2 * b') :=
    pm (valuePos_172 hb hn hk) (unfoldMatrixBoundLe hb hn hk hbbImpl hnn hkkImpl) (by omega)
  gcongr
end mono
/-- 改写后证明 comparisonConstant b n k = 100。 -/
theorem comparisonConstantEq (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant b n k = 100 := by
  rw [comparisonConstantEqMatrix]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, mat52]
/-- 证明 Computable fun x => f x + g x。 -/
theorem coeffEq {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
/-- 证明 Computable fun x => f x * g x。 -/
theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
/-- 证明 Computable fun x => f x ^ g x。 -/
theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
/-- 证明 Computable fun _ : ℕ => c。 -/
theorem computableGtC (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c
end UnpairedMulOneDivCancelTheory
open UnpairedMulOneDivCancelTheory in
/-- 由 b 推出 MaxMinMaxCond。 -/
theorem maxNonneg : MaxMinMaxCond :=
  ⟨fun b hb => ⟨maxNonneg_7 b, maxLePow_25 b hb⟩, fun b k hk => minMaxPos b k hk⟩
open UnpairedMulOneDivCancelTheory in
/-- 分情况证明条件 ComparisonConstantComputable。 -/
theorem leAddLeftPosOfNeZero : ComparisonConstantComputable := by
  intro b b' n n' k k' hbbImpl hnn hkkImpl
  by_cases h : b * n * k = 0
  · rw [comparisonConstantEq b n k h, comparisonConstantEqMatrix]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparisonConstantBound hb hn hk hbbImpl hnn hkkImpl
open UnpairedMulOneDivCancelTheory in
/-- 逐点验证条件 ComputableComparisonConstant。 -/
theorem ncardCard_2 : ComputableComparisonConstant := by
  have hidAux : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computableGtPow hidAux (computableGtC 2)
  have hE : Computable fun k : ℕ => mat52 (k ^ 2) k := by
    have h := coeffMemW (coeffMemW (coeffMemW (computableGtC 100) (coeffEq hb (computableGtC 1))) hidAux)
      (coeffEq (coeffMemW (coeffMemW (coeffMemW (computableGtC (10 ^ 4)) (computableGtPow hb (computableGtC 2))) (computableGtPow (coeffMemW (computableGtC 2) hb) hb)) hidAux) (computableGtC 1))
    exact h
  have hA : Computable fun k : ℕ => matrixAux_63 (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (computableGtC 4) hidAux) (coeffEq (coeffEq (computableGtC 5) (coeffMemW (coeffEq hb (computableGtC 2)) hE)) (coeffMemW (computableGtC 2) hb))
    exact h
  have hH : Computable fun k : ℕ => computableGt_20 (k ^ 2) k k := by
    have h := computableGtPow (coeffMemW (computableGtPow (computableGtC 3) (coeffEq (computableGtC 25) hb)) (computableGtPow hE (coeffEq hb (computableGtC 2))))
      (coeffMemW (computableGtC 8) (computableGtPow hidAux (computableGtC 2)))
    exact h
  have hY : Computable fun k : ℕ => computableGtMatrix (k ^ 2) k k := by
    have h := coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 7) hidAux) hH) hb) (computableGtPow hE (computableGtC 3))) (computableGtPow hA (computableGtC 2))
    exact h
  have h := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
    (computableGtC 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := coeffEq (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hb) hidAux) (computableGtPow hE (computableGtC 3))) hA)
      (computableGtPow hY (coeffMemW (computableGtC 2) hb))) (computableGtC 100)
    exact h2
  have heq : comparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * mat52 (k ^ 2) k ^ 3 * matrixAux_63 (k ^ 2) k k * computableGtMatrix (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact comparisonConstantEqMatrix (k ^ 2) k k
  unfold ComputableComparisonConstant
  rw [heq]
  exact h'
end Arithmetic.E.ConstantFamily
end
end
