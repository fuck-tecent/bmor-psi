import Conjectures.Goldbach.AlreadSlopeTwo.ImageEstimates2
import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 比较素数处约化的像，估计局部误差对整体界的贡献。 -/

section -- P.M66254
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 将 S、J 等组织成一组数据。 -/ structure LiftData (A : SmMask) (n : ℕ) where
  S : SubRead A n
  J : ℝ
  U : ℕ
  π : ℝ
  x : ℝ
  H : ℝ
  μ₁ : ℝ
  N : ℕ
namespace LiftData
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
/-- 以 L.S.lam / (L.U : ℝ) ^ 5 定义此量。 -/ def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
/-- 以 ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊ 定义此量。 -/ def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
/-- 用乘方定义 h。 -/ def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
/-- 以 L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U 定义此量。 -/ def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
/-- 以 L.U * (L.S.lam : ℝ) ^ 2 * L.J 定义此量。 -/ def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J
/-- 将 arithmeticAllDegreesFormLe、lam 等组织成一组数据。 -/ structure LamLowDepData : Prop where
  arithmeticAllDegreesFormLe : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.algIndepEqZero ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  powLeAdd : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) ≤ L.J
  lamBinEntropy_2 : (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 40 * L.S.ratFuncSubmodule * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  arithmeticOrder : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 0 ≤ L.S.real18 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.binBd p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ logFinrank_2 A.F ≤ L.H ∧ 1 ≤ L.H ∧ L.U ≤ L.x
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 要求存在 y 使 A.FamInter L.ρ (D + c * L.h) y。 -/ def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, LocMes Z z 0 → ∃ y, A.FamInter L.ρ (D + c * L.h) y ∧ L.S.SmBd Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
/-- 将 card、facBd 等组织成一组数据。 -/ structure SrLam (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  facBd : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  logLeRk : c ≤ L.U
/-- 要求存在 y 使 A.FamInter R (L.h / 2) y。 -/ def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → sm16), LocMes Z (fun _ => z) 0 → ∃ (y : A.M.F) (R : ℕ),
  A.FamInter R (L.h / 2) y ∧ L.S.SmBd Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2) (100 * L.π) (L.μ₁ / 2)
/-- 以 ⌊Real.exp (z / 2)⌋₊ 定义此量。 -/ def finInf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
/-- 用ℕ定义 cardMembership。 -/ def cardMembership (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in cardMembership x p (z / 2 + 3 * x) ∪ cardMembership x p (z - Real.log (finInf z))
end LiftData
/-- 用σ定义 inlInr_4。 -/ def inlInr_4 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
/-- 用σ定义 inlInr_5。 -/ def inlInr_5 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) : (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
/-- 根据条件分段定义 cardAux_118。 -/ def cardAux_118 {r n : ℕ} (T : Finset (Fin r)) (j : ℕ) (q : {I : Finset (Fin r) // I ⊆ T} × Fin n) : ℝ≥0 :=
  if q.1.1.card + (q.2 : ℕ) = j then 1 else 0
/-- 以 2 * x * ((r : ℝ) - I.card) 定义此量。 -/ def cardAux_18 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)
/-- 规定矩阵所需满足的全称条件。 -/ def SubmodCond_15 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16)
  (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W → (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.MatrixCondZModCond P Z w a y e p → S.MatrixCondZModCond P Z' w' a' y' e' p → dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ t →
  S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a a') (APF.RMA.box y y') (e + e' + t) p
/-- 要求存在 y' 使 A.FamInter L.ρ D y'。 -/
def SubmodSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.psIdl) (w' : σ → 𝒜' → A.psIdl)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : sgEquiv) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.IsFinGenerated y → A.D y ≤ k * D →
  L.S.SmBd Z w (k • a) y (k * e) (90 * L.π) m → L.S.FamA Z L.π → (∀ α, Loc (Z α)) → saMvP (submodAux_21 g (eNNRealId φ Z)) Z' L.π →
  TopBotCond φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U → ∃ y', A.FamInter L.ρ D y' ∧ L.S.SmBd Z' w' a y' (e + L.ε / 2) (100 * L.π) m
/-- 规定矩阵所需满足的全称条件。 -/
def BaseLiftCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl),
  ((∀ P, MatrixCond_2 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) → L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl), Function.Injective f →
      z' ∘ f = z → (∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) → L.Lift z' w' a D c
/-- 规定和所需满足的全称条件。 -/
def BddDeg : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.SrLam (Sum.elim z z') (inlInr_5 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (inlInr_4 w w') (inlInr_5 a a') (D + D') (c + c' + 1)
/-- 规定乘方所需满足的全称条件。 -/
def ElimInlCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z z' : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl)
  (a : (σ ⊕ σ) × Fin n → ℝ≥0) (s : A.psIdl) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z z') a D c → (∀ α, z' α + 2 * L.x ≤ z α) →
  (∀ α, SubMem (fun j => a (.inl α, j)) fun j => a (.inr α, j)) → varLocalHeight s ≤ L.H → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
  L.Lift (Sum.elim z z') (inlInr_4 w w) a D c → L.Lift (Sum.elim z z') (matrixAux_31 Sum.inl Sum.inr (fun _ => s) (inlInr_4 w w)) a D (c + 1)
/-- 限制 dist ((2 : ℝ≥0)⁻¹ • y) z 的上界。 -/
def MetricSpaceDistCond : Prop := ∀ {X : Type} [MetricSpace X] [RMA X] [CAT0 X] (y z : X) (r e : ℝ), radius z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - radius y / 2 + e ^ 2 / r
/-- 规定对数所需满足的全称条件。 -/
def ElimLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z z') (arithmeticAllDegreesForm_4 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (arithmeticAllDegreesForm_4 j)
    (D + L.κ₁ * Real.log u) (c + 1)
/-- 规定指数函数所需满足的全称条件。 -/
def CardCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.SrLam z a D c → Fintype.card σ' ≤ L.U → (∀ α β, natDeg w α (k β) = 0) →
  (Matrix.of fun β β' => natDeg w' β (k β')).det ≠ 0 → logNorm (Matrix.of fun β β' => natDeg w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c → L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
/-- 要求满足 L.Lift z (fun _ => w) a D (c + 1)。 -/
def ElimLogCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.psIdl)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) → L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)
section Generators
variable {A : SmMask} {n : ℕ} (L : LiftData A n) (G : ComputableMatrixCond_4 A.F n (L.U ^ 13) L.H)
/-- 记录与和有关的约束。 -/ def LiftData.LiftCardCond (z : ℝ) (j : Fin n) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift (fun I => z + cardAux_18 L.x I) (fun _ : Unit => phaseAux G.s ∅) (Pi.single ((), j) 1) D c
/-- 要求 2 * 2 ^ G.r ≤ L.N 等条件。 -/ def LiftData.GeneratorsH (p : ℕ) : Prop := 2 * 2 ^ G.r ≤ L.N ∧ 30 * (G.r + 1) ^ n * (p + 1) ^ n ≤ L.U
end Generators
/-- 规定矩阵所需满足的全称条件。 -/
def GeneratorsCondCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCond_4 A.F n (L.U ^ 13) L.H), L.GeneratorsH G 0 →
  ∀ (T : Finset (Fin G.r)) (j : ℕ) (z : ℝ), j < n → L.x ≤ z → (∀ c : ℕ, c ≤ T.card → L.Base (z + 2 * L.x * c)) →
  L.Lift (fun I : {I // I ⊆ T} => z + 2 * L.x * ((T.card : ℝ) - I.1.card)) (fun I I' : {I // I ⊆ T} => phaseAux G.s I.1 I'.1)
    (cardAux_118 T j) 0 (3 * (T.card + 1) ^ (j + 1) - 2)
/-- 要求满足 L.LiftCardCond G z j 0 (3 * (G.r + 1) ^ n)。 -/
def GeneratorsCondBaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCond_4 A.F n (L.U ^ 13) L.H), L.GeneratorsH G 0 →
  ∀ (z : ℝ) (j : Fin n), L.H + 3 * L.x ≤ z → (∀ c : ℕ, c ≤ G.r → L.Base (z + 2 * L.x * c)) → L.LiftCardCond G z j 0 (3 * (G.r + 1) ^ n)
/-- 规定对数所需满足的全称条件。 -/
def GeneratorsCondCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCond_4 A.F n (L.U ^ 13) L.H), L.GeneratorsH G 0 →
  ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 10 * L.x ≤ z → z ≤ 2 * L.J → c + c' + 5 ≤ L.U →
  L.LiftCardCond G (z / 2 + 3 * L.x) j (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.LiftCardCond G (z - Real.log (LiftData.finInf z)) i
    (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z))) c') → L.LiftCardCond G z j (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
/-- 规定矩阵所需满足的全称条件。 -/
def GeneratorsCondCardMembership : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.LamLowDepData → ∀ (G : ComputableMatrixCond_4 A.F n (L.U ^ 13) L.H) (p : ℕ), L.GeneratorsH G p →
  ∀ (z : ℝ) (j : Fin n), 2 ^ p * (L.H + 10 * L.x) ≤ z → z ≤ 2 * L.J →
  (∀ z' ∈ LiftData.cardMembership L.x p z, ∀ c : ℕ, c ≤ G.r → L.Base (z' + 2 * L.x * c)) → L.LiftCardCond G z j (((j : ℕ) + 1) * L.κ₁ * z) L.U
/-- 规定基数所需满足的全称条件。 -/ def CardMembershipCardCond : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z → (LiftData.cardMembership x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftData.cardMembership x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M19092
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
/-- 将 S、r 等组织成一组数据。 -/ structure RealDep (A : SmMask) (n : ℕ) where
  S : SubRead A n
  r : ℕ
  s : Fin r → A.psIdl
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realAux_2 : ℝ
  realAux_5 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ
/-- 将 int组织成一组数据。 -/ class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool
/-- 要求存在 g 使 saMvP (submodAux_21 g Z) (eNNRealId φ Z) p。 -/
def SgSm {X : Type} [MetricSpace X] [MulAction sgEquiv X] {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId φ Z) p ∧ dist (g • pt) pt ≤ δ
/-- 以 fun l => φ (fun α => v (α, l.2)) l.1 定义此量。 -/
def powNeZero {σ τ C : Type} (φ : (σ → ℤ) → τ → ℤ) (v : σ × C → ℤ) : τ × C → ℤ := fun l => φ (fun α => v (α, l.2)) l.1
/-- 以 Function.update v α (v α + u * v γ) 定义此量。 -/
def updateTop {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
/-- 根据条件分段定义 topBot_2。 -/ def topBot_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ := fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0
namespace RealDep
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
/-- 以 Finset (Fin K.r) 定义此量。 -/ abbrev C : Type := Finset (Fin K.r)
/-- 以 K.S.lam 定义此量。 -/ def lam : ℝ := K.S.lam
/-- 以 K.S.lam / (K.Q : ℝ) ^ i 定义此量。 -/ def erA (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
/-- 以 K.J / (K.Q : ℝ) ^ 13 定义此量。 -/ def L : ℝ := K.J / (K.Q : ℝ) ^ 13
/-- 以 √K.S.κ 定义此量。 -/ def sig : ℝ := √K.S.κ
/-- 根据条件分段定义 row。 -/ def row (b : Bool) (I : K.C) : A.psIdl := if b then (if I = ∅ then 1 else 0) else phaseAux K.s ∅ I
/-- 用和式定义 val。 -/ def val (c : K.C → ℤ) : A.psIdl := ∑ I, (c I : A.psIdl) * phaseAux K.s ∅ I
/-- 根据条件分段定义 mvPIffEval。 -/
def mvPIffEval (σ : Type) [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (l : σ × K.C) : A.psIdl := if l.1 = α then K.row (IntMetricSpaceMulActionDepClass.int α) l.2 else 0
/-- 以 z l.1 + cardAux_18 K.x l.2 定义此量。 -/ def filterAux_4 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := z l.1 + cardAux_18 K.x l.2
/-- 用存在条件刻画与乘方有关的性质。 -/ def CardAbs (b : Bool) (z : ℝ) : Prop := if b then z = K.realAux_2 else ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.realAux_5 + i * K.L
/-- 引入条件 A.FamInter (c * K.ρ) (c * K.D₀) y。 -/ def SubmodCond_8 (c : ℕ) (y : A.M.F) : Prop := A.FamInter (c * K.ρ) (c * K.D₀) y
/-- 引入条件 A.FamInter K.ρ₀ K.D₁ y。 -/ def SmSmH2 (y : A.M.F) : Prop := A.FamInter K.ρ₀ K.D₁ y
/-- 记录与乘方有关的约束。 -/ def SubmodSubmodCondCond (y : A.M.F) : Prop := A.FamInter (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
/-- 要求 K.SubmodCond_8 c y 等条件。 -/ def ssrMvP {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.SubmodCond_8 c y ∧ K.S.SmBd Z w a y e (i * K.π) (c * K.μ)
/-- 给出 affHt 的逐点定义。 -/
def affHt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
/-- 将 hLe_4、nStrictBound 等组织成一组数据。 -/ structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBd6 : n ≤ K.Q
  hJBound : (K.Q : ℝ) ^ 60 ≤ K.J
  powBd15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberHeights : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.algIndepEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEnt : K.S.lamBinEnt ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  logBd : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π
  logDetEqMax : 1 ≤ K.realAux_2 ∧ 0 ≤ K.S.real18 ∧ K.realAux_2 + K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.realAux_2 + 2 * K.x * K.r ≤ K.realAux_5 ∧ K.realAux_5 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  subA : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.realAux_2 ∧
    logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  cardGt2 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.erA 60
  field : logFinrank_2 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, varLocalHeight (phaseAux K.s ∅ I) ≤ K.J / K.Q
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
/-- 要求存在满足乘方条件的 y。 -/
def SubmodLamCond_3 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → sm16), K.CardAbs b z → LocMes V (fun I => z + cardAux_18 K.x I) 0 →
  ∃ y, A.FamInter K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.erA 90 * K.lam * K.J) y ∧
    K.S.SmBd V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.erA 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
/-- 要求存在 m 使 m ≠ 0。 -/ def CardExpCond : Prop := ∀ (Λ : Type) [Fintype Λ] (z : Λ → A.psIdl), Fintype.card Λ ≤ K.Q ^ 2 → ∃ (m : A.psIdl) (c : Λ → K.C → ℤ),
  m ≠ 0 ∧ varLocalHeight m ≤ K.J ∧ ∀ l, m * z l = K.val (c l) ∧ (z l = 0 → c l = 0) ∧ ∀ I, |(c l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + varLocalHeight (z l))
/-- 将 num、one 等组织成一组数据。 -/ structure Std : Prop where
  num : K.LamLowDepData
  one : K.SubmodLamCond_3
  hCEq : K.CardExpCond
end RealDep
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 为类型推断提供 mat2 实例。 -/ instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (mat2 dep) := ⟨Prod.snd⟩
/-- 将 hDepPos、tau 等组织成一组数据。 -/ structure DepTauDep (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (InrD dep) ≤ K.Q
section depAux_150
variable (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 以 InrD dep × Fin (K.Q ^ 13 + 1) 定义此量。 -/ abbrev DepMatrixCarrier : Type := InrD dep × Fin (K.Q ^ 13 + 1)
/-- 以 DepMatrixCarrier K dep ⊕ mat2 dep 定义此量。 -/ abbrev toLexA : Type := DepMatrixCarrier K dep ⊕ mat2 dep
/-- 以 ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 定义此量。 -/ def rangeInc (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
/-- 用ℕ定义 zGtSub。 -/ def zGtSub (β : InrD dep) : ℕ → toLexA K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
/-- 用toLexA定义 logLeRk2。 -/ def logLeRk2 : toLexA K dep → ℝ
  | .inl x => K.realAux_5 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realAux_5
  | .inr (_, true) => K.realAux_2
/-- 根据条件分段定义 rangeInclusionDep。 -/ def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1.1) then dep3 (G.InrD.matDep x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
/-- 用toLexA定义 aevalEqCoeff。 -/ def aevalEqCoeff : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
/-- 用toLexA定义 depAux_5。 -/ def depAux_5 : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => dep3 (G.InrD.matDep β) 0 j
  | (.inr (_, true), _) => 0
/-- 用mat2定义 algMap。 -/ def algMap : mat2 dep → toLexA K dep
  | (β, false) => zGtSub K dep β (rangeInc K τ (G.InrD.submatId β))
  | (β, true) => .inr (β, true)
/-- 用mat2定义 polyMvP。 -/ def polyMvP (ω : ι → ℝ≥0) : mat2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.InrD.submatId β) = τ (G.InrD.submatId β) then dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j else 0
  | ((_, false), _) => 0
/-- 用toLexA定义 depAux_19。 -/ def depAux_19 (ω : ι → ℝ≥0) : toLexA K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polyMvP K dep τ ω (x, j)
/-- 用toLexA定义 depAux_8。 -/ def depAux_8 (u : ℤ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zGtSub K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
/-- 为类型推断提供 DepMatrixCarrier 实例。 -/ instance : IntMetricSpaceMulActionDepClass (DepMatrixCarrier K dep) := ⟨fun _ => false⟩
/-- 为类型推断提供 toLexA 实例。 -/ instance : IntMetricSpaceMulActionDepClass (toLexA K dep) := ⟨Sum.elim (fun _ => false) Prod.snd⟩
/-- 给出 dep11 的逐点定义。 -/ def dep11 (z : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.InrD.submatId β)
/-- 给出 depAux_21 的逐点定义。 -/ def depAux_21 (y : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) fun β => y (G.InrD.submatId β)
/-- 给出 matrixDep_3 的逐点定义。 -/ def matrixDep_3 (z : ι → K.C → ℤ) : (mat2 dep × K.C → ℤ) → mat2 dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) fun β => z (G.InrD.submatId β)
/-- 给出 matrixDep_4 的逐点定义。 -/ def matrixDep_4 (z : ι → K.C → ℤ) : mat2 dep → mat2 dep × K.C → A.psIdl := G.rkE dep (fun l => K.val (z l)) (K.mvPIffEval (mat2 dep))
/-- 将 I、I' 等组织成一组数据。 -/ structure DepSmDep where
  I : Finset MAI
  I' : Finset MAI
  Z : toLexA K dep × K.C → sm16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → sgEquiv
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set MAI)
  dependsOnInr : ∀ x c, DependsOn (Z (.inr x, c)) (I' : Set MAI)
  hElimGt : LocMes Z (K.filterAux_4 (logLeRk2 K dep)) 0
  depFilter : LocMes (Z ∘ Prod.map (algMap K dep τ) id) (K.filterAux_4 (logLeRk2 K dep ∘ algMap K dep τ)) 0
  inlDep : K.ssrMvP (Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) y₀ (K.erA 60) 100 1
  depAux_9 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erA 60) 100 1
  toPDet : K.SmSmH2 yp ∧ K.ssrMvP Z (K.mvPIffEval _) (depAux_5 K dep τ) yp (K.erA 60) 100 1
  depMatrix : ∀ ω, K.ssrMvP (Z ∘ Prod.map (algMap K dep τ) id) (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (Θ ω) (K.erA 60) 100 1
  depAux_16 : ∀ ω, K.ssrMvP Z (K.mvPIffEval _) (depAux_19 K dep τ ω) (Θ ω) (K.erA 60) 100 1
  exMatDiagonal : U 0 = y₀ ∧ (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧ ∀ l ≤ K.j₀, K.SubmodCond_8 (K.Q ^ 43) (U l) ∧
    radius (U l).negShift ≤ √2 ^ l * valLtOne K.S (aevalEqCoeff K dep τ) 0 + 2 ^ l * (2 * K.erA 60)
variable {K dep τ}
/-- 以 R.Z ∘ Prod.map (algMap K dep τ) id 定义此量。 -/ def DepSmDep.F (R : DepSmDep K dep τ) : mat2 dep × K.C → sm16 := R.Z ∘ Prod.map (algMap K dep τ) id
/-- 用A.natNeEval2定义 mvPEqEval。 -/
def DepSmDep.mvPEqEval (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
/-- 用A.natNeEval2定义 sub19。 -/
def DepSmDep.sub19 (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω)))
/-- 将 le、pos 等组织成一组数据。 -/ structure ValH (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realAux_2
  step : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) → SgSm (X := A.X q) R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (powNeZero (updateTop (zGtSub K dep β (i + 1)) (zGtSub K dep β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
  merge : ∀ l < K.j₀, A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
/-- 要求以 K.S.η 为上界。 -/ def DepSmDep.RampProfiles (R : DepSmDep K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
/-- 记录与乘方有关的约束。 -/ def DepSmDep.DepLamCond (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SgSm R.Z (R.mvPEqEval q m) (powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depAux_150
section Laws
variable (K : RealDep A n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCond : ι → ℕ) (Λ : A.X q) (F : mat2 dep × K.C → sm16)
/-- 限制 |(z l I : ℝ)| 的上界。 -/ def ExpLogCond (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
/-- 用存在条件刻画与指数函数有关的性质。 -/ def ExpLogCond_2 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ, (∀ l I, |(y l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ PrimrecConstCond l
/-- 限制 Real.log (q : ℕ) * dist Λ L2Pt.o 的上界。 -/ def LogDistCond : Prop := Real.log (q : ℕ) * dist Λ L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
/-- 限制 -A.logAux_2 q Λ y 的上界。 -/
def LamMatrixCond_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmodSubmodCondCond y → 0 ≤ e → K.S.NatDegreeBddDegreeCond_2 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logAux_2 q Λ y ≤ K.erA 10 * K.J * radius y.negShift + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erA 40 * K.J
/-- 要求以 Real.log (q : ℕ) * (A.natNeEval2 q).b y Λ 为上界。 -/
def DepMatrixCond_5 (wittVec4 : mat2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt wittVec4 (G.wt dep s t) - K.erA 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b y Λ
/-- 要求存在满足对数条件的 h。 -/ def SubgroupEquivLogCond : Prop := ∀ z, ExpLogCond_2 K q PrimrecConstCond z →
  ∃ h : sgEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erA 10 * K.J ∧ saMvP (submodAux_21 h F) (eNNRealId (matrixDep_3 K dep z) F) K.π
/-- 规定对数所需满足的全称条件。 -/ def MatrixDepCond (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.erA 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.negShift + K.erA 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.natNeEval2 q).b v Λ + K.J * cPair v.negShift x.negShift - K.erA 10 * K.J * radius v.negShift ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b v p
end Laws
/-- 将 q、Λ 等组织成一组数据。 -/ structure DepPrimesMatrixDepData (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : mat2 dep × K.C → sm16
  wittVec4 : mat2 dep → ℝ
  PrimrecConstCond : ι → ℕ
  mv : (ι → K.C → ℤ) → sgEquiv
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  intE : (A.natNeEval2 q).intE Λ = 0
  hElimGt : LocMes F (K.filterAux_4 wittVec4) 0
  size : ∀ α, K.CardAbs α.2 (wittVec4 α) ∧ K.realAux_2 ≤ wittVec4 α
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCond l * Real.log (q : ℕ) ∧ PrimrecConstCond l * Real.log (q : ℕ) ≤ 2 * K.J
  exFilter : mv 0 = 1
  submodMatrixDep : ∀ z, ExpLogCond K q PrimrecConstCond 2 z → saMvP (submodAux_21 (mv z) F) (eNNRealId (matrixDep_3 K dep z) F) K.π
  evalBd : LogDistCond K q Λ
  top : LamMatrixCond_2 K q Λ F
  mvP4 : DepMatrixCond_5 K q Λ F wittVec4
  small : SubgroupEquivLogCond K q PrimrecConstCond Λ F
/-- 用P定义 matrixDep_5。 -/ abbrev matrixDep_5 (K : RealDep A n) (dep : ι → ℕ) := ∀ P : A.PrA, FilterPrimesPrimes A n P (mat2 dep × K.C) → (A.rkBd P).M.Sub Unit
/-- 给出 specialisesElim 的逐点定义。 -/ def specialisesElim (K : RealDep A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (b : ℝ) : matrixDep_5 K dep :=
  fun P E => (K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
/-- 规定 ((A.rkBd P).act.hom h).app Unit (U P E) 的等价表达式。 -/
def SubgroupEquivLocCond {K : RealDep A n} {dep : ι → ℕ} (U : matrixDep_5 K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, LocU (fun ω α => E α ω) →
  ∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.rkBd P).act.hom h).app Unit (U P E) = U P E
namespace DepPrimesMatrixDepData
variable {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
/-- 引入条件 ExpLogCond K a.q a.PrimrecConstCond 1 z。 -/ abbrev IntLog (z : ι → K.C → ℤ) : Prop := ExpLogCond K a.q a.PrimrecConstCond 1 z
/-- 要求存在 p 使 (A.natNeEval2 a.q).intE p = 0。 -/
def IntegralEqLogCond_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.natNeEval2 a.q).intE p = 0 ∧ MatrixDepCond K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntLog z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.erA 10 * K.J
/-- 要求 a.IntLog x.y 等条件。 -/ def SrLam (x : G.DepTight dep (ι → K.C → ℤ)) : Prop := a.IntLog x.y ∧ DepCond_2 x.s x.t
/-- 以 A.poly2 a.q (a.mv z • a.Λ) T 定义此量。 -/ def matDep2 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.poly2 a.q (a.mv z • a.Λ) T
/-- 要求 A.SubBotBotCases T 等条件。 -/ def submodAux_47 (T : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.SubBotBotCases T ∧ -A.idlEqP T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcard (c * K.μ) fun P =>
    ∀ E, ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.polyE P T) (U P E) ≤ ϱ
/-- 将 x、subMemL 等组织成一组数据。 -/ structure DepSubMembershipFinDepData where
  x : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  subMemL : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFinGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SmSmH2 (x s t) ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (x s t) (K.erA 60) 100 1 ∧
    A.D (x s t) ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius (x s t).negShift ≤ K.Q * K.lam ∧
    A.logAux_2 a.q a.Λ (x s t) ≤ 2 * K.erA 9 * K.lam * K.J
  subA : ∀ s t b, b * K.sig ≤ subMemL s t b ∧ subMemL s t b ≤ b * K.sig + 2 * K.erA 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ ((x s t).step (subMemL s t b))
variable {a}
/-- 用A.cardPos2定义 val。 -/ def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.cardPos2 (a.mv x.y) ((V.x x.s x.t).step (V.subMemL x.s x.t x.β))
/-- 用specialisesElim定义 valBd2。 -/
def DepSubMembershipFinDepData.valBd2 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : matrixDep_5 K dep := specialisesElim K x.y x.s x.t (V.subMemL x.s x.t x.β)
end DepPrimesMatrixDepData
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M49337
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA
open APF.ResGeo (pairV smSz)
open Arithmetic.E (sm16 ZMod2)
/-- 要求 moveVar g (smSz I₀) = smSz I₀。 -/ def DifferentiableIcc (I₀ : Finset MAI) (g : sgEquiv) : Prop := moveVar g (smSz I₀) = smSz I₀
namespace SubRead
variable {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
/-- 用存在条件刻画与距离有关的性质。 -/ def SubmodFinrankBoundCond_3 (I₀ I : Finset MAI) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (x : (A.rkBd P).M.F), Indep E (smSz I) ∧
    (∀ h : sgEquiv, DifferentiableIcc I₀ h → moveVar h E = E → h • x = x) ∧
    (∀ g : sgEquiv, DifferentiableIcc I₀ g → Indep (moveVar g E) (pairV E (smSz I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.reduceFil P y) x ≤ e
/-- 用存在条件刻画与乘方有关的性质。 -/ def ZModCondSubmodCond (I₀ I : Finset MAI) (F : 𝒜 → sm16) (g : sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : MSS → Γ), Indep V (smSz I) ∧
    ∀ h : sgEquiv, DifferentiableIcc I₀ h → moveVar h V = V → ∀ α, moveVar h (moveVar g (E α)) = moveVar g (E α)
end SubRead
/-- 用σ定义 inlElim。 -/ def inlElim {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))
/-- 要求 DifferentiableIcc I g 等条件。 -/
def SubmodSubgroupEquivCond_10 : Prop := ∀ {Γ : Type} (E : MSS → Γ) (I K K' : Finset MAI) (g : sgEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset MAI) : Set MAI) → ResGeo.EquivPermH g K K' → Indep E (smSz I) → DifferentiableIcc I g ∧ Indep (moveVar g E) (smSz (I ∪ K))
/-- 要求存在 E 使 ZMod2 q V E p。 -/ def NeZeroSubmodCond_13 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → sm16) (I I' : Finset MAI)
  (E₀ : σ → MSS → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MAI)) → Disjoint I I' → ZMod2 q V E₀ p →
  ∃ (E : σ → MSS → ZMod q) (J : Finset MAI), ZMod2 q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set MAI)
/-- 规定半径所需满足的全称条件。 -/ def SubmodSubgroupEquivCond_11 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → sm16)
  (I₀ I : Finset MAI) (g : sgEquiv) (y : A.M.F) (e p m m' : ℝ), S.NatDegreeBddDegreeCond_2 F y e p m → S.ZModCondSubmodCond I₀ I F g p m' →
  S.SubmodFinrankBoundCond_3 I₀ I (g • y) (2 * (radius y.negShift + e)) e (m + m')
/-- 规定距离所需满足的全称条件。 -/ def SubmodIndepCond_3 : Prop := ∀ {K : Type} [Field K] (W : GsGeo K) {Γ : Type} (E : MSS → Γ) (I₀ : Finset MAI) (x : W.M.F)
  (δ : ℝ), Indep E (smSz I₀) → (∀ h : sgEquiv, DifferentiableIcc I₀ h → moveVar h E = E → h • x = x) →
  (∀ g : sgEquiv, DifferentiableIcc I₀ g → Indep (moveVar g E) (pairV E (smSz I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : sgEquiv, DifferentiableIcc I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : sgEquiv, DifferentiableIcc I₀ g → DifferentiableIcc I₀ g' →
    Indep (moveVar g E) (pairV E (smSz I₀)) → Indep (moveVar g' (pairV (moveVar g E) E)) (pairV (pairV (moveVar g E) E) (smSz I₀)) →
    dist (APF.RMA.box x (g • x)) (g' • (APF.RMA.box x (g • x))) ≤ √2 * δ
/-- 用存在条件刻画与距离有关的性质。 -/ def SubgroupEquivCardCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I₀ I : Finset MAI) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.SmH y → S.SubmodFinrankBoundCond_3 I₀ I y δ e m →
  (∃ g : sgEquiv, E.UnivFilterH.DisjointRenamingCond I g ∧ S.SubmodFinrankBoundCond_3 I₀ I (APF.RMA.box y (g • y)) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)) ∧
  (m + S.lamBinEntropy_2 < S.card → ∀ h : sgEquiv, DifferentiableIcc I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.algIndepEqZero)
/-- 限制 Φ y 的上界。 -/ def SubgroupEquivCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I₀ I : Finset MAI) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → sgEquiv) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, DifferentiableIcc I₀ (h l)) → S.SubgroupEquivBoxPminData I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.FamInter ρ D y → 2 ^ j * ρ ≤ S.ratFuncSubmodule → 2 ^ j * (D + S.lamBinEnt) ≤ S.TrdegOverCondition →
  S.SubmodFinrankBoundCond_3 I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.lamBinEntropy_2 < S.card →
  Φ y ≤ (a₀ + j * a') * radius y.negShift + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.algIndepEqZero)) + μ
/-- 要求满足 SubmodSubgroupEquivCond_11。 -/ def HeightTransferCond_56 : Prop := NumFieldCond_3 → SubmodSubgroupEquivCond_11
/-- 要求满足 SubmodIndepCond_3。 -/ def HeightTransferCond_53 : Prop := SubmodSubgroupEquivCond_10 → SubmodIndepCond_3
/-- 要求满足 SubgroupEquivCardCond_3。 -/
def HeightTransferCond_55 : Prop := NumFieldCond_3 → HtTransferA → SubmodSubgroupEquivCond_10 → SubmodIndepCond_3 → SubgroupEquivCardCond_3
/-- 要求满足 SubgroupEquivCond_2。 -/ def HeightTransferCond_54 : Prop := HtTransferA → SubgroupEquivCardCond_3 → SubgroupEquivCond_2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M79294
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
/-- 将 S、r 等组织成一组数据。 -/ structure RealDep (A : SmMask) (n : ℕ) where
  S : SubRead A n
  r : ℕ
  mon : Finset (Fin r) → A.psIdl
  hMonEqOne : mon ∅ = 1
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  realAux_2 : ℝ
  realAux_5 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ
/-- 将 int组织成一组数据。 -/ class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool
/-- 要求存在 g 使 saMvP (submodAux_21 g Z) (eNNRealId φ Z) p。 -/
def SgSm {X : Type} [MetricSpace X] [MulAction sgEquiv X] {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId φ Z) p ∧ dist (g • pt) pt ≤ δ
/-- 根据条件分段定义 updateTopUpdate。 -/ def updateTopUpdate {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
/-- 以 Function.update v α (v α + u * v γ) 定义此量。 -/
def updateTop {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
/-- 根据条件分段定义 topBot_2。 -/ def topBot_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ := fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0
namespace RealDep
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
/-- 以 Finset (Fin K.r) 定义此量。 -/ abbrev C : Type := Finset (Fin K.r)
/-- 以 K.S.lam 定义此量。 -/ def lam : ℝ := K.S.lam
/-- 以 K.S.lam / (K.Q : ℝ) ^ i 定义此量。 -/ def erA (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
/-- 以 K.J / (K.Q : ℝ) ^ 13 定义此量。 -/ def L : ℝ := K.J / (K.Q : ℝ) ^ 13
/-- 以 √K.S.κ 定义此量。 -/ def sig : ℝ := √K.S.κ
/-- 根据条件分段定义 row。 -/ def row (b : Bool) (I : K.C) : A.psIdl := if b then (if I = ∅ then 1 else 0) else K.mon I
/-- 以 ∑ I, (c I : A.psIdl) * K.mon I 定义此量。 -/ def val (c : K.C → ℤ) : A.psIdl := ∑ I, (c I : A.psIdl) * K.mon I
/-- 根据条件分段定义 mvPIffEval。 -/
def mvPIffEval (σ : Type) [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (l : σ × K.C) : A.psIdl := if l.1 = α then K.row (IntMetricSpaceMulActionDepClass.int α) l.2 else 0
/-- 以 if I = ∅ then 0 else K.x 定义此量。 -/ def exMvPEval (I : K.C) : ℝ := if I = ∅ then 0 else K.x
/-- 以 ⌈2 * K.x / K.L⌉₊ 定义此量。 -/ def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
/-- 用差定义 filterAux_4。 -/ def filterAux_4 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.realAux_2 (z l.1 - K.exMvPEval l.2)
/-- 用存在条件刻画与乘方有关的性质。 -/ def CardAbs (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.realAux_2) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.realAux_5 + i * K.L
/-- 根据条件分段定义 logBd。 -/ def logBd (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I else -3 * K.J
/-- 引入条件 A.FamInter (c * K.ρ) (c * K.D₀) y。 -/ def SubmodCond_8 (c : ℕ) (y : A.M.F) : Prop := A.FamInter (c * K.ρ) (c * K.D₀) y
/-- 引入条件 A.FamInter K.ρ₀ K.D₁ y。 -/ def SmSmH2 (y : A.M.F) : Prop := A.FamInter K.ρ₀ K.D₁ y
/-- 记录与乘方有关的约束。 -/ def SubmodSubmodCondCond (y : A.M.F) : Prop := A.FamInter (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
/-- 要求 K.SubmodCond_8 c y 等条件。 -/ def ssrMvP {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.SubmodCond_8 c y ∧ K.S.SmBd Z w a y e (i * K.π) (c * K.μ)
/-- 给出 affHt 的逐点定义。 -/
def affHt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
/-- 将 hLe_4、nStrictBound 等组织成一组数据。 -/ structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBd6 : n ≤ K.Q
  hJBound : (K.Q : ℝ) ^ 60 ≤ K.J
  powBd15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberHeights : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.algIndepEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEnt : K.S.lamBinEnt ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  logBd : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π
  logDetEqMax : 1 ≤ K.realAux_2 ∧ 0 ≤ K.S.real18 ∧ K.realAux_2 + K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.realAux_2 ≤ K.realAux_5 ∧ K.realAux_5 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  subA : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.realAux_2 ∧
    logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  cardGt2 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.erA 60
  field : logFinrank_2 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, varLocalHeight (K.mon I) ≤ K.exMvPEval I
  flat : 3 * K.x ≤ logFinrank_4 n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
/-- 要求存在满足乘方条件的 y。 -/ def SubmodLamCond_3 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → sm16), K.CardAbs b z →
  LocMes V (fun I => max K.realAux_2 (z - K.exMvPEval I)) 0 → ∃ y, A.FamInter K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.erA 90 * K.lam * K.J) y ∧
    K.S.SmBd V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.erA 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
/-- 要求 ℤ, y = K.val c 等条件。 -/
def CardExpCond : Prop := ∀ (y : A.psIdl) (z : ℝ), RedBaseCond n y → varLocalHeight y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
/-- 将 num、one 等组织成一组数据。 -/ structure Std : Prop where
  num : K.LamLowDepData
  one : K.SubmodLamCond_3
  hCEq : K.CardExpCond
end RealDep
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 为类型推断提供 mat2 实例。 -/ instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (mat2 dep) := ⟨Prod.snd⟩
/-- 将 hDepPos、tau 等组织成一组数据。 -/ structure DepTauDep (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (InrD dep) ≤ K.Q
section depAux_150
variable (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 以 InrD dep × Fin (K.Q ^ 13 + 1) 定义此量。 -/ abbrev DepMatrixCarrier : Type := InrD dep × Fin (K.Q ^ 13 + 1)
/-- 以 DepMatrixCarrier K dep ⊕ mat2 dep 定义此量。 -/ abbrev toLexA : Type := DepMatrixCarrier K dep ⊕ mat2 dep
/-- 以 ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 定义此量。 -/ def rangeInc (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
/-- 以 max (rangeInc K τ l) K.r₀ 定义此量。 -/ def top (l : ι) : ℕ := max (rangeInc K τ l) K.r₀
/-- 用ℕ定义 zGtSub。 -/ def zGtSub (β : InrD dep) : ℕ → toLexA K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.InrD.submatId β) - (i + 1)))
/-- 用toLexA定义 logLeRk2。 -/ def logLeRk2 : toLexA K dep → ℝ
  | .inl x => K.realAux_5 + ((top K τ (G.InrD.submatId x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realAux_5
  | .inr (_, true) => K.realAux_2
/-- 根据条件分段定义 rangeInclusionDep。 -/ def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.InrD.submatId x.1.1) then dep3 (G.InrD.matDep x.1.1) (top K τ (G.InrD.submatId x.1.1) - x.1.2) x.2 else 0
/-- 用toLexA定义 aevalEqCoeff。 -/ def aevalEqCoeff : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
/-- 用toLexA定义 depAux_5。 -/ def depAux_5 : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => dep3 (G.InrD.matDep β) 0 j
  | (.inr (_, true), _) => 0
/-- 用mat2定义 algMap。 -/ def algMap : mat2 dep → toLexA K dep
  | (β, false) => zGtSub K dep τ β (top K τ (G.InrD.submatId β))
  | (β, true) => .inr (β, true)
/-- 用mat2定义 polyMvP。 -/ def polyMvP (ω : ι → ℝ≥0) : mat2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.InrD.submatId β) = τ (G.InrD.submatId β) then dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j else 0
  | ((_, false), _) => 0
/-- 用toLexA定义 depAux_19。 -/ def depAux_19 (ω : ι → ℝ≥0) : toLexA K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polyMvP K dep τ ω (x, j)
/-- 用toLexA定义 depAux_8。 -/ def depAux_8 (u : ℤ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.InrD.submatId x.1) then ∑ k ∈ Finset.range (top K τ (G.InrD.submatId x.1) - x.2 + 1),
      u ^ (top K τ (G.InrD.submatId x.1) - x.2 - k) * v (zGtSub K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
/-- 为类型推断提供 DepMatrixCarrier 实例。 -/ instance : IntMetricSpaceMulActionDepClass (DepMatrixCarrier K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
/-- 为类型推断提供 toLexA 实例。 -/ instance : IntMetricSpaceMulActionDepClass (toLexA K dep) := ⟨Sum.elim IntMetricSpaceMulActionDepClass.int fun _ => true⟩
/-- 给出 dep11 的逐点定义。 -/ def dep11 (z : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.InrD.submatId β)
/-- 给出 depAux_21 的逐点定义。 -/ def depAux_21 (y : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) fun β => y (G.InrD.submatId β)
/-- 给出 matrixDep_3 的逐点定义。 -/ def matrixDep_3 (z : ι → K.C → ℤ) : (mat2 dep × K.C → ℤ) → mat2 dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) fun β => z (G.InrD.submatId β)
/-- 给出 matrixDep_4 的逐点定义。 -/ def matrixDep_4 (z : ι → K.C → ℤ) : mat2 dep → mat2 dep × K.C → A.psIdl := G.rkE dep (fun l => K.val (z l)) (K.mvPIffEval (mat2 dep))
/-- 将 I₀、I 等组织成一组数据。 -/ structure DepSmDep where
  I₀ : Finset MAI
  I : Finset MAI
  I' : Finset MAI
  Z : toLexA K dep × K.C → sm16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → sgEquiv
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set MAI)
  dependsOnInr : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set MAI)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set MAI)) ∧ ∀ l, DifferentiableIcc I₀ (h l)
  hElimGt : LocMes Z (K.filterAux_4 (logLeRk2 K dep τ)) 0
  depFilter : LocMes (Z ∘ Prod.map (algMap K dep τ) id) (K.filterAux_4 (logLeRk2 K dep τ ∘ algMap K dep τ)) 0
  inlDep : K.ssrMvP (Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) y₀ (K.erA 60) 100 1
  depAux_9 : K.ssrMvP Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) y₀ (K.erA 60) 100 1
  toPDet : K.SmSmH2 yp ∧ K.ssrMvP Z (K.mvPIffEval _) (depAux_5 K dep τ) yp (K.erA 60) 100 1
  depMatrix : ∀ ω, K.ssrMvP (Z ∘ Prod.map (algMap K dep τ) id) (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (Θ ω) (K.erA 60) 100 1
  depAux_16 : ∀ ω, K.ssrMvP Z (K.mvPIffEval _) (depAux_19 K dep τ ω) (Θ ω) (K.erA 60) 100 1
  exMatDiagonal : U 0 = y₀ ∧ (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧ ∀ l ≤ K.j₀, K.SubmodCond_8 (K.Q ^ 43) (U l) ∧
    radius (U l).negShift ≤ √2 ^ l * valLtOne K.S (aevalEqCoeff K dep τ) 0 + 2 ^ l * (2 * K.erA 60)
variable {K dep τ}
/-- 以 R.Z ∘ Prod.map (algMap K dep τ) id 定义此量。 -/ def DepSmDep.F (R : DepSmDep K dep τ) : mat2 dep × K.C → sm16 := R.Z ∘ Prod.map (algMap K dep τ) id
/-- 用A.natNeEval2定义 mvPEqEval。 -/
def DepSmDep.mvPEqEval (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
/-- 用A.natNeEval2定义 sub19。 -/
def DepSmDep.sub19 (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω)))
/-- 将 le、pos 等组织成一组数据。 -/ structure ValH (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realAux_2
  step : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ top K τ (G.InrD.submatId β) → SgSm (X := A.X q) R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (updateTopUpdate (updateTop (zGtSub K dep τ β (i + 1)) (zGtSub K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
  merge : ∀ l < K.j₀, A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
/-- 要求以 K.S.η 为上界。 -/ def DepSmDep.RampProfiles (R : DepSmDep K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
/-- 记录与乘方有关的约束。 -/ def DepSmDep.DepLamCond (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SgSm R.Z (R.mvPEqEval q m) (updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depAux_150
section Laws
variable (K : RealDep A n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCond : ι → ℕ) (Λ : A.X q) (F : mat2 dep × K.C → sm16)
/-- 限制 |(z l I : ℝ)| 的上界。 -/ def ExpLogCond (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ PrimrecConstCond l * Real.exp (K.logBd (PrimrecConstCond l * Real.log (q : ℕ)) I))
/-- 用存在条件刻画与对数有关的性质。 -/ def ExpLogCond_2 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.logBd (PrimrecConstCond l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ PrimrecConstCond l
/-- 限制 Real.log (q : ℕ) * dist Λ L2Pt.o 的上界。 -/ def LogDistCond : Prop := Real.log (q : ℕ) * dist Λ L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
/-- 限制 -A.logAux_2 q Λ y 的上界。 -/
def LamMatrixCond_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmodSubmodCondCond y → 0 ≤ e → K.S.NatDegreeBddDegreeCond_2 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logAux_2 q Λ y ≤ K.erA 10 * K.J * radius y.negShift + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erA 40 * K.J
/-- 要求以 Real.log (q : ℕ) * (A.natNeEval2 q).b y Λ 为上界。 -/
def DepMatrixCond_5 (wittVec4 : mat2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt wittVec4 (G.wt dep s t) - K.erA 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b y Λ
/-- 要求存在满足对数条件的 h。 -/ def SubgroupEquivLogCond : Prop := ∀ z, ExpLogCond_2 K q PrimrecConstCond z →
  ∃ h : sgEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erA 10 * K.J ∧ saMvP (submodAux_21 h F) (eNNRealId (matrixDep_3 K dep z) F) K.π
/-- 规定对数所需满足的全称条件。 -/ def MatrixDepCond (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.erA 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.negShift + K.erA 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.natNeEval2 q).b v Λ + K.J * cPair v.negShift x.negShift - K.erA 10 * K.J * radius v.negShift ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b v p
end Laws
/-- 将 q、Λ 等组织成一组数据。 -/ structure DepPrimesMatrixDepData (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : mat2 dep × K.C → sm16
  wittVec4 : mat2 dep → ℝ
  PrimrecConstCond : ι → ℕ
  mv : (ι → K.C → ℤ) → sgEquiv
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  intE : (A.natNeEval2 q).intE Λ = 0
  hElimGt : LocMes F (K.filterAux_4 wittVec4) 0
  size : ∀ α, K.CardAbs α.2 (wittVec4 α) ∧ K.realAux_2 ≤ wittVec4 α
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCond l * Real.log (q : ℕ) ∧ PrimrecConstCond l * Real.log (q : ℕ) ≤ 2 * K.J
  exFilter : mv 0 = 1
  submodMatrixDep : ∀ z, ExpLogCond K q PrimrecConstCond 2 z → saMvP (submodAux_21 (mv z) F) (eNNRealId (matrixDep_3 K dep z) F) K.π
  evalBd : LogDistCond K q Λ
  top : LamMatrixCond_2 K q Λ F
  mvP4 : DepMatrixCond_5 K q Λ F wittVec4
  small : SubgroupEquivLogCond K q PrimrecConstCond Λ F
/-- 用P定义 matrixDep_5。 -/ abbrev matrixDep_5 (K : RealDep A n) (dep : ι → ℕ) := ∀ P : A.PrA, FilterPrimesPrimes A n P (mat2 dep × K.C) → (A.rkBd P).M.Sub Unit
/-- 给出 specialisesElim 的逐点定义。 -/ def specialisesElim (K : RealDep A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (b : ℝ) : matrixDep_5 K dep :=
  fun P E => (K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
/-- 规定 ((A.rkBd P).act.hom h).app Unit (U P E) 的等价表达式。 -/
def SubgroupEquivLocCond {K : RealDep A n} {dep : ι → ℕ} (U : matrixDep_5 K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, LocU (fun ω α => E α ω) →
  ∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.rkBd P).act.hom h).app Unit (U P E) = U P E
namespace DepPrimesMatrixDepData
variable {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
/-- 引入条件 ExpLogCond K a.q a.PrimrecConstCond 1 z。 -/ abbrev IntLog (z : ι → K.C → ℤ) : Prop := ExpLogCond K a.q a.PrimrecConstCond 1 z
/-- 要求存在 p 使 (A.natNeEval2 a.q).intE p = 0。 -/
def IntegralEqLogCond_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.natNeEval2 a.q).intE p = 0 ∧ MatrixDepCond K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntLog z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.erA 10 * K.J
/-- 要求 a.IntLog x.y 等条件。 -/ def SrLam (x : G.DepTight dep (ι → K.C → ℤ)) : Prop := a.IntLog x.y ∧ DepCond_2 x.s x.t
/-- 以 A.poly2 a.q (a.mv z • a.Λ) T 定义此量。 -/ def matDep2 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.poly2 a.q (a.mv z • a.Λ) T
/-- 要求 A.SubBotBotCases T 等条件。 -/ def submodAux_47 (T : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.SubBotBotCases T ∧ -A.idlEqP T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcard (c * K.μ) fun P =>
    ∀ E, ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.polyE P T) (U P E) ≤ ϱ
/-- 将 x、subMemL 等组织成一组数据。 -/ structure DepSubMembershipFinDepData where
  x : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  subMemL : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFinGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SmSmH2 (x s t) ∧ K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (x s t) (K.erA 60) 100 1 ∧
    A.D (x s t) ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius (x s t).negShift ≤ K.Q * K.lam ∧
    A.logAux_2 a.q a.Λ (x s t) ≤ 2 * K.erA 9 * K.lam * K.J
  subA : ∀ s t b, b * K.sig ≤ subMemL s t b ∧ subMemL s t b ≤ b * K.sig + 2 * K.erA 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ ((x s t).step (subMemL s t b))
variable {a}
/-- 用A.cardPos2定义 val。 -/ def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.cardPos2 (a.mv x.y) ((V.x x.s x.t).step (V.subMemL x.s x.t x.β))
/-- 用specialisesElim定义 valBd2。 -/
def DepSubMembershipFinDepData.valBd2 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : matrixDep_5 K dep := specialisesElim K x.y x.s x.t (V.subMemL x.s x.t x.β)
end DepPrimesMatrixDepData
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M20597
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 将 low、mid 等组织成一组数据。 -/ structure LowMidMonoBotData {A : SmMask} {n : ℕ} (K : RealDep A n) : Prop where
  low : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 200 → K.S.SmH y
  mid : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 10 → K.SubmodSubmodCondCond y
  submodCond_6 : ∀ y, K.SubmodSubmodCondCond y → K.S.SmH y
  mono : ∀ c c' y, K.SubmodCond_8 c y → c ≤ c' → K.SubmodCond_8 c' y
  mv : ∀ (g : sgEquiv) y, A.IsFinGenerated y → A.D (g • y) = A.D y ∧ radius (g • y).negShift = radius y.negShift ∧ (∀ c, K.SubmodCond_8 c y → K.SubmodCond_8 c (g • y)) ∧
    (K.SmSmH2 y → K.SmSmH2 (g • y)) ∧ (K.SubmodSubmodCondCond y → K.SubmodSubmodCondCond (g • y))
  box : ∀ c c' y y', K.SubmodCond_8 c y → K.SubmodCond_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmodCond_8 (c + c' + 1) (APF.RMA.box y y')
  smul : ∀ (N : ℕ) c y, K.SubmodCond_8 c y → K.SubmodCond_8 (N * c) ((N : ℝ≥0) • y)
  cardGt2 : ∀ y, K.SmSmH2 y → K.SubmodCond_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmodCond_8 c y → A.SubBotBotCases (y.step l) ∧ -A.idlEqP (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.SubBotBotCases T → -A.idlEqP T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmodCond_8 1 x →
    K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) ∧ K.SubmodSubmodCondCond (APF.RMA.box x ((N : ℝ≥0) • L2F.ofLatEl T))
  zero : K.SubmodCond_8 0 0
/-- 要求满足 LowMidMonoBotData K。 -/ def ArithCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → LowMidMonoBotData K
/-- 将 mono、carry 等组织成一组数据。 -/
structure MonoSubgroupEquivLocBotData {A : SmMask} {n : ℕ} (K : RealDep A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) : Prop where
  mono : ∀ a y e e' i i' c c', K.ssrMvP Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.ssrMvP Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) φ (w' : σ → 𝒜' → A.psIdl) (g : sgEquiv) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z') (i' * K.π) → TopBotCond φ w w' → K.ssrMvP Z w a y e (i + i') c → K.ssrMvP Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.psIdl) (g : sgEquiv) a y e i c, (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z) K.π →
    (∀ v, ψ (φ v) = v) → TopBotCond ψ w w' → K.ssrMvP Z w a y e (i + 1) c → K.ssrMvP Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.ssrMvP Z w (a + b) (APF.RMA.box y y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.ssrMvP Z w a y e i c → K.ssrMvP Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt2 : ∀ a y e i, K.SmSmH2 y → K.ssrMvP Z w a y e i 1 → K.ssrMvP Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, MatrixCond_2 P w) → K.ssrMvP Z w 0 0 0 i 0
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl) (a : σ × Fin n → ℝ≥0) y e i m, SmLiftH top bot →
    (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
    (K.ssrMvP Z (matrixAux_31 top bot c w) a y e i m ↔ K.ssrMvP Z w a y e i m)
  levelAux : ∀ a y e i c, K.ssrMvP Z w a y e i c → K.S.NatDegreeBddDegreeCond_2 Z y e (i * K.π) (c * K.μ)
/-- 要求满足 MonoSubgroupEquivLocBotData K Z w。 -/
def ArithCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl), MonoSubgroupEquivLocBotData K Z w
/-- 将 frame、comp 等组织成一组数据。 -/
structure FrameInjectiveIntBotData {A : SmMask} {n : ℕ} (K : RealDep A n) (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] : Prop where
  frame : ∀ P, MatrixCond_2 P (K.mvPIffEval σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ), Function.Injective f →
    (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → TopBotCond (fun v => v ∘ Prod.map f id) (K.mvPIffEval τ) (K.mvPIffEval σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → IntMetricSpaceMulActionDepClass.int α = IntMetricSpaceMulActionDepClass.int γ →
    TopBotCond (powNeZero (updateTop α γ u)) (K.mvPIffEval σ) (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.psIdl)) (K.mvPIffEval σ))
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
    (∀ v, topBot_2 top bot (-c) (topBot_2 top bot c v) = v) ∧ ValFinty (topBot_2 top bot c) ∧
    ((∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) → ∀ e : B → A.psIdl,
      TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ)) (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)))
/-- 规定矩阵所需满足的全称条件。 -/
def DepMatrixDepCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ], FrameInjectiveIntBotData K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), matrixDep_4 K dep 0 = K.mvPIffEval (mat2 dep) ∧
    matrixDep_3 K dep 0 = id ∧ (∀ v, matrixDep_3 K dep (-z) (matrixDep_3 K dep z v) = v) ∧ TopBotCond (matrixDep_3 K dep z) (matrixDep_4 K dep z') (matrixDep_4 K dep (z' + z)) ∧
    (∀ P, MatrixCond_2 P (matrixDep_4 K dep z)) ∧ matrixDep_4 K dep z =
      matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) (fun β => K.val (z (G.InrD.submatId β))) (K.mvPIffEval (mat2 dep))
/-- 要求满足 K.ssrMvP Z (K.mvPIffEval σ) a y e i c。 -/
def SubmodLocCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ)
  (Z : σ × K.C → sm16) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.ssrMvP (Z ∘ Prod.map f id) (K.mvPIffEval τ) b y e i c → K.ssrMvP Z (K.mvPIffEval σ) a y e i c
/-- 规定K.ssrMvP所需满足的全称条件。 -/
def DepCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep × K.C → sm16)
  (z z' : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = z' (G.InrD.submatId β)) →
  K.ssrMvP F (matrixDep_4 K dep z) (ξ • G.wt dep s t) y e i m → K.ssrMvP F (matrixDep_4 K dep z') (ξ • G.wt dep s t) y e i m
/-- 用存在条件刻画与指数函数有关的性质。 -/
def SubmodCardCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ), LocMes Z z 0 →
    (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.FamA Z (i * K.π) ∧ K.S.FamA Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → sm16) (z : σ → ℝ), LocMes Z (K.filterAux_4 z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.realAux_2 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.FamA Z (i * K.π)) ∧ (∀ (α γ : σ) (u : ℤ), α ≠ γ → |(u : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) →
      ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (powNeZero (updateTop α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + 2 * K.x * K.r + K.realAux_2) ≤ Real.exp (z (top β))) →
      ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (topBot_2 top bot c) Z) (K.π / 4)
/-- 规定半径所需满足的全称条件。 -/
def FamDistCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.FamA Z ((10 : ℕ) * K.π) →
  K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - valLtOne K.S a b| ≤ e + e' + 1 ∧
  |cPair y.negShift y'.negShift - singleLe K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne K.S b 0 + e' * (valLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.negShift - valLtOne K.S a 0| ≤ e ∧ |y.mom1| ≤ e ∧ valLtOne K.S a a = 0
/-- 要求 SgSm Z pt id 0 0 等条件。 -/
def PrimesLocCond : Prop := ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {σ : Type} [Fintype σ] (Z : σ → sm16)
  (pt : X), (∀ α, Loc (Z α)) → SgSm Z pt id 0 0 ∧ (∀ φ p δ p' δ', SgSm Z pt φ p δ → p ≤ p' → δ ≤ δ' → SgSm Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SgSm Z pt φ p δ → SgSm Z pt φ' p' δ' → SgSm Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : X), SgSm Z pt φ p δ → SgSm Z pt' φ p (δ + 2 * dist pt pt')
/-- 要求存在 y 使 K.SmSmH2 y。 -/
def StdSubmodCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  LocMes Z (K.filterAux_4 z) 0 → (∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SmSmH2 y ∧ K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 ∧ A.D y ≤ K.affHt z a + K.erA 60 * K.lam * K.J
/-- 要求存在满足和式条件的 C。 -/
def SubmodSubgroupEquivCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w w' : σ → 𝒜 → A.psIdl) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → sgEquiv)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.SmSmH2 y → K.ssrMvP Z w a y (K.erA 60) 100 1 → (∀ P, MatrixCond_2 P w') →
  (∀ v, saMvP (submodAux_21 (g v) Z) (eNNRealId (φ v) Z) K.π ∧ TopBotCond (φ v) w (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w')) →
  ∃ C : A.MvPBall K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.psIdl, varLocalHeight s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.ssrMvP Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.rHBd s)
      (K.k * (2 * K.erA 60)) 99 2
/-- 规定对数所需满足的全称条件。 -/
def StdLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z (K.filterAux_4 z) 0 → (∀ δ, K.realAux_2 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  IntMetricSpaceMulActionDepClass.int α = IntMetricSpaceMulActionDepClass.int γ → z γ + 2 * K.realAux_2 ≤ z α → K.SmSmH2 y → K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 →
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.EvalGtNcard K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.realAux_2 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    SgSm (X := A.X P.1) Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y)) (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.erA 59)
/-- 要求存在满足平方根条件的 h。 -/
def SubmodSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), LocMes Z z 0 → K.ssrMvP Z w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : sgEquiv) (Z' : 𝒜 → sm16), LocMes (Sum.elim Z Z') (Sum.elim z z) 0 ∧
    K.ssrMvP (Sum.elim Z Z') (inlInr_4 w w) (inlInr_5 a a) (APF.RMA.box y (h • y)) (2 * e + 1) i (2 * c + 1) ∧
    valLtOne K.S (inlInr_5 a a) 0 = √2 * valLtOne K.S a 0
/-- 要求存在 U 使 U 0 = y。 -/
def BlockCopies : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 15 * 2 ^ K.r →
  K.ssrMvP Z w a y (K.erA 60) 100 1 → ∃ (U : ℕ → A.M.F) (h : ℕ → sgEquiv), U 0 = y ∧ (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧
    ∀ l ≤ K.j₀, K.SubmodCond_8 (K.Q ^ 43) (U l) ∧ radius (U l).negShift ≤ √2 ^ l * valLtOne K.S a 0 + 2 ^ l * (2 * K.erA 60)
/-- 限制 k * A.poly2 q p T 的上界。 -/ def PrimesSubCond_2 : Prop := ∀ {A : SmMask} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), PrimesSubgroupEquivPolyData A C → 1 ≤ R → k ≤ R → A.IsFinGenerated x → BinFm.IntStep x R → A.SubBotBotCases T → (A.natNeEval2 q).intE Λ = 0 →
  (A.natNeEval2 q).intE p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.negShift + δ) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b x Λ + J * cPair x.negShift x.negShift - δ * J * radius x.negShift ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b x p →
  -A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X → A.logAux_2 q Λ x ≤ Y → k * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
/-- 限制 A.B.boundCondPrimesLog q S K 的上界。 -/
def PrimesSubgroupEquivCond : Prop := ∀ {A : SmMask} (C J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : sgEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), PrimesSubgroupEquivPolyData A C → A.SubBotBotCases S → A.SubBotBotCases K → (A.natNeEval2 q).intE p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 → (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.poly2 q p T ≤ J * cPair (L2F.ofLatEl T).negShift x.negShift + toFunFinsupp) →
  (∀ T, A.poly2 q Λ T + J * cPair (L2F.ofLatEl T).negShift x.negShift - eL ≤ A.poly2 q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.boundCondPrimesLog q S K ≤ J * c * RLat.rel S K - A.poly2 q (g • Λ) S - A.poly2 q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M84837
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.RealDep.LamLowDepData
open APF
variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h
/-- 证明 (100 : ℝ) ≤ K.Q。 -/ theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
/-- 证明 (1 : ℝ) ≤ K.Q。 -/ theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
/-- 证明 (0 : ℝ) < K.Q。 -/ theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
/-- 证明 (n : ℝ) ≤ K.Q。 -/ theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
/-- 证明 (0 : ℝ) < (K.Q : ℝ) ^ i。 -/ theorem powBd2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
/-- 证明 (1 : ℝ) ≤ (K.Q : ℝ) ^ i。 -/ theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
/-- 证明 (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j。 -/ theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j := pow_le_pow_right₀ h.leTransOnePosLe_2 hij
/-- 逐步推得 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j。 -/ theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i := mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powBd2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
/-- 证明 100 * K.Q ^ i ≤ K.Q ^ j。 -/ theorem powBoundAux_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by exact_mod_cast h.powLeF hij
/-- 证明 1 ≤ K.Q ^ i。 -/ theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
/-- 逐步推得 1 ≤ K.J。 -/ theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.hJBound
/-- 证明 K.J 为正。 -/ theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
/-- 逐步推得 1 ≤ K.lam。 -/ theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBd15
/-- 证明 K.lam 为正。 -/ theorem lamStrictBd : 0 < K.lam := one_pos.trans_le h.lamBound_3
/-- 给出 100 * (x / (K.Q : ℝ) ^ j) 的上界。 -/ theorem powBoundAux_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd2 j) (h.powBd2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
/-- 求出 (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) 的等价表达式。 -/
theorem powEq_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powBd2 a).ne'
  have h₂ := (h.powBd2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
/-- 由定义直接得到 K.erA i = K.lam / (K.Q : ℝ) ^ i。 -/ theorem lamEq_4 (i : ℕ) : K.erA i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
/-- 改写后证明 K.erA 0 = K.lam。 -/ theorem lamEq_3 : K.erA 0 = K.lam := by rw [lamEq_4, pow_zero, div_one]
/-- 证明 K.erA i 为正。 -/ theorem valPos4 (i : ℕ) : 0 < K.erA i := div_pos h.lamStrictBd (h.powBd2 i)
/-- 证明 K.erA j ≤ K.erA i。 -/ theorem powLeLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.erA j ≤ K.erA i :=
  div_le_div_of_nonneg_left h.lamStrictBd.le (h.powBd2 i) (h.relLe hij)
/-- 证明 100 * K.erA j ≤ K.erA i。 -/ theorem mulBoundAux_6 {i j : ℕ} (hij : i < j) : 100 * K.erA j ≤ K.erA i := h.powBoundAux_20 h.lamStrictBd.le hij
/-- 证明 (K.Q : ℝ) ^ a * K.erA j = K.erA i。 -/ theorem powEq_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.erA j = K.erA i := h.powEq_15 _ e
/-- 化简后得到 K.Q * K.erA (i + 1) = K.erA i。 -/ theorem addEq_58 (i : ℕ) : K.Q * K.erA (i + 1) = K.erA i := by simpa using h.powEq_4 (a := 1) (i := i) rfl
omit h in
/-- 化简后得到 K.erA i * K.erA j = K.erA (i + j) * K.lam。 -/ theorem mulEqLam (i j : ℕ) : K.erA i * K.erA j = K.erA (i + j) * K.lam := by
  simp only [lamEq_4, pow_add]
  ring
/-- 证明 1 ≤ K.erA i。 -/ theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.erA i :=
  le_trans ((one_le_div (h.powBd2 60)).2 h.powBd15) (h.powLeLeOneInvPosLe hi)
/-- 证明 K.L 为正。 -/ theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powBd2 13)
/-- 证明 (K.Q : ℝ) ^ 13 * K.L = K.J。 -/ theorem powEq_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powBd2 13).ne'
omit h in
/-- 化简后得到 K.L * K.erA i = K.erA (i + 13) * K.J。 -/ theorem mulEqAdd_2 (i : ℕ) : K.L * K.erA i = K.erA (i + 13) * K.J := by
  simp only [lamEq_4, RealDep.L, pow_add]
  ring
/-- 逐步推得 K.S.algIndepEqZero ≤ 1。 -/ theorem oneBound_26 : K.S.algIndepEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 逐步推得 K.S.η ≤ 1。 -/ theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
/-- 证明 K.D₀ 为正。 -/ theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
/-- 逐步推得 K.S.lamBinEntropy_2 ≤ K.μ。 -/
theorem leMulOfOneLeLeftMulLeMulOfNonnegLe : K.S.lamBinEntropy_2 ≤ K.μ := (le_mul_of_one_le_left h.lamBinEntropy_2.1 (h.oneLeLam 20)).trans h.lamBinEntropy_2.2.1
/-- 逐步推得 K.μ 非负。 -/ theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.leMulOfOneLeLeftMulLeMulOfNonnegLe
/-- 逐步推得 (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ。 -/ theorem powLeMul_9 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.valuePos_12.le (h.lamBound_3.trans h.low.2.2.2)) (h.powBd2 20).le).trans
    h.lamBinEntropy_2.2.2
/-- 逐步推得 (K.Q : ℝ) ^ 20 * K.J ≤ K.μ。 -/ theorem powBoundAux_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd2 20).le).trans h.powLeMul_9).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
/-- 逐步推得 1 ≤ K.μ。 -/ theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans h.powBoundAux_83
/-- 证明 x < K.S.card。 -/ theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.logBd
/-- 逐步推得 1 ≤ K.ρ。 -/ theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
omit h in
/-- 证明 K.sig ^ 2 = K.S.κ。 -/ theorem sigEq_2 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.hValueNonneg_3
/-- 用多项式估计证明 57 / 100 * K.lam ≤ K.sig 等条件。 -/ theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBd
  obtain ⟨h₁, h₂⟩ := h.zilberHeights
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
/-- 用线性估计证明 K.sig 为正。 -/ theorem sigPosAux : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBd]) h.lamLeSig.1
/-- 逐步推得 n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2。 -/ theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul h.addBoundPowPosLe h.zilberHeights.2 K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
/-- 逐步推得 K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) 等条件。 -/
theorem mulBoundAux_13 : K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) ∧ (⌈K.erA 4⌉₊ : ℝ) ≤ 2 * K.erA 4 ∧ 0 < ⌈K.erA 4⌉₊ ∧ ⌈K.erA 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valPos4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valPos4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLeLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamEq_3).trans h.low.2.2.2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.RealDep.LamLowDepData
end
end

section -- P.M35317
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.G (InrD mat2)
/-- 将 low、mid 等组织成一组数据。 -/ structure LowMidMonoBotData {A : SmMask} {n : ℕ} (K : RealDep A n) : Prop where
  low : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 200 → K.S.SmH y
  mid : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 10 → K.SubmodSubmodCondCond y
  submodCond_6 : ∀ y, K.SubmodSubmodCondCond y → K.S.SmH y
  mono : ∀ c c' y, K.SubmodCond_8 c y → c ≤ c' → K.SubmodCond_8 c' y
  mv : ∀ (g : sgEquiv) y, A.IsFinGenerated y → A.D (g • y) = A.D y ∧ radius (g • y).negShift = radius y.negShift ∧ (∀ c, K.SubmodCond_8 c y → K.SubmodCond_8 c (g • y)) ∧
    (K.SmSmH2 y → K.SmSmH2 (g • y)) ∧ (K.SubmodSubmodCondCond y → K.SubmodSubmodCondCond (g • y))
  box : ∀ c c' y y', K.SubmodCond_8 c y → K.SubmodCond_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmodCond_8 (c + c' + 1) (APF.RMA.box y y')
  smul : ∀ (N : ℕ) c y, K.SubmodCond_8 c y → K.SubmodCond_8 (N * c) ((N : ℝ≥0) • y)
  cardGt2 : ∀ y, K.SmSmH2 y → K.SubmodCond_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmodCond_8 c y → A.SubBotBotCases (y.step l) ∧ -A.idlEqP (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.SubBotBotCases T → -A.idlEqP T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmodCond_8 1 x →
    K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) ∧ K.SubmodSubmodCondCond (APF.RMA.box x ((N : ℝ≥0) • L2F.ofLatEl T))
  zero : K.SubmodCond_8 0 0
/-- 要求满足 LowMidMonoBotData K。 -/ def ArithCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → LowMidMonoBotData K
/-- 将 mono、carry 等组织成一组数据。 -/
structure MonoSubgroupEquivLocBotData {A : SmMask} {n : ℕ} (K : RealDep A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) : Prop where
  mono : ∀ a y e e' i i' c c', K.ssrMvP Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.ssrMvP Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) φ (w' : σ → 𝒜' → A.psIdl) (g : sgEquiv) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z') (i' * K.π) → TopBotCond φ w w' → K.ssrMvP Z w a y e (i + i') c → K.ssrMvP Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.psIdl) (g : sgEquiv) a y e i c, (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z) K.π →
    (∀ v, ψ (φ v) = v) → TopBotCond ψ w w' → K.ssrMvP Z w a y e (i + 1) c → K.ssrMvP Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.ssrMvP Z w (a + b) (APF.RMA.box y y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.ssrMvP Z w a y e i c → K.ssrMvP Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt2 : ∀ a y e i, K.SmSmH2 y → K.ssrMvP Z w a y e i 1 → K.ssrMvP Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, MatrixCond_2 P w) → K.ssrMvP Z w 0 0 0 i 0
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl) (a : σ × Fin n → ℝ≥0) y e i m, SmLiftH top bot →
    (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
    (K.ssrMvP Z (matrixAux_31 top bot c w) a y e i m ↔ K.ssrMvP Z w a y e i m)
  levelAux : ∀ a y e i c, K.ssrMvP Z w a y e i c → K.S.NatDegreeBddDegreeCond_2 Z y e (i * K.π) (c * K.μ)
/-- 要求满足 MonoSubgroupEquivLocBotData K Z w。 -/
def ArithCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl), MonoSubgroupEquivLocBotData K Z w
/-- 将 frame、comp 等组织成一组数据。 -/
structure FrameInjectiveIntBotData {A : SmMask} {n : ℕ} (K : RealDep A n) (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] : Prop where
  frame : ∀ P, MatrixCond_2 P (K.mvPIffEval σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ), Function.Injective f →
    (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → TopBotCond (fun v => v ∘ Prod.map f id) (K.mvPIffEval τ) (K.mvPIffEval σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → IntMetricSpaceMulActionDepClass.int γ = true →
    TopBotCond (updateTopUpdate (updateTop α γ u)) (K.mvPIffEval σ) (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.psIdl)) (K.mvPIffEval σ))
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
    (∀ v, topBot_2 top bot (-c) (topBot_2 top bot c v) = v) ∧ ValFinty (topBot_2 top bot c) ∧
    ((∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) → ∀ e : B → A.psIdl,
      TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ)) (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)))
/-- 规定矩阵所需满足的全称条件。 -/
def DepMatrixDepCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ], FrameInjectiveIntBotData K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), matrixDep_4 K dep 0 = K.mvPIffEval (mat2 dep) ∧
    matrixDep_3 K dep 0 = id ∧ (∀ v, matrixDep_3 K dep (-z) (matrixDep_3 K dep z v) = v) ∧ TopBotCond (matrixDep_3 K dep z) (matrixDep_4 K dep z') (matrixDep_4 K dep (z' + z)) ∧
    (∀ P, MatrixCond_2 P (matrixDep_4 K dep z)) ∧ matrixDep_4 K dep z =
      matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) (fun β => K.val (z (G.InrD.submatId β))) (K.mvPIffEval (mat2 dep))
/-- 要求满足 K.ssrMvP Z (K.mvPIffEval σ) a y e i c。 -/
def SubmodLocCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ)
  (Z : σ × K.C → sm16) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.ssrMvP (Z ∘ Prod.map f id) (K.mvPIffEval τ) b y e i c → K.ssrMvP Z (K.mvPIffEval σ) a y e i c
/-- 规定K.ssrMvP所需满足的全称条件。 -/
def DepCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep × K.C → sm16)
  (z z' : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = z' (G.InrD.submatId β)) →
  K.ssrMvP F (matrixDep_4 K dep z) (ξ • G.wt dep s t) y e i m → K.ssrMvP F (matrixDep_4 K dep z') (ξ • G.wt dep s t) y e i m
/-- 用存在条件刻画与指数函数有关的性质。 -/
def SubmodCardCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ), LocMes Z z 0 →
    (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.FamA Z (i * K.π) ∧ K.S.FamA Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → sm16) (z : σ → ℝ), LocMes Z (K.filterAux_4 z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.realAux_2 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.FamA Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.realAux_2 ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) →
      ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (updateTopUpdate (updateTop α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot → (∀ β, K.realAux_2 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.realAux_2) ≤ Real.exp (z (top β) - K.exMvPEval I)) →
      ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (topBot_2 top bot c) Z) (K.π / 4)
/-- 规定半径所需满足的全称条件。 -/
def FamDistCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.FamA Z ((10 : ℕ) * K.π) →
  K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - valLtOne K.S a b| ≤ e + e' + 1 ∧
  |cPair y.negShift y'.negShift - singleLe K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne K.S b 0 + e' * (valLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.negShift - valLtOne K.S a 0| ≤ e ∧ |y.mom1| ≤ e ∧ valLtOne K.S a a = 0
/-- 要求 SgSm Z pt id 0 0 等条件。 -/
def PrimesLocCond : Prop := ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {σ : Type} [Fintype σ] (Z : σ → sm16)
  (pt : X), (∀ α, Loc (Z α)) → SgSm Z pt id 0 0 ∧ (∀ φ p δ p' δ', SgSm Z pt φ p δ → p ≤ p' → δ ≤ δ' → SgSm Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SgSm Z pt φ p δ → SgSm Z pt φ' p' δ' → SgSm Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : X), SgSm Z pt φ p δ → SgSm Z pt' φ p (δ + 2 * dist pt pt')
/-- 要求存在 y 使 K.SmSmH2 y。 -/
def StdSubmodCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  LocMes Z (K.filterAux_4 z) 0 → (∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SmSmH2 y ∧ K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 ∧ A.D y ≤ K.affHt z a + K.erA 60 * K.lam * K.J
/-- 要求存在满足和式条件的 C。 -/
def SubmodSubgroupEquivCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w w' : σ → 𝒜 → A.psIdl) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → sgEquiv)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.SmSmH2 y → K.ssrMvP Z w a y (K.erA 60) 100 1 → (∀ P, MatrixCond_2 P w') →
  (∀ v, saMvP (submodAux_21 (g v) Z) (eNNRealId (φ v) Z) K.π ∧ TopBotCond (φ v) w (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w')) →
  ∃ C : A.MvPBall K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.psIdl, varLocalHeight s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.ssrMvP Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.rHBd s)
      (K.k * (2 * K.erA 60)) 99 2
/-- 规定对数所需满足的全称条件。 -/
def StdLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z (K.filterAux_4 z) 0 → (∀ δ, K.realAux_2 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  IntMetricSpaceMulActionDepClass.int γ = true → z γ + 2 * K.realAux_2 ≤ z α → K.SmSmH2 y → K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 →
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.EvalGtNcard K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.realAux_2 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    SgSm (X := A.X P.1) Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y)) (updateTopUpdate (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.erA 59)
/-- 要求存在 h 使 DifferentiableIcc I₀ h。 -/
def SubmodSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → sm16) (Z : 𝒜 → sm16) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset MAI)
  (w : σ → 𝒮 ⊕ 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), LocMes (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set MAI)) → (∀ α, DependsOn (Z α) (I : Set MAI)) →
  (∀ P, MatrixCond_2 P fun α => w α ∘ Sum.inr) → K.ssrMvP (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : sgEquiv) (Z' : 𝒜 → sm16) (I' : Finset MAI), DifferentiableIcc I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set MAI)) ∧ (∀ P, MatrixCond_2 P fun α => inlElim w α ∘ Sum.inr) ∧
    LocMes (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.ssrMvP (Sum.elim Z₀ (Sum.elim Z Z')) (inlElim w) (inlInr_5 a a) (APF.RMA.box y (h • y)) (2 * e + 1) i (2 * c + 1) ∧
    valLtOne K.S (inlInr_5 a a) 0 = √2 * valLtOne K.S a 0
/-- 要求存在满足半径条件的 U。 -/
def BlockCopies : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ]
  (Z : σ × K.C → sm16) (z : σ → ℝ) (I₀ I : Finset MAI) (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z (K.filterAux_4 z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set MAI)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set MAI)) → K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → sgEquiv), (∀ l, DifferentiableIcc I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧
    ∀ l ≤ K.j₀, K.SubmodCond_8 (K.Q ^ 43) (U l) ∧ radius (U l).negShift ≤ √2 ^ l * valLtOne K.S a 0 + 2 ^ l * (2 * K.erA 60)
/-- 限制 k * A.poly2 q p T 的上界。 -/ def PrimesSubCond_2 : Prop := ∀ {A : SmMask} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), PrimesSubgroupEquivPolyData A C → 1 ≤ R → k ≤ R → A.IsFinGenerated x → BinFm.IntStep x R → A.SubBotBotCases T → (A.natNeEval2 q).intE Λ = 0 →
  (A.natNeEval2 q).intE p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.negShift + δ) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b x Λ + J * cPair x.negShift x.negShift - δ * J * radius x.negShift ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b x p →
  -A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X → A.logAux_2 q Λ x ≤ Y → k * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
/-- 限制 A.B.boundCondPrimesLog q S K 的上界。 -/
def PrimesSubgroupEquivCond : Prop := ∀ {A : SmMask} (C J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : sgEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), PrimesSubgroupEquivPolyData A C → A.SubBotBotCases S → A.SubBotBotCases K → (A.natNeEval2 q).intE p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 → (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.poly2 q p T ≤ J * cPair (L2F.ofLatEl T).negShift x.negShift + toFunFinsupp) →
  (∀ T, A.poly2 q Λ T + J * cPair (L2F.ofLatEl T).negShift x.negShift - eL ≤ A.poly2 q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.boundCondPrimesLog q S K ≤ J * c * RLat.rel S K - A.poly2 q (g • Λ) S - A.poly2 q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M83752
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 将 ringHomMembership_2、top_mem 等组织成一组数据。 -/ structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  top_mem : ∀ l, rangeInc K τ l ≤ top K τ l ∧ K.r₀ ≤ top K τ l ∧ top K τ l ≤ K.Q ^ 13 + 1 ∧ (3 * K.x ≤ rangeInc K τ l * K.L → top K τ l = rangeInc K τ l)
  inlInjEqEq : ∀ β β' i i', i ≤ top K τ (G.InrD.submatId β) → i' ≤ top K τ (G.InrD.submatId β') → zGtSub K dep τ β i = zGtSub K dep τ β' i' → β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zGtSub K dep τ β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, (x.2 : ℕ) < top K τ (G.InrD.submatId x.1) → zGtSub K dep τ x.1 (top K τ (G.InrD.submatId x.1) - x.2) = .inl x
  hDepEqInl_3 : ∀ β i (x : DepMatrixCarrier K dep), i ≤ top K τ (G.InrD.submatId β) → zGtSub K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.InrD.submatId β)
  hDepEqAdd : ∀ β i, i ≤ top K τ (G.InrD.submatId β) → logLeRk2 K dep τ (zGtSub K dep τ β i) = K.realAux_5 + i * K.L
  hDepEq_2 : ∀ β i j, i ≤ top K τ (G.InrD.submatId β) → depAux_5 K dep τ (zGtSub K dep τ β i, j) = dep3 (G.InrD.matDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (top K τ (G.InrD.submatId β)) j
  lamBound_6 : ∀ (β : InrD dep) i, SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i)
  kind : (∀ β i, i < top K τ (G.InrD.submatId β) → IntMetricSpaceMulActionDepClass.int (zGtSub K dep τ β i) = true) ∧
    ∀ α, IntMetricSpaceMulActionDepClass.int (algMap K dep τ α) = IntMetricSpaceMulActionDepClass.int α
  injectiveAux_2 : Function.Injective (algMap K dep τ)
  hDepEq : ∀ ω, (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧ ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0
  card : Fintype.card (toLexA K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (mat2 dep) ≤ K.Q ^ 15
  size : ∀ x, K.CardAbs (IntMetricSpaceMulActionDepClass.int x) (logLeRk2 K dep τ x) ∧ K.realAux_2 ≤ logLeRk2 K dep τ x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depAux_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polyMvP K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
/-- 将 hDepEqFinrankEq、hDepEqInl_2 等组织成一组数据。 -/ structure DepFinrankEqInlDepData : Prop where
  hDepEqFinrankEq : ∀ z v, dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id = matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id)
  hDepEqInl_2 : ∀ y v x c, depAux_21 K dep y v (.inl x, c) = v (.inl x, c)
  hDepEq_4 : ∀ u y v, (∀ l I, I ≠ ∅ → y l I = 0) → updateTopUpdate (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
    matrixDep_3 K dep (fun l I => y l I * u ^ top K τ l) (updateTopUpdate (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id)
  hDepEq_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ top K τ (G.InrD.submatId β) * v (.inr (β, false))
/-- 将 topE、all 等组织成一组数据。 -/ structure DepLamAllDepData : Prop where
  topE : valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hDepLeLam : ∀ ω, valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  realAux_19 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  depAux_13 : ∀ (N : ℕ) (s t : InrD dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end
/-- 要求满足 RangeInclusionDepDepData K dep τ。 -/
def DepCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → RangeInclusionDepDepData K dep τ
/-- 要求满足 DepFinrankEqInlDepData K dep τ。 -/
def DepCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepFinrankEqInlDepData K dep τ
/-- 要求满足 DepLamAllDepData K dep τ。 -/
def DepCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepLamAllDepData K dep τ
/-- 用存在条件刻画与像集有关的性质。 -/ def DepCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexA K dep × Fin n → ℝ≥0,
    (∀ α j, a (algMap K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (algMap K dep τ) → a x = 0) ∧
    valLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affHt (logLeRk2 K dep τ ∘ algMap K dep τ) (G.wt dep s t) - 2 * K.erA 10 * K.lam * K.J) ≤
      ℓ * singleLe K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
/-- 要求 (DepSmDep K dep τ) 的非空性。 -/
def DepStdCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → Nonempty (DepSmDep K dep τ)
/-- 要求 logNorm (u ^ G) = G * logNorm u 等条件。 -/ def NormFinrankDepCond {A : SmMask} {n : ℕ} (K : RealDep A n) (q : Nat.Primes) (M : A.psIdl) : Prop :=
  ∀ (u : A.psIdl) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - K.S.real18) ≤ normFinrankPadicValInt q (u ^ G)
/-- 要求存在 q 使 ValH R q m。 -/ def DepStdCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), ValH R q m ∧ NormFinrankDepCond K q M ∧ ∀ ω ∈ rkBd7, R.RampProfiles q ω
/-- 规定素数所需满足的全称条件。 -/ def DepPrimesCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (q : Nat.Primes) (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : InrD dep) (i : ℕ), i + 1 ≤ top K τ (G.InrD.submatId β) →
    SgSm Z pt (updateTopUpdate (updateTop (zGtSub K dep τ β (i + 1)) (zGtSub K dep τ β i) u)) p δ) →
  SgSm Z pt (updateTopUpdate (depAux_8 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
/-- 要求 R.DepLamCond q m 等条件。 -/
def DepPrimesCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → R.DepLamCond q m ∧
  (∀ g : sgEquiv, saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.erA 60)) ∧ LogDistCond K q (R.mvPEqEval q m)
/-- 规定素数所需满足的全称条件。 -/ def DepPrimesCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (g : sgEquiv),
  saMvP (submodAux_21 g R.Z) (eNNRealId (updateTopUpdate (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
  K.S.ZModCondSubmodCond R.I₀ R.I R.F g (10 * K.π) 1
/-- 规定对数所需满足的全称条件。 -/
def ExplicitInequalitiesCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤ K.erA 11 * K.J * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
/-- 规定素数所需满足的全称条件。 -/ def DepPrimesCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
  K.S.SubgroupEquivBoxPminData R.I (fun y => -A.logAux_2 q (R.mvPEqEval q m) y) (fun l : Fin K.j₀ => R.h l) (K.erA 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.erA 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
/-- 要求满足 LamMatrixCond_2 K q (R.mvPEqEval q m) R.F。 -/
def DepPrimesCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → LamMatrixCond_2 K q (R.mvPEqEval q m) R.F
/-- 规定矩阵所需满足的全称条件。 -/ def DepPrimesCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → DepMatrixCond_5 K q (R.mvPEqEval q m) R.F (logLeRk2 K dep τ ∘ algMap K dep τ)
/-- 规定素数所需满足的全称条件。 -/ def DepPrimesCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → SubgroupEquivLogCond K q (fun l => m * rangeInc K τ l) (R.mvPEqEval q m) R.F
/-- 规定矩阵所需满足的全称条件。 -/ def DepPrimesCond_6 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.RampProfiles q ω →
  MatrixDepCond K q (R.mvPEqEval q m) R.F ω (R.sub19 q m ω)
/-- 要求以 K.erA 10 * K.J 为上界。 -/
def DepPrimesCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : sgEquiv),
  (∀ l, ω l ≠ τ l ∨ top K τ l ≠ rangeInc K τ l → z l = 0) →
  saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ K.erA 10 * K.J
/-- 用存在条件刻画与对数有关的性质。 -/
def DepPrimesCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → (∀ l, τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → sgEquiv, mv 0 = 1 ∧
  ∀ z, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z → (∀ l, top K τ l ≠ rangeInc K τ l → z l = 0) ∧
    saMvP (submodAux_21 (mv z) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π ∧ saMvP (submodAux_21 (mv z) R.F) (eNNRealId (matrixDep_3 K dep z) R.F) K.π
/-- 要求存在 a 使 NormFinrankDepCond K a.q M。 -/
def DepStdCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤ K.Q → M ≠ 0 → logNorm M ≤ K.Q * K.J →
  ∃ a : DepPrimesMatrixDepData K dep τ, NormFinrankDepCond K a.q M ∧ ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralEqLogCond_2 ω
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M15258
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA Arithmetic.E
open APF.ResGeo (pairV smSz)
/-- 证明 ResGeo.DetBy E (smSz I)。 -/ theorem smSz2 {Γ : Type} {E : MSS → Γ} {I : Finset MAI} (h : DependsOn E (I : Set MAI)) : ResGeo.DetBy E (smSz I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
/-- 逐点验证 moveVar g E = E。 -/
theorem DifferentiableIcc.zId2 {Γ : Type} {E : MSS → Γ} {I : Finset MAI} {g : sgEquiv} (k : DifferentiableIcc I g) (h : DependsOn E (I : Set MAI)) :
    moveVar g E = E := funext fun ω => smSz2 h _ _ (congrFun k ω)
/-- 证明 DifferentiableIcc I' g。 -/
theorem DifferentiableIcc.mono {I I' : Finset MAI} {g : sgEquiv} (k : DifferentiableIcc I g) (h : I' ⊆ I) : DifferentiableIcc I' g :=
  k.zId2 ((ResGeo.ExpDep.dependsSz I').mono (Finset.coe_subset.2 h))
/-- 逐步推得 DifferentiableIcc I (g * h)。 -/
theorem DifferentiableIcc.mul {I : Finset MAI} {g h : sgEquiv} (k : DifferentiableIcc I g) (k' : DifferentiableIcc I h) : DifferentiableIcc I (g * h) :=
  (congrArg (moveVar g) k').trans k
/-- 逐点验证 DifferentiableIcc I g⁻¹。 -/ theorem DifferentiableIcc.fderivE {I : Finset MAI} {g : sgEquiv} (k : DifferentiableIcc I g) : DifferentiableIcc I g⁻¹ :=
  (congrArg (moveVar g⁻¹) k).symm.trans (funext fun ω => congrArg (smSz I) (g.1.symm_apply_apply ω))
/-- 逐点验证条件 SubmodSubgroupEquivCond_10。 -/ theorem depInd : SubmodSubgroupEquivCond_10 := by
  intro Γ E I K K' g hI hK dep elimNeZero ind
  have derivationAddSubmonoid := ResGeo.ExpDep.dependsSz I
  have keep : DifferentiableIcc I g := ResGeo.Renaming.zId2 (ResGeo.EquivPermH.renaming elimNeZero).1 hI.symm derivationAddSubmonoid
  have exMatFull : Indep (moveVar g E) (smSz I) := keep ▸ ind.locA g
  have both : DependsOn (pairV (moveVar g E) (smSz I)) ((I ∪ K' : Finset MAI) : Set MAI) := fun _ _ e =>
    Prod.ext (elimNeZero.dependsOn4 hI dep e) (derivationAddSubmonoid fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
  have mat15 := ResGeo.indepA (ResGeo.ExpDep.dependsSz K) both
    (Finset.disjoint_union_right.2 ⟨(hI.mono_right Finset.subset_union_left).symm, hK.symm⟩)
  refine ⟨keep, (mat15.elimA exMatFull).2.mono (fun _ _ e => e) fun _ _ e => funext fun n => ?_⟩
  rcases Finset.mem_union.1 n.2 with h | h
  exacts [congrFun (congrArg Prod.snd e) ⟨n, h⟩, congrFun (congrArg Prod.fst e) ⟨n, h⟩]
/-- 逐点验证条件 NeZeroSubmodCond_13。 -/ theorem existsDisjointRenaming : NeZeroSubmodCond_13 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithVar, -⟩ := arithmeticElimInr
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointAux_23 dist12
  obtain ⟨⟨J, hJA⟩, -⟩ := dist12.1
  obtain ⟨g, K, hK, hex⟩ := ResGeo.exDisjoint (J \ I') (I ∪ I')
  have hEval4 := (ResGeo.EquivPermH.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submodAux_21 g V = V := funext fun α => ResGeo.Renaming.zId2 hEval4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithVar q V E₀ p dist12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MAI)) : Set MAI) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJA
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterEq := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterEq
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterEq))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MAI)) : Set MAI) := ResGeo.EquivPermH.dependsOn4 hex hJdImpl hJ'
  refine ⟨fun α => moveVar g (E₀ α), J ∩ I' ∪ K, submoduleZMod_124, ?_, fun α ω ω' e => congrFun (hDepPos_3 e) α⟩
  rw [Finset.disjoint_left] at hK disjointAux_23 ⊢
  intro x hxI hx
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointAux_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
/-- 求出 radius (W.actFil g z).negShift 的等价表达式。 -/ private theorem isoEqEq3 {K : Type} [Field K] (W : GsGeo K) (g : sgEquiv) (z : W.M.F) :
    radius (W.actFil g z).negShift = radius z.negShift := by
  have e : (W.actFil g z).negShift = W.actFil g z.negShift := by rw [L2F.negShift, W.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (W.isoAux2 g).dist_eq z.negShift 0, W.exFilter]
/-- 给出 dist z (W.actFil g z) 的上界。 -/ private theorem distLeMul_52 {K : Type} [Field K] (W : GsGeo K) (g : sgEquiv) (z : W.M.F) :
    dist z (W.actFil g z) ≤ 2 * radius z.negShift := by
  have e : dist z (W.actFil g z) = dist z.negShift (W.actFil g z.negShift) := by
    rw [← L2F.dist17 z (W.actFil g z) (-z.mom1)]
    rfl
  have e0 : dist 0 (W.actFil g z.negShift) = radius z.negShift := by
    rw [← W.exFilter g, (W.isoAux2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.negShift (W.actFil g z.negShift) ≤ dist z.negShift 0 + dist 0 (W.actFil g z.negShift) := dist_triangle _ _ _
    _ = 2 * radius z.negShift := by rw [e0, two_mul]; rfl
/-- 求出 radius (A.reduceFil P y).negShift 的等价表达式。 -/ private theorem resEq_32 {A : SmMask} (P : A.PrA) (y : A.M.F) :
    radius (A.reduceFil P y).negShift = radius y.negShift := by
  change radius ((A.reduceFil P y).shift (-(A.reduceFil P y).mom1)) = radius (y.shift (-y.mom1))
  rw [SmMask.resE2, ← SmMask.res9, SmMask.res3]
/-- 逐点验证条件 HeightTransferCond_56。 -/ theorem levelFree : HeightTransferCond_56 := by
  intro algMapGt A n S 𝒜 _ _ F I₀ I g y e p m m' levelAux free
  refine (algMapGt S).mono ((algMapGt S).and levelAux free) le_rfl fun P _ ⟨hx, E, hE, Γ, V, hV, fix⟩ => ?_
  obtain ⟨x, hfix, hd⟩ := hx E hE
  have hr : A.reduceFil P (g • y) = g • A.reduceFil P y := SmMask.res5 P g y
  have hd' : dist (g • A.reduceFil P y) (g • x) ≤ e := by rwa [dist_smul]
  refine ⟨Γ, V, g • x, hV, fun h k e => ?_, fun h _ _ => ?_, hr ▸ hd'⟩
  · have := hfix (g⁻¹ * h * g) fun α =>
      (congrArg (moveVar g⁻¹) (fix h k e α)).trans (funext fun ω => congrArg (E α) (g.1.symm_apply_apply ω))
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · have hz : dist (g • A.reduceFil P y) (h • g • A.reduceFil P y) ≤ _ := distLeMul_52 (A.rkBd P) h (g • A.reduceFil P y)
    have hc : radius (g • A.reduceFil P y).negShift = radius y.negShift := (isoEqEq3 (A.rkBd P) g (A.reduceFil P y)).trans (resEq_32 P y)
    have h₁ := dist_triangle4 (g • x) (g • A.reduceFil P y) (h • g • A.reduceFil P y) (h • g • x)
    have h₂ : dist (h • g • A.reduceFil P y) (h • g • x) ≤ e := by rwa [dist_smul]
    rw [dist_comm] at hd'
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M19753
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 由 A 推出 ModelCondCond_3。 -/
theorem boxSums (sumsA : LogLog) (triangleAux : SubBelowCond) (step : SupportMonomStepCond) (extension : SupportMonomDerivationCond)
    (invariant : PrimesSubgroupEquivCond_3) (lipschitz : PrimesIntegralEqCond_5) (indicator : PrimesSubCond_6) (triangleAux_4 : PrimesIntegralEqCond_4)
    (fromColsBound : PrimesSubCond_3) (logPos : PrimesIntegralEqCond_3) (mvPEqLam : PrimesMatrixCond_6) (cross : PrimesSupportMonomCond_2)
    (triangleAux_3 : PrimesSubCond_4) (triangle : PrimesSubCond_12) (index : PrimesSubCond_5)
    (cardAux_4 : InjectiveSupportMonomCond) (height : LogFinrankLogCond) (reduction : PrimesBelowCond) (mvP4 : LogCond_7)
    (triangleAux_2 : PrimesLogCond_5) (level : PrimesStepCond) : ModelCondCond_3 := fun A =>
  { nonneg := by norm_num
    box := ⟨sumsA A, triangleAux A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, triangleAux_4 A, fromColsBound A, logPos A, mvPEqLam A, cross A⟩
    len := ⟨triangleAux_3 A, triangle A, index A⟩
    evalEqMap := ⟨cardAux_4 A, @height A, @reduction A, @mvP4 A, @triangleAux_2 A, @level A⟩ }
end Arithmetic.AllDegreesForm.ColumnAxioms
end
