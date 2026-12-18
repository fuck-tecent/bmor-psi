import Conjectures.Goldbach.AlreadSlopeTwo.FibreDistances
import Conjectures.Goldbach.AlreadSlopeTwo.HeightTransfer
import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates2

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

/-! 在加法、乘法和乘方下逐次放宽界，把各项常数纳入以二为底的幂塔。 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 通过整本原元作限制标量，以判别式控制坐标和特征多项式的大小。 -/

section -- P.M55115
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard BddDegA
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
/-- 根据条件分段定义 cardIffValEq。 -/ def BddDegA.cardIffValEq {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 := if (q.2 : ℕ) + 1 = o q.1 then 1 else 0
namespace LiftData
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
/-- 将 arithmeticAllDegreesFormLe、lam 等组织成一组数据。 -/ structure FieldEqSubmatrixCond : Prop where
  arithmeticAllDegreesFormLe : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.algIndepEqZero ≤ 1 ∧ 2 * L.U ^ 13 < L.S.pmin
  powLeAdd : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) ≤ L.J
  lamBinEntropy_2 : (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 40 * L.S.ratFuncSubmodule * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  arithmeticOrder : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 0 ≤ L.S.real18 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.binBd p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ logFinrank_2 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  elimA3 : FinSupportMonomMvPolyData A L.S.c₀ ∧ logFinrank_5 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧ A.dim * L.μ₁ < 𝒬.card
/-- 以 (L.S.lam : ℝ) ^ 2 * L.J / L.U 定义此量。 -/ def logA : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
/-- 记录与和有关的约束。 -/ def CosDist (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (cardIffValEq o) (L.S.κ * D + c * L.logA) c
/-- 将 card、facBd 等组织成一组数据。 -/ structure ParTest (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  facBd : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  logLeRk : c + 10 ≤ L.U
/-- 用存在条件刻画与指数函数有关的性质。 -/ def NullH {B : Type} [Fintype B] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (top bot : B → σ) (Y : ℝ) (g : ℤ → sgEquiv) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submodAux_21 (g N) Z) (eNNRealId φ Z) L.π ∧ TopBotCond φ w (matrixAux_31 top bot (fun _ => N) w)
/-- 要求存在 g 使 L.NullH Z w top bot Y g。 -/ def MatAlg {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, LocMes Z z 0 → ∃ g, L.NullH Z w top bot Y g
/-- 规定积所需满足的全称条件。 -/ def BddDegreeCond_8 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n, L.CosDist (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end LiftData
namespace BddDegA
/-- 要求 Function.Injective (Sum.elim top bot) 等条件。 -/ def InjectiveElimCond {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
/-- 给出 univFilter_9 的逐点定义。 -/ def univFilter_9 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ := (Finset.univ.filter fun β => o (top β) ≠ 0).card
/-- 以 fun α l => u α * w α l 定义此量。 -/ def submodEqCard {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R := fun α l => u α * w α l
/-- 以 z - ℓ * I.card 定义此量。 -/ def smE {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
/-- 将 r、card 等组织成一组数据。 -/ structure ValEqElimCond (F : Type) [Field F] [NumberField F] (n : ℕ) where
  r : ℕ
  card : 2 ^ r ≤ 8 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  x : ℝ
  one : mon ∅ = 1
  flat : ∀ I, RedBaseCond n (mon I)
  le : (∀ I, varLocalHeight (mon I) ≤ x) ∧ 3 * x ≤ logFinrank_4 n F
  hCEq : ∀ (y : 𝓞 F) (z : ℝ), RedBaseCond n y → varLocalHeight y ≤ z → 2 * x ≤ z → ∃ c : Finset (Fin r) → ℤ,
    y = ∑ I, (c I : 𝓞 F) * mon I ∧ (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + logFinrank_5 F - x)
/-- 要求 (ValEqElimCond F n) 的非空性。 -/ def NumFieldCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → Nonempty (ValEqElimCond F n)
/-- 要求存在 y' 使 A.FamInter L.ρ D y'。 -/
def SubmodSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.psIdl) (w' : σ → 𝒜' → A.psIdl)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : sgEquiv) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.IsFinGenerated y → A.D y ≤ k * D →
  L.S.SmBd Z w (k • a) y (k * e) (90 * L.π) m → L.S.FamA Z L.π → (∀ α, Loc (Z α)) → saMvP (submodAux_21 g (eNNRealId φ Z)) Z' L.π →
  TopBotCond φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U → ∃ y', A.FamInter L.ρ D y' ∧ L.S.SmBd Z' w' a y' (e + L.ε / 2) (100 * L.π) m
/-- 规定矩阵所需满足的全称条件。 -/
def BaseLiftCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl),
  ((∀ P, MatrixCond_2 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ), L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f → (∀ q, q.1 ∉ Set.range f → a q = 0) → L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl), Function.Injective f →
      z' ∘ f = z → (∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) → L.Lift z' w' a D c
/-- 规定和所需满足的全称条件。 -/
def BddDeg : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' → L.SrLam (Sum.elim z z') (inlInr_5 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (inlInr_4 w w') (inlInr_5 a a') (D + D') (c + c' + 1)
/-- 规定对数所需满足的全称条件。 -/
def ElimLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z z') (arithmeticAllDegreesForm_4 j) D c → (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithmeticAllDegreesForm_4 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l)) (arithmeticAllDegreesForm_4 j)
    (D + L.κ₁ * Real.log u) (c + 1)
/-- 规定指数函数所需满足的全称条件。 -/
def CardCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.SrLam z a D c → Fintype.card σ' ≤ L.U → (∀ α β, natDeg w α (k β) = 0) →
  (Matrix.of fun β β' => natDeg w' β (k β')).det ≠ 0 → logNorm (Matrix.of fun β β' => natDeg w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c → L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
/-- 要求满足 L.Lift z (fun _ => w) a D (c + 1)。 -/
def ElimLogCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.psIdl)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) → L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)
/-- 将 gram、evalEqMap 等组织成一组数据。 -/
structure TopBotFinrankBoundBotData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.psIdl → (A.rkBd P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → cPair (z s) (z 0) = valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ
  evalEqMap : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1), IsUnit (Q : WittVectorSubfieldCarrier P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) →
    ∑ v, valLtOne S (cardIffValEq o) 0 * (valLtOne S (cardIffValEq o) 0 - dist (u v) (z (N v * Q))) - univFilter_9 top o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1), IsUnit (Q : WittVectorSubfieldCarrier P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) → (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => c v • z (N v * Q)) (onePointSubfield_2 t))
      ((∑ v, c v) • z s) ≤ √(2 * (univFilter_9 top o * S.κ))
/-- 规定矩阵所需满足的全称条件。 -/ def TopBotCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ B : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (top bot : B → σ) (o : σ → ℕ), P ∈ S.W →
  MatrixCond_2 P w → LocU (fun ω α => E α ω) → InjectiveElimCond top bot o → (∀ α, o α ≤ n) →
  TopBotFinrankBoundBotData S P w E top bot o fun t => S.mvPEqEval (matrixAux_31 top bot (fun _ => t) w) (cardIffValEq o) P E
/-- 规定和式所需满足的全称条件。 -/ def RankInjOnCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ] [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → valLtOne S (cardIffValEq o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (cardIffValEq (n := n) o q : ℝ) ≤ (∑ α, o α : ℕ) ∧
  (∀ α l, subMemL (fun j : Fin n => cardIffValEq o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → singleLe S (fun q => cardIffValEq o q) (fun q => cardIffValEq o' q) = (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), InjectiveElimCond top bot o →
    (∀ β, SubMem (fun j : Fin n => cardIffValEq o (top β, j)) fun j => cardIffValEq o (bot β, j)) ∧
    ∑ β, (eNNRealLeMetric n S.κ (fun j => cardIffValEq o (top β, j)) - eNNRealLeMetric n S.κ fun j => cardIffValEq o (bot β, j)) = univFilter_9 top o * S.κ
/-- 要求 MatrixCond_2 P (g * Matrix.of w) 等条件。 -/
def MatrixMatrixCondCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.psIdl), P ∈ S.W → MatrixCond_2 P w →
  LocU (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  MatrixCond_2 P (g * Matrix.of w) ∧ S.mvPEqEval (g * Matrix.of w) (cardIffValEq o) P E = S.mvPEqEval w (cardIffValEq o) P E
/-- 规定维特向量所需满足的全称条件。 -/ def SubmodIsUnitCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W → (∀ α, o α ≤ n) →
  (∀ u : σ → A.psIdl, (∀ α, IsUnit (P.2 (u α))) →
    (S.MatrixCondZModCond P Z (submodEqCard u w) (cardIffValEq o) y e p ↔ S.MatrixCondZModCond P Z w (cardIffValEq o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : WittVectorSubfieldCarrier P.1) →
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (cardIffValEq o) y e p →
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => γ) (fun _ => α) (fun _ => v) (submodEqCard (Function.update 1 γ M) w))
      (cardIffValEq (o ∘ Equiv.swap α γ)) y e p
/-- 用存在条件刻画与指数函数有关的性质。 -/
def TopBotCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, natDeg w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) → L.MatAlg (Sum.elim z z') (inlInr_4 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
/-- 要求存在满足乘方条件的 C。 -/
def SubmodTopCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F) (g : Fin (L.U ^ 13) → sgEquiv) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → InjectiveElimCond top bot o → A.FamInter L.ρ L.top y → L.S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w) (cardIffValEq o) (g v • y) (c * L.ε)
      (95 * L.π)) → ∃ C : A.MvPBall (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.psIdl, varLocalHeight s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) → A.FamInter (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.rHBd s) ∧
      L.S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • cardIffValEq o) (C.rHBd s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
/-- 要求存在 q 使 2 * L.U ^ 13 < (q : ℕ)。 -/
def SubmodTopCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (y y' : A.M.F) (g : ℤ → sgEquiv)
  (t : ι → ℤ) (s : A.psIdl) (Y : ℝ) (c : ℕ), LocMes Z z 0 → L.ParTest z o 0 0 → c ≤ L.U → InjectiveElimCond top bot o → A.FamInter L.ρ L.top y →
  L.S.SmBd Z w (cardIffValEq o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.NullH Z w top bot Y g → Y ≤ 2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| * (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.FamInter L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → radius y'.negShift ≤ L.U * L.S.lam → s ≠ 0 → varLocalHeight s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.psIdl) ∧ ∀ m : ℕ, 0 < m →
    (A.natNeEval2 q).b y' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * (cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤ m * (5 * (L.U * L.ε))
/-- 限制 A.D h 的上界。 -/
def PrimesSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F) (u : ι → A.M.F) (g : ι → sgEquiv)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) (u i) + G → radius y.negShift = r → (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ → (A.natNeEval2 q).b y' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
/-- 规定乘方所需满足的全称条件。 -/
def TopBotCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (s : A.psIdl) (Y D : ℝ) (c : ℕ), L.ParTest z o D c → InjectiveElimCond top bot o →
  L.MatAlg z w top bot Y → varLocalHeight s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) → L.CosDist z w o D c →
  L.CosDist z (matrixAux_31 top bot (fun _ => s) w) o D (c + 1)
/-- 规定乘方所需满足的全称条件。 -/
def BddDegreeCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.ParTest z o D (c - 5) → o γ + 1 = o α →
  L.MatAlg z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J → L.CosDist z w o D c →
  L.CosDist z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)
/-- 规定有限类型的基数所需满足的全称条件。 -/
def MatrixCondCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, MatrixCond_2 P w) → L.CosDist z w 0 0 0) ∧ (L.CosDist z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.CosDist z w o D' c') ∧ L.CosDist z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.psIdl, (∀ α, o α ≤ n) → g.det ≠ 0 → logNorm g.det ≤ L.J → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.CosDist z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f → (∀ α, α ∉ Set.range f → o α = 0) → L.CosDist z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.psIdl), Function.Injective f →
      (∀ α v, natDeg w α v = natDeg w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.CosDist (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ) (w' : σ' → 𝒜' → A.psIdl) o' D' c',
      L.SrLam (Sum.elim z z') (cardIffValEq (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logA) (c + c') →
      L.CosDist z' w' o' D' c' → L.CosDist (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D') (c + c' + 2))
/-- 用存在条件刻画与指数函数有关的性质。 -/
def BaseCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → L.Base (3 * L.x) → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (α : σ) (δ : A.psIdl) (Y D : ℝ) (c : ℕ), L.ParTest z o D c → Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → varLocalHeight δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧ ∀ β, natDeg w β F = if α = β then N * δ else 0) →
  L.CosDist z w o D c → L.CosDist z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
/-- 规定对数所需满足的全称条件。 -/
def LiftSingleCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1) (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c → (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z)) (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
/-- 要求满足 L.BddDegreeCond_8 z (6 * n * (p + 1) ^ n)。 -/
def CardMembershipBaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ (p : ℕ) (z : ℝ), 2 ≤ L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') → L.BddDegreeCond_8 z (6 * n * (p + 1) ^ n)
/-- 将 size、count 等组织成一组数据。 -/
structure SignVec {A : SmMask} {n : ℕ} (L : LiftData A n) {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 8 * T ≤ L.J
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.BddDegreeCond_8 (L.J - (G.ℓ + 4 * L.x) * i) c₀
/-- 规定基数所需满足的全称条件。 -/
def CardSubmodEqCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n → L.CosDist (fun I : {I // I ⊆ S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ} (Φ : NumFieldMatrixUnitHouseData s m ℓ H T)
/-- 用秩定义 NumFieldFinrankCond_17。 -/ abbrev NumFieldFinrankCond_17 : Type := {I : CardCarrier_2 m r // Φ.cut ≤ Φ.rank I}
/-- 以 ∑ I', Φ.g I.1 I' * phaseAux s I'.1 J 定义此量。 -/
def matrixAux_292 (I : NumFieldFinrankCond_17 Φ) (J : Finset (Fin r)) : 𝓞 F := ∑ I', Φ.g I.1 I' * phaseAux s I'.1 J
/-- 以 m - I.1.1.card 定义此量。 -/ def cardFlag (I : NumFieldFinrankCond_17 Φ) : ℕ := m - I.1.1.card
/-- 用和式定义 cardFlagFlag。 -/ def cardFlagFlag (z : Finset (Fin r) → ℝ) : ℝ := ∑ I : NumFieldFinrankCond_17 Φ, (cardFlag Φ I : ℝ) * z I.1.1
end Flag
/-- 规定乘方所需满足的全称条件。 -/
def SubmodEqPhaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ (j : ℕ) (hj : j < n), L.CosDist (smE L.J (G.ℓ + 4 * L.x))
    (Sum.elim (fun _ : Unit => phaseAux G.s ∅) (matrixAux_292 (G.flag j hj))) (Sum.elim (fun _ => j + 1) (cardFlag (G.flag j hj)))
    ((j + 1) * L.J + cardFlagFlag (G.flag j hj) (smE L.J (G.ℓ + 4 * L.x))) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
/-- 规定有限类型的基数所需满足的全称条件。 -/
def CardCond_58 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ (j : ℕ) (hj : j < n) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z : C → ℝ) (o c : ℕ) (D : ℝ),
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → (∀ b, L.x ≤ z b) → o ≤ n → |D| ≤ n * L.J → c ≤ 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n →
  L.CosDist (Sum.elim (smE L.J (G.ℓ + 4 * L.x)) z) (inlInr_4 (matrixAux_292 (G.flag j hj)) fun _ : Unit => ω)
    (Sum.elim (cardFlag (G.flag j hj)) fun _ => o) (D + cardFlagFlag (G.flag j hj) (smE L.J (G.ℓ + 4 * L.x))) c →
  L.CosDist z (fun _ : Unit => ω) (fun _ => o) D (c + 10 * n * (G.r + 1) ^ n)
/-- 用存在条件刻画与有限类型的基数有关的性质。 -/
def CardCond_17 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z : C → ℝ) (z₀ : ℝ), (∃ b, ω b = 1) → (∀ b, RedBaseCond n (ω b)) →
  (∀ b, L.x ≤ z b ∧ z b + varLocalHeight (ω b) ≤ z₀) → 2 ^ G.r + Fintype.card C + 2 ≤ L.N → 4 * z₀ ≤ L.J → ∀ j ≤ n,
  L.CosDist z (fun _ : Unit => ω) (fun _ => j) (j * (z₀ + T)) (j * (35 * n * (c₀ + 1) * (G.r + 1) ^ n))
end BddDegA
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M07516
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (DepCond_2)
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 规定SubgroupEquivLocCond所需满足的全称条件。 -/
def DepSpecialisesElimCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ),
  (∀ z (s t : InrD dep → ℝ≥0) b, SubgroupEquivLocCond (specialisesElim K z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 K dep) (x : sm6 α), (∀ i, SubgroupEquivLocCond (U i)) → SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
/-- 要求以 A.D y 为上界。 -/ def DepMatrixCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt a.wittVec4 (G.wt dep s t) - 3 * K.erA 9 * K.lam * K.J) ≤ A.D y
/-- 要求存在 l 使 b ≤ l。 -/ def DepMatrixCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (w : mat2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) w x (K.erA 60) 100 1 →
  radius x.negShift ≤ K.Q * K.lam → A.logAux_2 a.q a.Λ x ≤ 2 * K.erA 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.erA 4 ∧ -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ (x.step l)
/-- 要求 a.DepSubMembershipFinDepData 的非空性。 -/
def DepStdCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → Nonempty a.DepSubMembershipFinDepData
/-- 规定矩阵所需满足的全称条件。 -/ def DepCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCond_2 s t → K.ssrMvP a.F (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submodAux_47 (y.step l) (specialisesElim K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
/-- 规定矩阵所需满足的全称条件。 -/ def DepSubCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 K dep) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c →
  (ϱ ≤ real38 → c ≤ c' → a.submodAux_47 T U real38 c') ∧ (a.submodAux_47 T' U' real38 c' → c + c' ≤ K.Q ^ 9 →
    a.submodAux_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submodAux_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
/-- 规定矩阵所需满足的全称条件。 -/ def DepSubCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α),
    x.ForAllA (fun i => a.submodAux_47 (f i) (U i) ϱ c) → saMvP2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (saMvP2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c → a.submodAux_47 T' U real38 c' → c + c' ≤ K.Q ^ 9 →
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60)
/-- 规定矩阵所需满足的全称条件。 -/
def DepSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π →
    a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SrLam x → a.submodAux_47 (V.val x) (V.valBd2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submodAux_47 (V.val x) (specialisesElim K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
/-- 要求 A.SubBotBotCases (x.eval V.val) 等条件。 -/
def DepForAllDataCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : sm6 (G.DepTight dep (ι → K.C → ℤ)), x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.SubBotBotCases (x.eval V.val) ∧ -A.idlEqP (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.NatDegreeBddDegreeCond_2 a.F ((N : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
/-- 限制 A.poly2 a.q p (x.eval V.val) 的上界。 -/
def DepIntegralEqCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : sm6 (G.DepTight dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.natNeEval2 a.q).intE p = 0 → MatrixDepCond K a.q a.Λ a.F ω p → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.poly2 a.q p (x.eval V.val) ≤ K.J * cPair (L2F.ofLatEl (x.eval V.val)).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift + K.erA 3 * K.J
/-- 要求存在 x' 使 dist (V.x 0 t) x' ≤ K.erA 10。 -/
def DepDist : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : InrD dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.erA 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0
section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
/-- 要求 a.matDep2 z (x.eval V.val) ≤ K.erA 2 * K.J。 -/
def DepForAllDataCond_4 : Prop := ∀ z (x : sm6 (G.DepTight dep (ι → K.C → ℤ))), a.IntLog z → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q → a.matDep2 z (x.eval V.val) ≤ K.erA 2 * K.J
/-- 规定积所需满足的全称条件。 -/ def DepCond_12 : Prop := ∀ z (x : G.DepTight dep (ι → K.C → ℤ)), a.IntLog z → a.SrLam x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond x.y) → -(K.erA 2 * K.J) ≤ a.matDep2 z (V.val x)
/-- 要求以 3 * K.erA 2 * K.J 为上界。 -/
def DepSigCond : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.psIdl) (G : ℕ) (g b : ℝ) (s : InrD dep → ℝ≥0), a.IntLog z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → logNorm (u ^ G) = G * logNorm u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if Arithmetic.G.InrD.submatId β = l then 1 else 0) → A.B.indepCondNorm a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.erA 2 * K.J
/-- 规定下确界所需满足的全称条件。 -/
def DepForAllDataCond_3 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : sm6 (G.DepTight dep (ι → K.C → ℤ))), a.IntLog z → a.IntegralEqLogCond_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllA a.SrLam → x'.ForAllA a.SrLam → saMvP2 x + saMvP2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ ≤ x'.eval V.val →
  A.B.boundCondPrimesLog a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) -
    a.matDep2 z (x.eval V.val) - a.matDep2 0 (x'.eval V.val) + K.erA 2 * K.J
/-- 要求存在 P 使 P.1 ≠ a.q。 -/
def DepForAllDataCond_2 : Prop := ∀ (𝒲 : List (sm6 (G.DepTight dep (ι → K.C → ℤ)))) (M : A.psIdl), (∀ x ∈ 𝒲, x.ForAllA a.SrLam) → (𝒲.map saMvP2).sum ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∀ M' : A.psIdl, M' ≠ 0 → varLocalHeight M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : FilterPrimesPrimes A n P (mat2 dep × K.C), LocU (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RLat.val (x.eval V.val) -
      RLat.val (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E)| ≤ saMvP2 x * (6 / (K.Q : ℝ) ^ 4)
end
/-- 要求满足 DepForAllDataCond_4 V。 -/
def DepCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_4 V
/-- 要求满足 DepCond_12 V。 -/ def DepDepCondCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCond_12 V
/-- 要求满足 DepSigCond V。 -/ def ToBlocksCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCond V
/-- 要求满足 DepForAllDataCond_3 V。 -/
def Liouville : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_3 V
/-- 要求满足 DepForAllDataCond_2 V。 -/ def NumRk : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_2 V
/-- 要求 DepTauDep K T.dep T.τ 等条件。 -/ def OrderReductionHypothesesDepCond : Prop := ∀ {A : SmMask} (T : FinRules) (K : RealDep A T.n) (s : PPM.UFRep) (m : ℕ),
  E.AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ equivFin2 : List T.V, equivFin2.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ equivFin2) ∧ ∀ x ∈ E.AtomRulesTh.unifEqRoot T s, x.ForAllA fun i => i.y.1 ∈ equivFin2
/-- 将 ne、le 等组织成一组数据。 -/
structure DepAdmDepData {A : SmMask} {T : FinRules} {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl)
    (e : T.V → T.ι → ℕ) (m₀ : A.psIdl) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ varLocalHeight m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.PrimrecConstCond l
  adm : ∀ v, a.IntLog (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)
  val : ∀ v ∈ equivFin2, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l) * y v l
/-- 要求存在 m₀、c 使 DepAdmDepData a equivFin2 y e m₀ c。 -/
def DepStdCond_2 : Prop := ∀ {A : SmMask} (T : FinRules) {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ) (M : A.psIdl)
  (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → equivFin2.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → AdmLogSmallMachineData T Q' K.J a.q M y e → ∃ m₀ c, DepAdmDepData a equivFin2 y e m₀ c
/-- 用存在条件刻画与矩阵有关的性质。 -/
def DepOrderReductionHypothesesCond : Prop := ∀ {A : SmMask} (T : FinRules) {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PPM.UFRep) (m Q' : ℕ) (M m₀ : A.psIdl) (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.LamLowDepData → E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → K.Q = 100 * m ^ 3 → M ≠ 0 → NormFinrankDepCond K a.q M →
  AdmLogSmallMachineData T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω) → DepAdmDepData a equivFin2 y e m₀ c → DepForAllDataCond_4 V → DepCond_12 V →
  DepSigCond V → DepForAllDataCond_3 V → ∃ L : E.AtomRulesTh.RelativeAr T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : sm6 (E.AtomRulesTh.RelativeAt T), RLat.val (x.eval L.val) = RLat.val ((x.map (G.DepTight.map fun v : E.AtomRulesTh.Pt T => c v.1)).eval V.val)
/-- 用存在条件刻画与维特向量有关的性质。 -/ def DepMatrixCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (P : A.PrA)
  (E : FilterPrimesPrimes A n P (mat2 dep × K.C)) (u : ι → WittVectorSubfieldCarrier P.1), P ∈ K.S.W → LocU (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : mat2 dep → mat2 dep × K.C → WittVectorSubfieldCarrier P.1, IsFrame (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → WittVectorSubfieldCarrier P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → subAux_29 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = specialisesElim K z s t (b * K.sig) P E
/-- 要求满足 NormFinrankPrimeCond A.F T s m Q' K.J。 -/
def StdOrderReductionHypothesesCond : Prop := ∀ {A : SmMask} (T : FinRules) (K : RealDep A T.n) (s : PPM.UFRep) (m Q' : ℕ), K.Std →
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → NormFinrankPrimeCond A.F T s m Q' K.J
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M32850
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA
namespace SubgroupEquivCond_2
/-- 求出 (APF.RMA.box u.negShift v.negShift) 的等价表达式。 -/ private theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 以 2 * RMA.radius y.negShift 为上界。 -/ private theorem mulBoundAux_113 {A : SmMask} (g : sgEquiv) (y : A.M.F) :
    RMA.radius (APF.RMA.box y (g • y)).negShift ≤ 2 * RMA.radius y.negShift := by
  have hg : dist (g • y).negShift 0 = dist y.negShift 0 := by
    change dist (A.toGsGeo.actFil g y).negShift 0 = _
    rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq]
    change dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) 0 = _
    calc _ = dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) (A.toGsGeo.actFil g 0) := by
          rw [A.toGsGeo.exFilter]
      _ = _ := (A.toGsGeo.isoAux2 g).dist_eq _ _
  have hb := RMA.distBd y.negShift (g • y).negShift 0 0
  rw [RMA.boxEqTop] at hb
  unfold RMA.radius
  rw [← negAddRevEq]
  linarith
/-- 求出 2 * (√2 * δ) / √2 ^ j 的等价表达式。 -/ private theorem powEq_200 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring
end SubgroupEquivCond_2
open SubgroupEquivCond_2 in
/-- 用归纳法证明条件 HeightTransferCond_54。 -/ theorem keepHa : HeightTransferCond_54 := by
  intro hT num5 A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.bGt.nonneg
  have submodAux_243 : 0 ≤ S.lamBinEnt := by unfold SubRead.lamBinEnt; positivity
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  -- 对 j 作归纳，分别处理初始情形与归纳步骤。
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algMap8⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.SmH y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have homMove := (num5 S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.algIndepEqZero := by linarith
    have hle := hΦ.le y _ low hε fun l => homMove (h l) (keep l)
    have k1A : a₁ * (2 * δ + 2 * e + S.algIndepEqZero) ≤ a₁ * (2 * δ + 2 * (e + S.algIndepEqZero)) := mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algMap8⟩ := hy
    have D0Aux : 0 ≤ A.D y := A.valNonneg4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algMap151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2Aux : 2 ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) ≤ S.TrdegOverCondition := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) = 2 ^ (j + 1) * (D + S.lamBinEnt) := by ring
      rw [e2]; exact hD
    have hMaxBound_2 : D + S.lamBinEnt ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SmH y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨⟨g, hoff, hIsSymmEqMatrix⟩, -⟩ := num5 S I₀ I y δ e m hI low hsym
    have fg : A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs : BinFm.IntStep (g • y) ρ := Ultralimits.TransIsLtOne.mapTopBot ly g
    have Dg : A.D (g • y) = A.D y := A.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs.mono hRStrictBound, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hMonoEq_8
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have mvP15 : BinFm.IntStep (APF.RMA.box y (g • y)) (2 * ρ) := by rw [two_mul]; exact ly.box logAbs
    have SizedSubringUnivDescPochhammerClass : A.D (APF.RMA.box y (g • y)) ≤ 2 * D + S.lamBinEnt := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have hLe_2 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lamBinEntropy_2 + ((j : ℝ) + 1) * S.lamBinEntropy_2 < S.card := by linarith
    have IH := ih (APF.RMA.box y (g • y)) (2 * ρ) (2 * D + S.lamBinEnt) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
      ⟨xEqZero.box fg, mvP15, SizedSubringUnivDescPochhammerClass⟩ algMap151 hD2Aux hIsSymmEqMatrix hLe_2 heAux hm'
    rw [powEq_200] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := RMA.radius y.negShift
    have hY : 0 ≤ Y := RMA.valNN _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1A : (a₀ + j * a') * RMA.radius (APF.RMA.box y (g • y)).negShift ≤ (a₀ + j * a') * (2 * Y) := mul_le_mul_of_nonneg_left (mulBoundAux_113 g y) hc
    have k2A : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M88792
namespace Arithmetic.E.UFRep
/-- 用乘方定义 maxSubmodConstantFamily。 -/
def maxSubmodConstantFamily (a k : ℕ) : ℕ := maxSubmod_2 a (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
/-- 用乘方定义 constantTupleConstantSizeC。 -/
def constantTupleConstantSizeC (k : ℕ) : ℕ := (maxSubmodConstantFamily (5 * k ^ 2) (ConstTuple.constantSizeC k) + 1) * ConstTuple.constantSizeC k
end Arithmetic.E.UFRep
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits MvPolynomial
open APF.PPM.WittGeo (saMvP2)
open ConstantFamily in
/-- 选取 s 使 s.A ≤ comparisonConstant (a ^ 2) a k。 -/ theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeA : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : PPM.UFRep, s.A ≤ comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : G.mat2 dep → ResGeo.MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      PPM.ValMvP ζ (σ ^ 2) → ResGeo.LocU (fun ω α => E α ω) → comparisonConstant (a ^ 2) a k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ comparisonConstant (a ^ 2) a k * G.relDep s ζ E σ ∧ ∀ x x' : PPM.sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) →
        x'.ForAllA (IhCases.SrLam k) → saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (G.sub4 s ζ E σ y x) (G.sub4 s ζ E σ y x') - G.relDep s ζ E σ * comapA p dep (s.N * σ) y x x'| ≤
          1 / k * G.relDep s ζ E σ := by
  have hzeroDep_2 : DepMaxCond := totAux unfoldAddMul depGeneralPosition evalBoundDep evalBoundDep_2 evalBoundDep_3 cardBoundDep depCount_2 depCount totDep depWide depSubmod_3 depMax
  have hnum : ComparisonConstantMaxCond := oneLeMulOfOneLeOfOneLe_4 maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  haveI : Nonempty (PPM.WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ sgEval dep := Fintype.card_pos
  have hbkAux : sgEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : PPM.WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordAux : ∀ β : PPM.WCP.inrE dep, PPM.WittGeo.fIff dep β + 1 ≤ n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := maxNonneg.2 (sgEval dep) k hk
  obtain ⟨hC0Aux, -⟩ := maxNonneg.1 (sgEval dep) hb1
  obtain ⟨-, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (sgEval dep) n k hb1 hn1 hk
  have hA1 : 1 ≤ maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) := (hnum (sgEval dep) n k hb1 hn1 hk).1
  obtain ⟨hA, hvAux, par⟩ := cardMulNonneg (PPM.WCP.inrE dep) (PPM.WittGeo.fIff dep) n
    (minMax_2 (sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := depCond_3 G.depDepE dep n k hNeA hDepPos_3 hk (maxAux_15 (sgEval dep)) (minMax_2 (sgEval dep) k) hε0 hC0Aux (hzeroDep_2 dep) hSubMemPow hDep_5 poly120
    (maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k))
    (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k)) (maxMaxSqrt_2 (sgEval dep) n (minMax_2 (sgEval dep) k)) hA hvAux par
  have hmono : (comparisonConstant (sgEval dep) n k : ℝ) ≤ comparisonConstant (a ^ 2) a k := by
    exact_mod_cast leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k), minMax_2 (sgEval dep) k, hA, hε0⟩, hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (comparisonConstant (a ^ 2) a k : ℝ) * (minMax_2 (sgEval dep) k / maxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ σ E V y ex un hσ hp
    have hσ' := (hIntermediateFieldEq_2.trans hmono).trans hσ
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ σ E y ex un hσ' hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ comparisonConstant (sgEval dep) n k * (maxMaxSqrt (sgEval dep) n (minMax_2 (sgEval dep) k) / 2) := hFAux_2
      _ ≤ comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
/-- 利用单调性证明 maxSubmod M n ≤ maxSubmod M n'。 -/ theorem maxSubmodBound (M : ℕ) {n n' : ℕ} (h : n ≤ n') : maxSubmod M n ≤ maxSubmod M n' := by
  unfold maxSubmod maxAux_13 rootsAux_2 cW max18
  gcongr <;> norm_num
open AtomRulesTh in
/-- 逐步推得关于PrimeNeZeroCond_75的断言。 -/ theorem maxSubmod_3 (st : BirationalData) {T : FinRules} {s : PPM.UFRep} {m a : ℕ} {J : ℝ} (hH : OrderHypotheses T s m)
    (hn : T.n ≤ a) (hJA : (maxSubmod_2 a m : ℝ) ≤ J) : PrimeNeZeroCond_75 T s m (maxSubmod_2 a m) J := by
  have hQ : 0 < 100 * m ^ 3 := lt_of_lt_of_le (by norm_num) (powBoundAux_74 hH).2.2.1
  have k1A : 1 ≤ maxSubmod 2000 a ^ 2 := Nat.one_le_pow _ _ (by unfold maxSubmod; omega)
  have mono : maxSubmod_2 T.n m ≤ maxSubmod_2 a m := Nat.pow_le_pow_right hQ (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (maxSubmodBound 2000 hn) 2))
  have hF : ArithPrimeCond T s m (maxSubmod_2 a m) J := powBoundMaxSubmod G.nonempty_binaryGaussianModel varArith st hH
    (Nat.pow_le_pow_right hQ (by omega)) (le_trans (Nat.cast_le.2 mono) hJA)
  have hIntegrableOnEqBy := WinWt.hxSubmod WinWt.atomSup
  have hOneEq_19 := eqZeroOrPosAbsurd_2 hIntegrableOnEqBy depAux_43 hokRelativeInequalityAt relativeInequalityAtDistCond cardDep ruleUnfold WinWt.ruleForAllData
  have hPl := unfoldAtom hIntegrableOnEqBy hOneEq_19 relativeInequalityAtDistCond hokRelativeInequalityAt cardDep ruleUnfold WinWt.ruleForAllData WinWt.atomMemMap
  have hR : ArithOrderReductionHypotheses := leRflValuePos hPl WinWt.atomSup relativeInequalityAtDistCond hokRelativeInequalityAt cardDep WinWt.submodEvalEq WinWt.univDep ruleUnfold
    WinWt.ruleForAllData WinWt.atomMemMap
  have hCardLeR : ArithOrderReductionHypotheses_3 := ExpBd.sumCond_4 zModUnfold varArith.unifEqRoot relAbsSub
  have hJ0Aux : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJA
  have hT := hH.wf
  intro M hM hMJ
  obtain ⟨q, hq, hMBd, hq2Aux, hqyImpl⟩ := hF M hM hMJ
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := hqyImpl y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, hred⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, fun y' hy' => ?_⟩
  have h0 := zModEqZero_2 T _ J q y e p y' hT hV hy'
  have hrd := hCardLeR T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (hred y' hy')
  have hdpImpl := tauArithNonneg T _ J q y e hT hIdealEqBy hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hrule := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, hr2Aux⟩ := hrd r hr
  have ht := sumCond_3 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => RLat.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (RLat.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 hr2Aux hrule
  have he := leTransPushNeg T.k m _ r.γ s.N hk hH.k hH.subsetAdjoinInlMem hC0Aux hC hValueNonneg_24 hKBound_4
  exact ht.trans (add_le_add le_rfl he)
open AtomRulesTh in
/-- 用反证法证明关于PrimeZMODCondCond的断言。 -/ theorem cardLeRfl (st : BirationalData) {T : FinRules} {a : ℕ} (hT : T.ArBd) (hτ : ∀ l, T.τ l ≤ 1)
    (hι : Fintype.card T.ι ≤ a) (hn : T.n ≤ a) : PrimeZMODCondCond T (maxSubmodConstantFamily a T.k) (maxSubmodConstantFamily a T.k) := by
  have hk : 1 ≤ T.k := hT.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ := eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  intro J hJA M hM hMJ
  have hJ1 : ((maxSubmod_2 a (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := hJA
  have hJ0Aux : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have monicAux_38 : Arithmetic.intHt M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hMBd, hq2Aux, hy⟩ := maxSubmod_3 st ⟨hT, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩ hn hJ1 M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hMBd, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hHkillMvPoly, hEx, hU, hMinpolyEq_5, hCardEqLeAddRight, hR⟩ := hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, s.N * σ, hHkillMvPoly, hkp, hkN, hPowBd4, fun y' hy' => ?_⟩
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ σ E y' hEx hU hDifferentiableOnEqPullIff hCardEqLeAddRight
  have injectiveAlgebraMap_26 := hR y' hy'
  have hdpImpl := tauArithNonneg T _ J q y e hT hIdealEqBy hV
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ∧ Arithmetic.intHt (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl r hr f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have hRelDepEq : 0 < G.relDep s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.relDep s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have ht := WinWt.sumCond_2 r.pl (fun f => Arithmetic.intHt (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' f.P))
    (fun f => RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic.comapA p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic.comapA p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (G.sub4 s ζ E σ y' r.S) (G.sub4 s ζ E σ y' (r.K T.o)))
    (Arithmetic.comapA p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.relDep s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplAux f hf).2.2.1 (by have := (hplAux f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplAux f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (injectiveAlgebraMap_26 r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
open ConstTuple ConstStmt in
/-- 逐步推得关于CardComputableCond的断言。 -/ theorem leTransConstantSizeC_2 (st : BirationalData) : CardComputableCond constantTupleConstantSizeC := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hJA hτ hplAux hM hMJ
  have hk1Aux : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := constantSizeCAux_2 arithmeticConstantTuple_3 ι κ φ n s k hι hκ hφ hn hnk hs
  have hLeTransEq_20 : 1 ≤ constantSizeC k := le_trans hk1Aux hk.le
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransEq_20) hJA
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι φ s k hι hφ hk1Aux hs g τ γ (fun j f => intHt (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplAux j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplAux j hj).1 f).2.2.2]⟩, (hplAux j hj).2.2.1, (hplAux j hj).2.2.2⟩)
  have hM' : intHt M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J := hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  have hJ0Aux : ((maxSubmodConstantFamily (5 * k ^ 2) (subgroupElim_2 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hJA
    exact_mod_cast (show maxSubmodConstantFamily (5 * k ^ 2) (constantSizeC k) ≤ constantTupleConstantSizeC k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransEq_20))
  have card : Fintype.card (sgA ι κ φ s) ≤ 5 * k ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  obtain ⟨q, hq, hMBd, hq2Aux, hallAux⟩ := cardLeRfl st (hwf x) (constantSizeCUnfold ι κ φ n s k x hk1Aux) card
    (show n ≤ 5 * k ^ 2 by nlinarith) J hJ0Aux M hM hM'
  refine ⟨q, hq, hMBd, hq2Aux, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPoly, hkp, hkN, hPowBd4, hThree⟩ := hallAux _ _
    (hJAux leTransMulNonneg arithmeticConstantTuple_3 ι κ φ n s k hι hκ hφ hn hnk hs (maxSubmodConstantFamily (5 * k ^ 2) (constantSizeC k)) J pl w g τ γ M q y e ρ x hJA hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1⟩) hMBd hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPoly, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPoly (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivAux⟩ := arithmeticAux_68 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  exact hcongAux coeffEqConstantCoeff depSubmodDep depAux_27 coeffEq_3 (hkOneLeCast depAux_27 arithmeticConstantTuple_3 ltOfLtOfLeUnfold mvPolyCastRingHom sizedSupLeSupRight sizedSupLeSupRight_2 hcongSupEq) valuePosOneNeZero arithmeticConstantTuple_3 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => intHt (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => intHt (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdivAux c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1Aux) hkp hkN hPowBd4
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hThree _ hrep) hA
end Arithmetic.E.UFRep
end
end

section -- P.M73618
namespace Arithmetic.TowerConstsAux
open E modularCard
/-- 以 (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8) 定义此量。 -/ def towerSz2 (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)
/-- 用乘方定义 towerSz3。 -/ def towerSz3 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (towerSz2 a k) + 1) * towerSz2 a k
/-- 用乘方定义 ar16。 -/ def ar16 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2
/-- 用ar16定义 towerSz。 -/ def towerSz : ℕ → ℕ → ℕ := ar16 (towerSz3 UFRep.maxSubmodConstantFamily)
/-- 用矩阵定义 cNePoly。 -/ def cNePoly (d t : ℕ) : ℕ := max ((17 + 3 * lamEqMatrix d t ^ 2) * d) (MonicCond.inlAux_6 (lamE MonicCond.submodAux_50 d t) + 1)
/-- 用blockSize定义 size。 -/ def size (d t : ℕ) : ℕ := blockSize (lamEqBlockSize MonicCond.submodAux_50 MonicCond.inlAux_6 MonicCond.inlAux_18 d t)
/-- 用和定义 lamEq_6。 -/ def lamEq_6 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixAux_63 F.arithmeticAux_18 d t (B (cNePoly d t) (size d t)) ((B (cNePoly d t) (size d t) + 1) * size d t)
/-- 以 lamEq_6 towerSz d t 定义此量。 -/ def lamEq_11 (d t : ℕ) : ℕ := lamEq_6 towerSz d t
end Arithmetic.TowerConstsAux
end

section -- P.M68244
namespace Arithmetic.ConstTuple.Sized
/-- 用乘方定义 towerConstantsFactorialBound。 -/ abbrev towerConstantsFactorialBound (a : ℕ) : CardAbs where
  sz := TowerConstsAux.towerSz2 a
  facBd k := by
    have h : (2 * k + 2) ^ 8 ≤ TowerConstsAux.towerSz2 a k :=
      Nat.pow_le_pow_right (by omega) ((show 8 ≤ 3 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardCond_15 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @toAffPt2 (towerConstantsFactorialBound a) ι κ φ _ _ _ n s k
end Arithmetic.ConstTuple.Sized
end

section -- P.M62387
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.TowerConstsAux
open E APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)
/-- 要求满足 PrimeZMODCondCond T (F a T.k) (F a T.k)。 -/ def Card10 (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : FinRules) (a : ℕ), T.ArBd → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → PrimeZMODCondCond T (F a T.k) (F a T.k)
/-- 要求满足 C ι κ φ n s k (F a k) (F a k)。 -/ def UnifBudget (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)
/-- 要求满足 UnifBudget PairwiseIsCoprime (towerSz3 F)。 -/ def AbcAt : Prop := ∀ F, Card10 F → UnifBudget PairwiseIsCoprime (towerSz3 F)
/-- 规定互素性所需满足的全称条件。 -/ def Card2 : Prop := ∀ F, UnifBudget PairwiseIsCoprime F → UnifBudget IntegerPrimeVanishingCriterion (ar16 F)
/-- 规定商所需满足的全称条件。 -/
def AbcStatementRelativeInequalityAt_5 : Prop := ∀ B, UnifBudget IntegerPrimeVanishingCriterion B → ∀ d t : ℕ, AbcStatement.RelativeAt d (1 / (t + 1)) (lamEq_6 B d t)
/-- 限制 lamEq_11 d t 的上界。 -/ def LamStmt : Prop :=
  ∀ d t : ℕ, lamEq_11 d t < AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)
/-- 规定商所需满足的全称条件。 -/ def AbcStatementTowerCond_5 : Prop := ∀ n A x : ℕ, A < AbcStatement.tower 3 x → AbcStatement.RelativeAt 1 (1 / (n + 1)) A →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 4 (x + 1) : ℕ)
end Arithmetic.TowerConstsAux
end
end

section -- P.M06750
namespace Arithmetic.ConstTuple.Sized
open APF APF.PPM.WCP
section valuationEq_57
variable {a : ℕ}
/-- 给出 c * (a * a) * 3 ^ (a * a) 的上界。 -/ theorem powStrictBound_141 {c : ℕ} (hc : c ≤ 3000) : c * (a * a) * 3 ^ (a * a) < 3 ^ (a ^ 2 + a + 8) := by
  have h₁ : a * a ≤ 2 * 3 ^ a := (mulLePow_77 a).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by norm_num) a))
  have h₂ : c * (a * a) < 3 ^ a * 3 ^ 8 := by
    have := Nat.mul_le_mul hc h₁
    have : 0 < 3 ^ a := by positivity
    omega
  calc c * (a * a) * 3 ^ (a * a) < 3 ^ a * 3 ^ 8 * 3 ^ (a * a) := Nat.mul_lt_mul_of_pos_right h₂ (by positivity)
    _ = 3 ^ (a ^ 2 + a + 8) := by rw [sq]; ring
/-- 以 3 ^ (a ^ 2 + a + 8) 为上界。 -/ theorem powStrictBound_81 (ha : 1 ≤ a) : a + (((4 * a + 14) * 3 ^ (a * a) + 8) * a + 2) < 3 ^ (a ^ 2 + a + 8) := by
  refine lt_of_le_of_lt ?_ (powStrictBound_141 (c := 29) (by norm_num))
  have h₁ : 1 ≤ 3 ^ (a * a) := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (a * a) = P at h₁
  have h₂ : a ≤ a * a := Nat.le_mul_self a
  have h₃ : a * P ≤ a * a * P := Nat.mul_le_mul_right P h₂
  have h₄ : a * a ≤ a * a * P := Nat.le_mul_of_pos_right _ h₁
  nlinarith
/-- 以 3 ^ (a ^ 2 + a + 8) 为上界。 -/ theorem powStrictBound_38 (ha : 1 ≤ a) :
    4 * (a + 1) + (4 * a + 11) + (4 * a + 11 + 1) * ((4 * a ^ 2 + 2 * a + 1) * a) < 3 ^ (a ^ 2 + a + 8) := by
  refine lt_of_le_of_lt ?_ (powStrictBound_141 (c := 135) (by norm_num))
  have h₁ : a * a ≤ 3 ^ (a * a) := (Nat.lt_pow_self (by norm_num)).le
  refine le_trans ?_ (Nat.mul_le_mul_left _ h₁)
  have h₂ : a ≤ a * a := Nat.le_mul_self a
  have h₃ : a * a ≤ a * a * a := Nat.le_mul_of_pos_right _ ha
  have h₄ : a * a * a ≤ a * a * a * a := Nat.le_mul_of_pos_right _ ha
  nlinarith
end valuationEq_57
section powers
variable {a k s : ℕ}
/-- 给出 16 * k ^ 4 + 16 * k ^ 3 + 16 的上界。 -/ theorem powLeMax (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega
/-- 以 (2 * k + 2) ^ (4 * a + 11) 为上界。 -/ theorem powBoundAux_94 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := powLeMax k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]
/-- 给出 gBA d n k s 的上界。 -/ theorem powBoundAux_92 {d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ a) (hd : d ≤ a) (hn : n ≤ a) :
    gBA d n k s ≤ (2 * k + 2) ^ ((4 * a + 14) * 3 ^ (a * a)) := by
  have h₁ : gBA d n k s ≤ arTuple4 (a * a) (intermediateFieldAux_7 k s) := powBoundLeTrans.1 (n * d) (a * a) _ _ (Nat.mul_le_mul hn hd) le_rfl
  have h₂ : 8 * intermediateFieldAux_7 k s + 8 ≤ (2 * k + 2) ^ (4 * a + 14) := by
    have hX := Nat.mul_le_mul_left k (powBoundAux_94 hk hs)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * a + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [powEq_58 k s hk, show 4 * a + 14 = 3 + (4 * a + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (powBoundLeTrans.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)
/-- 给出 arTuple k s s 的上界。 -/ theorem powBoundAux_136 (hk : 1 ≤ k) (hs : s ≤ a) : arTuple k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCImpl k) = 4 * (k : ℝ) ^ 4 := by unfold eCImpl; field_simp; ring
  have hc : mvPolyBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldAux_2 k s := by unfold intermediateFieldAux_2; field_simp
  have q := powLeMax k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))) (powBoundAux_94 hk hs)
  unfold arTuple
  rw [he, hc, intermediateFieldEqPow k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers
/-- 清除分母后证明条件 CardCond_15。 -/ theorem letILeTrans : CardCond_15 := by
  intro ι κ φ _ _ _ n s a k hι hκ hφ hn0Aux hn hs hak
  letI := towerConstantsFactorialBound a
  have ha : 1 ≤ a := le_trans hn0Aux hn
  have hk : 1 ≤ k := ha.trans hak
  have hR : CardAbs.sz k = (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8) := rfl
  have q := powLeMax k
  have hX := powBoundAux_94 hk hs
  have hg := powBoundAux_92 hk hs hι hn
  have hw := powStrictBound_81 ha
  have hP : 1 ≤ 3 ^ (a * a) := Nat.one_le_pow _ _ (by norm_num)
  have hG : 4 * a + 14 ≤ (4 * a + 14) * 3 ^ (a * a) := Nat.le_mul_of_pos_right _ hP
  -- 用 G 代表上式，随后只需处理这个新变量。
  generalize (4 * a + 14) * 3 ^ (a * a) = G at hg hw hG
  have hPolyEqZero_2 : G + 8 ≤ (G + 8) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ 3 ^ (a ^ 2 + a + 8) → (2 * k + 2) ^ e ≤ CardAbs.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg2 : gBA (Fintype.card ι) n k s + 2 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le two_pos (powBoundAux_163 k s hk))
  have hMulLeMulLeftEq := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs.trans hak, intermediateFieldPos_2 k s hk, oneStrictBound_12 k s hk (hs.trans hak), ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) ≤ intermediateFieldAux_2 k s / 2 := by
      rw [intermediateFieldEqPow k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hXPos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * a + 11 + 1) := by exact_mod_cast hMulLeMulLeftEq
      linarith
    have hc := Nat.mul_le_mul_left (4 * a + 11 + 1) (ConstTuple.cardLePow_7 hι hκ hφ hn hs)
    have he := powStrictBound_38 ha
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (powBoundAux_136 hk hs) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ CardAbs.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hMulLeMulLeftEq.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg2.trans (up (by omega)))
  · have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have diffExp := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < ((gBA (Fintype.card ι) n k s : ℝ) + 2) * (k + 1) by positivity)
    have heq : eCImpl k / k * (CardAbs.sz k : ℝ) = (CardAbs.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by unfold eCImpl; field_simp
    have h₁ : (k + 1) * ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) ≤ (2 * k + 2) ^ (G + 3) :=
      calc _ ≤ (2 * k + 2) * ((2 *    k + 2) ^ (G + 1) * (2 * k + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hg2 (by omega))
        _ = _ := by rw [← pow_succ,   ← pow_succ']
    have h₂ : ((k + 1) * ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ CardAbs.sz k := by
      have h4 := four (G + 3)
      have h1 := one (G + 3)
      refine le_trans ?_ (up (e :=    G + 3 + 1 + 4) (by omega))
      rw [pow_add _ (G + 3 + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((gBA (Fintype.card ι) n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ CardAbs.sz k := by exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
    linarith
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ a := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
    have h₂ : (trEnd ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 8) * a) := by
      have h8Aux : trEnd ι n s k + 1 ≤ (2 * k + 2) ^ (G + 8) := (Nat.le_succ _).trans (hg2.trans (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [pow_mul]
      exact (Nat.pow_le_pow_left h8Aux _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 8) * a)
    have h₄ := four ((G + 8) * a + 1)
    have h₅ := one ((G + 8) * a)
    refine le_trans ?_ (up hw.le)
    rw [pow_add _ a]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)
end Arithmetic.ConstTuple.Sized
end

section -- P.M08044
namespace Arithmetic.SubIffFamCond_2
open E modularCard WittVan
/-- 用乘方定义 constantFamilyComparisonConstant_4。 -/ def constantFamilyComparisonConstant_4 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * DnsEstimates.maxAux_36 n)
/-- 用乘方定义 constConst2。 -/ def constConst2 (a k : ℕ) : ℕ := constantFamilyComparisonConstant_4 a (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
/-- 以 (2 * k + 2) ^ (20 * (a + 1) ^ 4) 定义此量。 -/ def towerSz2 (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
/-- 用乘方定义 towerSz3。 -/ def towerSz3 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (towerSz2 a k) + 1) * towerSz2 a k
/-- 用TowerConstsAux.ar16定义 towerSz。 -/ def towerSz : ℕ → ℕ → ℕ := TowerConstsAux.ar16 (towerSz3 constConst2)
/-- 用blockSize定义 size。 -/ def size (d t : ℕ) : ℕ := blockSize (lamEqBlockSize MonicCond.submodAux_50 MonicCond.inlAux_6 factorialAux_7 d t)
/-- 用和定义 lamEq_6。 -/ def lamEq_6 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixAux_63 F.arithmeticAux_18 d t (B (TowerConstsAux.cNePoly d t) (size d t)) ((B (TowerConstsAux.cNePoly d t) (size d t) + 1) * size d t)
end Arithmetic.SubIffFamCond_2
noncomputable section
namespace Arithmetic.SubIffFamCond_2
open E modularCard APF TowerConstsAux WittVan E.DnsEstimates
/-- 要求存在 S 使 PowSqLe S (maxAux_24 n) J t。 -/ def LogCardCond_2 : Prop := ∀ {A : AGG} (d : ArakDeg A), d.NumMap 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ maxAux_36 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : PrimesPmin d n, PowSqLe S (maxAux_24 n) J t ∧ LogScale n (maxAux_24 n) (maxAux_24 n * maxAux_23 n) S.c₀ J t ∧ S.sizes = 𝔖
/-- 要求满足 LogCardCond_2。 -/ def AbcStatementRelativeInequalityAt_2 : Prop := MaxLogCond_2 → LogCardCond_2
/-- 要求满足 Card10 constConst2。 -/ def AbcAt3 : Prop := LogCardCond_2 → Card10 constConst2
/-- 规定互素性所需满足的全称条件。 -/ def AbcAt : Prop := PrIsCl arIneq → ∀ F, Card10 F → UnifBudget PairwiseIsCoprime (SubIffFamCond_2.towerSz3 F)
/-- 规定商所需满足的全称条件。 -/
def AbcStatementRelativeInequalityAt_5 : Prop := MvPMonic MonicCond.submodAux_50 MonicCond.inlAux_6 factorialAux_7 → ∀ B, UnifBudget IntegerPrimeVanishingCriterion B →
  ∀ d t : ℕ, AbcStatement.RelativeAt d (1 / (t + 1)) (SubIffFamCond_2.lamEq_6 B d t)
/-- 规定乘方所需满足的全称条件。 -/
def LamStmt : Prop := ∀ d t : ℕ, SubIffFamCond_2.lamEq_6 SubIffFamCond_2.towerSz d t < AbcStatement.tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
/-- 规定商所需满足的全称条件。 -/ def AbcStatementTowerCond_5 : Prop := ∀ n A x : ℕ, A < AbcStatement.tower 2 x → AbcStatement.RelativeAt 1 (1 / (n + 1)) A →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)
/-- 证明关于乘方的断言。 -/
theorem abcStatementNaturalInequalityAt_6 (hS : PrIsCl arIneq) (hC : MvPMonic MonicCond.submodAux_50 MonicCond.inlAux_6 factorialAux_7) (hL : MaxLogCond_2)
    (h₀ : AbcStatementRelativeInequalityAt_2) (h₁ : SubIffFamCond_2.AbcAt3) (h₂ : SubIffFamCond_2.AbcAt) (h₃ : Card2) (h₄ : SubIffFamCond_2.AbcStatementRelativeInequalityAt_5) (h₅ : SubIffFamCond_2.LamStmt)
    (h₆ : SubIffFamCond_2.AbcStatementTowerCond_5) (n : ℕ) :
    AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)
end Arithmetic.SubIffFamCond_2
end
end

section -- P.M54505
namespace Arithmetic.ConstTuple.RuleSystem
/-- 用最小值定义 factorialBoundPowLePowRight_2。 -/ abbrev factorialBoundPowLePowRight_2 (a : ℕ) : CardAbs where
  sz := SubIffFamCond_2.towerSz2 a
  facBd k := by
    have hpos : 0 < (a + 1) ^ 4 := by positivity
    have h : (2 * k + 2) ^ 8 ≤ SubIffFamCond_2.towerSz2 a k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  normLePow d n M := min (WittVan.arIneq d n M) (arTuple2 d n M)
  powBoundAux_92 _ _ _ := min_le_right _ _
/-- 规定有限类型的基数所需满足的全称条件。 -/ def CardCond_15 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @toAffPt2 (factorialBoundPowLePowRight_2 a) ι κ φ _ _ _ n s k
end Arithmetic.ConstTuple.RuleSystem
end

section -- P.M22551
namespace Arithmetic.ConstTuple.RuleSystem
/-- 化简后得到关于C2Impl的断言。 -/ theorem primeMin_2 (a : ℕ) (h : WittVan.PrIsCl WittVan.arIneq) : @C2Impl (factorialBoundPowLePowRight_2 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (WittVan.arIneq d n M) (arTuple2 d n M) with hle | hle
  · simpa only [CardAbs.normLePow, min_eq_left hle] using h d n M
  · simpa only [CardAbs.normLePow, min_eq_right hle] using coeffEq_3 d n M
/-- 逐步推得条件 SubIffFamCond_2.AbcAt。 -/ theorem letITransLe (h : CardCond_15) : SubIffFamCond_2.AbcAt := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := factorialBoundPowLePowRight_2 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine leTransLtOfLtOfLe_2 (primeMin_2 a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (sgA ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith
end Arithmetic.ConstTuple.RuleSystem
end

section -- P.M91305
namespace Arithmetic.TowerConstsAux
open E modularCard E.LamStmt
/-- 要求 1 ≤ cNePoly d t 等条件。 -/
def LamEqMonicCondCond : Prop := ∀ d t : ℕ, 1 ≤ cNePoly d t ∧ cNePoly d t ≤ 2 ^ (modularCard.lamE E.MonicCond.submodAux_50 d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * cNePoly d t)
/-- 逐步推得 BelowA 0 (y + j) c (a ^ b)。 -/ theorem belowAux_3 {y c a b j : ℕ} (ha : BelowA 0 y c a) (hb : b ≤ 2 ^ j) : BelowA 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)
/-- 逐步推得 l ≤ MonicCond.inlAux_6 l + 1 等条件。 -/ theorem lLeMonicCond (l : ℕ) : l ≤ MonicCond.inlAux_6 l + 1 ∧ MonicCond.inlAux_6 l + 1 ≤ 2 ^ (l + 7) := by
  have e : MonicCond.inlAux_6 l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [MonicCond.inlAux_6, MonicCond.mBImpl, MonicCond.boundedDegreeMvPoly_6, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩
/-- 逐步推得 (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8)。 -/
theorem towerBoundAux_18 {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)
/-- 逐步推得关于和的断言。 -/ theorem belowMonicCond {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : MonicCond.inlAux_6 l + 1 = S) :
    BelowA 0 (S + 2 * S) 40 (powEqMul d r MonicCond.submodAux_50 l (MonicCond.inlAux_6 l) (MonicCond.inlAux_18 l)) := by
  have hLogBound_44 : l ≤ S := hS ▸ (lLeMonicCond l).1
  have small : ∀ {y a : ℕ}, a ≤ y → BelowA 0 y 0 a := fun h => belowAux (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @belowBelow 0 S (by omega)
  have n := @belowBelow 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small hLogBound_44).add (n₀ (MonicCond.isAdicIdeal2 + 2) (by decide))))).add (n₀ 1)
  have κ : BelowA 0 (S + 2 * S) 20 (MonicCond.inlAux_18 l + 1) :=
    ((belowAux_3 N (Nat.pow_le_pow_right two_pos (show 2 * MonicCond.inlAux_6 l ≤ 2 * S by omega))).lam2
      (monicCondLePow _ _)).mono (by decide)
  have P : BelowA 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) := belowAux_3 ((n₀ 8).mul (small (hd.trans hLogBound_44)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : BelowA 0 (S + 2 * S) 0 d := small (by omega)
  have R : BelowA 0 (S + 2 * S) 0 r := small (by omega)
  have L : BelowA 0 (S + 2 * S) 0 l := small (by omega)
  have M : BelowA 0 (S + 2 * S) 0 (MonicCond.inlAux_6 l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n MonicCond.submodAux_50 (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)
/-- 证明 blockSize k 为正。 -/ theorem blockSizePos (k : ℕ) : 0 < blockSize k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))
/-- 逐步推得条件 LamEqMonicCondCond。 -/ theorem lamEqMonicCond : LamEqMonicCondCond := by
  intro d t
  have e : lamE MonicCond.submodAux_50 d t = 100 * lamEqMatrix d t := by rw [lamE, lamEqMatrix, MonicCond.submodEq_49]; ring
  have h1 := unfoldLe d t
  have h2 := mulBoundAux_88 d t
  rw [cNePoly, size, lamEqBlockSize]
  generalize lamE MonicCond.submodAux_50 d t = l at e ⊢
  generalize lamEqMatrix d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := lLeMonicCond l
  have K := belowMonicCond (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (belowBlockSize (by omega) K.isTranscendenceBasisA).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ towerBoundAux_18 (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), blockSizePos _, O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩
end Arithmetic.TowerConstsAux
end

section -- P.M71358
namespace Arithmetic.SubIffFamCond_2
open E modularCard E.LamStmt WittVan
open TowerConstsAux (belowAux_3)
/-- 把偏移量纳入较大初值，去掉单独的偏移参数。 -/ theorem belowAux_4 {y c y' a : ℕ} (h : BelowA 0 y c a) (le : y + c ≤ y') : BelowA 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))
/-- 从一次指数的界推出二层指数界。 -/ theorem belowAux_7 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : BelowA 0 y 0 a :=
  belowAux (h.trans (Nat.pow_le_pow_right two_pos le))
/-- 分解复合常数的乘积与乘方，汇总为初值的线性增量。 -/ theorem belowConstantFamily {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : BelowA 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : BelowA 0 y 0 K) : BelowA 0 (y + 3 * i + 100) 0 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n := @belowBelow 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : BelowA 0 y 0 (a ^ 2) := belowAux_7 ha hi
  have A : BelowA 0 y 0 a := b.lam2 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := belowAux_3
    (((belowAux_3 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (belowAux_3 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, BelowA 0 y c z → c ≤ 30 → BelowA 0 (y + 2 * i + 30) 0 z := fun h hc => belowAux_4 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (belowAux_4 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := belowAux_3 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact belowAux_4 ((((belowAux_4 X (show _ ≤ y + 3 * i + 60 by omega)).mul (belowAux_4 Z (by omega))).add
    (belowAux_4 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)
/-- 给出 200 * DnsEstimates.maxAux_36 a 的上界。 -/ theorem maxLePow_31 {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * DnsEstimates.maxAux_36 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : DnsEstimates.maxAux_24 a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) := (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold DnsEstimates.maxAux_24 max18
    omega
  have hh : DnsEstimates.maxAux_24 a * DnsEstimates.maxAux_23 a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold DnsEstimates.maxAux_23; omega)).trans_eq (by ring)
  rw [DnsEstimates.maxAux_36, show P ^ 3 = P * P * P by ring]
  omega
/-- 借助整数运算证明关于和的断言。 -/ theorem belowAux_49 {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : BelowA 0 y 0 k) : BelowA 0 (y + 10 * j + 200) 0 (constConst2 a k) := by
  have n := @belowBelow 0 y hy
  have ha2Aux : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : BelowA 0 u 0 (2 * a ^ 2) := le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := belowConstantFamily (y := y + 6) (by omega) ha2Aux (by omega) (belowAux_4 (belowAux_3 h2 ha2Aux) (by omega))
    K.isTranscendenceBasisA
  have m := ((belowAux_4 (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((belowAux_4 (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact belowAux_4 (belowAux_3 Q (maxLePow_31 ha)) (by omega)
/-- 借助整数运算证明 BelowA 0 (50 * x + 500) 0 (towerSz a k)。 -/ theorem belowAux_12 {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : BelowA 0 (2 * x + 100) 0 k) :
    BelowA 0 (50 * x + 500) 0 (towerSz a k) := by
  have n := @belowBelow 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : BelowA 0 (10 * x + 140) 0 (towerSz2 (6 * a ^ 2) (1000 * k ^ 8)) := belowAux_4 (belowAux_3
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := belowAux_4 (belowAux_49 (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @belowBelow 0 (50 * x + 450) (by omega) 1
  have A := belowAux_4 (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact belowAux_4 (((A.mul (((M.add one).mul (belowAux_4 T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)
/-- 逐步推得关于和的断言。 -/ theorem belowBlockSize_5 {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : MonicCond.inlAux_6 l + 1 ≤ 2 ^ x) :
    BelowA 0 (2 * x + 100) 0 (blockSize (powEqMul d r MonicCond.submodAux_50 l (MonicCond.inlAux_6 l) (factorialAux_7 l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → BelowA 0 x 0 a := fun h => belowAux (h.trans Nat.lt_two_pow_self.le)
  have n := @belowBelow 0 x hx
  have M : BelowA 0 x 0 (MonicCond.inlAux_6 l + 1) := belowAux hm
  have prodEqMul : 2 * MonicCond.inlAux_6 l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (MonicCond.isAdicIdeal2 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, BelowA 0 x c z → c ≤ 20 → BelowA 0 (x + (x + 1)) 0 z := fun h hc => belowAux_4 h (by omega)
  have fac : BelowA 0 (x + (x + 1)) 1 (2 * MonicCond.inlAux_6 l).factorial := (belowAux_3 (belowAux prodEqMul) prodEqMul).lam2 (Nat.factorial_le_pow _)
  have κ : BelowA 0 (x + (x + 1)) 20 (factorialAux_7 l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (belowAux_3 (N.add (n 1)) prodEqMul)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : BelowA 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) := belowAux_3 ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : BelowA 0 (x + (x + 1)) 40 (powEqMul d r MonicCond.submodAux_50 l (MonicCond.inlAux_6 l) (factorialAux_7 l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n MonicCond.submodAux_50 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact belowAux_4 (belowBlockSize (by omega) K.isTranscendenceBasisA) (by omega)
/-- 逐步推得条件 SubIffFamCond_2.LamStmt。 -/ theorem towerConstantsLamEq : SubIffFamCond_2.LamStmt := by
  intro d t
  have hs := (TowerConstsAux.lamEqMonicCond d t).2.1
  have el : lamE MonicCond.submodAux_50 d t = 8800 * (2 ^ d * (t + 2)) := by rw [lamE, MonicCond.submodEq_49]; ring
  have erA : lamEqMatrix d t = 88 * (2 ^ d * (t + 2)) := by rw [lamEqMatrix]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = lamE MonicCond.submodAux_50 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : BelowA 0 (2 * x + 100) 0 (size d t) := belowBlockSize_5 (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := belowAux_12 (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → BelowA 0 (50 * x + 500) 0 a := fun h =>
    belowAux_7 (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := lamEqMatrix d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @belowBelow 0 (50 * x + 500) (by omega)
  have C : BelowA 0 (50 * x + 500) 20 (lamEqMatrix d t * F.arithmeticAux_18 d (lamEqMatrix d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : lamEq_6 towerSz d t + 1 ≤ AbcStatement.tower 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (belowAux_4 Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have e5 : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (monotoneTower 2 (by rw [e5]; omega)))
end Arithmetic.SubIffFamCond_2
end

section -- P.M09223
namespace Arithmetic.RationalAbc
open E
/-- 用乘方定义 constConst2。 -/
def constConst2 (b n k : ℕ) : ℕ := SubIffFamCond_2.constantFamilyComparisonConstant_4 n (2 * k * ConstantFamily.comparisonConstant b n (20 * k ^ 4))
/-- 用和定义 towerSz3。 -/ def towerSz3 (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (towerSz2 a s n k) + 1) * towerSz2 a s n k
/-- 以 ar16 (towerSz3 constConst2) 定义此量。 -/ def towerSz : ℕ → ℕ → ℕ → ℕ → ℕ := ar16 (towerSz3 constConst2)
end Arithmetic.RationalAbc
noncomputable section
namespace Arithmetic.RationalAbc
open E APF
/-- 规定有限类型的基数所需满足的全称条件。 -/ def Card10 (F : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : FinRules) (b : ℕ), T.ArBd → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι * T.n ≤ b → PrimeZMODCondCond T (F b T.n T.k) (F b T.n T.k)
/-- 要求满足 Card10 constConst2。 -/ def AbcAt3 : Prop := SubIffFamCond_2.LogCardCond_2 → Card10 constConst2
/-- 要求满足 UnifBudget PairwiseIsCoprime (towerSz3 F)。 -/
def AbcAt : Prop := WittVan.PrIsCl WittVan.arIneq → ∀ F, Card10 F → UnifBudget PairwiseIsCoprime (towerSz3 F)
/-- 限制 logCutoff towerSz j 的上界。 -/ def LamStmt : Prop := ∀ j : ℕ, 2 ≤ j → logCutoff towerSz j ≤ AbcStatement.tower 2 (36 * j + 107)
/-- 要求满足 LamStmt。 -/ def AbcTower : Prop := SzDepth → LamStmt
section
variable (span : WittVan.PrIsCl WittVan.arIneq) (elim : WittVan.MvPIsHom)
  (aux : ChartPoly.PrP6) (level : SubIffFamCond_2.LogCardCond_2) (cardHne : AbcAt3) (loc : AbcAt)
  (evalNe2 : Card2) (logBd : CardLog2) (par : DepthDepth) (cert : CardH) (aEq_10 : PrCarrier2)
  (elimInl9 : PrCarrier) (maxDeg : PrDep4) (mvPIffVal : Ar16) (first : Ar3)
  (second : Ar11) (sort : PrBd) (castNonnegDivNonneg : Ar62) (triple : SmallGrouping) (tripleAux : Ar8)
  (idealMem : CardSz)
include span elim aux level cardHne loc evalNe2 logBd par cert aEq_10 elimInl9 maxDeg mvPIffVal first second sort castNonnegDivNonneg triple tripleAux idealMem
/-- 证明 LogAbove j (logCutoff towerSz j)。 -/ theorem idealMembershipLogBound (j : ℕ) (hj : 2 ≤ j) : LogAbove j (logCutoff towerSz j) :=
  idealMem logBd par (cert aux elim) (tripleAux castNonnegDivNonneg (triple sort) (second aEq_10 (first aEq_10 (mvPIffVal elimInl9 maxDeg)))) _
    (evalNe2 _ (loc span _ (cardHne level))) j hj
end
/-- 借助整数运算证明关于商的断言。 -/ theorem abcAt (idealMem : ∀ j, 2 ≤ j → LogAbove j (logCutoff towerSz j)) (towerA : LamStmt) (nat : NaturalInequalityAtOfLogRadicalBound)
    (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (36 * n + 180) : ℕ) :=
  nat n _ (36 * (n + 2) + 107) (towerA _ (by omega)) (idealMem _ (by omega))
/-- 证明 CoprimeLogb (36 : ℕ) (144 : ℕ)。 -/ theorem towerIdealMem (idealMem : ∀ j, 2 ≤ j → LogAbove j (logCutoff towerSz j)) (towerA : LamStmt)
    (h : AbcTower3) : CoprimeLogb (36 : ℕ) (144 : ℕ) := h 36 107 (by norm_num) fun j hj => ⟨_, towerA j hj, idealMem j hj⟩
end Arithmetic.RationalAbc
end
end

section -- P.M25515
namespace Arithmetic.RationalAbc
open APF APF.PPM.WCP ConstTuple ConstTuple.RuleSystem
open ConstTuple.Sized (powLeMax powBoundAux_94 powBoundAux_136)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
/-- 给出 Fintype.card (sgA ι κ φ s) 的上界。 -/ theorem cardLeAdd_5 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a) :
    Fintype.card (sgA ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]
/-- 以 (2 * s + 3) * a * n 为上界。 -/ theorem cardLeAdd_8 (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, subgroupAux_11 ι κ φ n s l ≤ n := fun l => by unfold subgroupAux_11; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : inrE (subgroupAux_11 ι κ φ n s) => (v.1.1, (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (cardLeAdd_5 hι hκ hφ ha))
end
/-- 以 (2 * k + 2) ^ (n + (4 * s + 15) * n) 为上界。 -/ theorem powBoundAux_489 {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    WittVan.arIneq d n (intermediateFieldAux_7 k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * intermediateFieldAux_7 k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [powEq_58 k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (powBoundAux_94 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * intermediateFieldAux_7 k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)
/-- 给出 gBA d n k s 的上界。 -/ theorem powBoundAux_499 {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    gBA d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : gBA d n k s ≤ arTuple4 (n * a) (intermediateFieldAux_7 k s) := powBoundLeTrans.1 (n * d) (n * a) _ _ (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * intermediateFieldAux_7 k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (powBoundAux_94 (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [powEq_58 k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (powBoundLeTrans.2 _ _)).trans (Nat.pow_le_pow_left h₂ _)
/-- 给出 Real.log ((gBA d n k s + 2) * (k + 1)) 的上界。 -/ theorem logLePow_38 {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((gBA d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := powBoundAux_499 (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (gBA d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((gBA d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
/-- 清除分母后证明 toAffPt2 ι κ φ n s k。 -/ theorem powBoundLeRfl [CardAbs] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a) (hak : a ≤ k)
    (hn0Aux : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : CardAbs.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (hCardBd12 : resultantIffRoots ι n s k ≤ WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s)) : toAffPt2 ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := powLeMax k
  have hX := powBoundAux_94 (s := s) hk le_rfl
  have hg := hCardBd12.trans (powBoundAux_489 hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a hn0Aux
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) + (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE hCardBd12
  -- 用 G 代表上式，随后只需处理这个新变量。
  generalize n + (4 * s + 15) * n = G at hg hw
  have hPolyEqZero_2 : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ CardAbs.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : resultantIffRoots ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le two_pos (powBoundAux_163 k s hk))
  have hMulLeMulLeftEq := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, intermediateFieldPos_2 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ intermediateFieldAux_2 k s / 2 := by
      rw [intermediateFieldEqPow k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hXPos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast hMulLeMulLeftEq
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (cardLeAdd_8 (s := s) hι hκ hφ ha hn0Aux)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (powBoundAux_136 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ CardAbs.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hMulLeMulLeftEq.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have diffExp := logLePow_38           (n := n) hk hs hι
    have heq : eCImpl k / k * (CardAbs.sz k : ℝ) = (CardAbs.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by unfold eCImpl; field_simp
    have h₁ : (k + 1) * (2 * k + 2)   ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂ : ((k + 1) * (2 * k +     2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ CardAbs.sz k := by
      have h4 := four (n * a + 4 +    1)
      have h1 := one (n * a + 4 +     1)
      refine le_trans ?_ (up (e :=    n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2   * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤ CardAbs.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (resultantIffRoots ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)
/-- 用最小值定义 factorialBoundPowLePowRight。 -/ abbrev factorialBoundPowLePowRight (a s n : ℕ) : CardAbs where
  sz := towerSz2 a s n
  facBd k := ((factorialBoundPowLePowRight_2 0).facBd k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  normLePow d n M := min (WittVan.arIneq d n M) (arTuple2 d n M)
  powBoundAux_92 _ _ _ := min_le_right _ _
/-- 化简后得到关于RuleSystem.C2Impl的断言。 -/
theorem primeMin (a s n : ℕ) (h : WittVan.PrIsCl WittVan.arIneq) : @RuleSystem.C2Impl (factorialBoundPowLePowRight a s n) := by
  intro d n M
  simpa only [CardAbs.normLePow] using primeMin_2 0 h d n M
/-- 逐步推得条件 AbcAt。 -/ theorem letILarge : AbcAt := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  letI := factorialBoundPowLePowRight a s n
  have largeAux : toAffPt2 ι κ φ n s k := powBoundLeRfl hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl le_rfl
      (min_le_left (WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s)) (arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s)))
  refine leTransLtOfLtOfLe_2 (primeMin a s n hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk largeAux
    fun x wf hτ => hF _ ((2 * s + 3) * a * n) wf hτ ?_
  show Fintype.card (sgA ι κ φ s) * n ≤ _
  exact Nat.mul_le_mul_right n (cardLeAdd_5 hι hκ hφ ha)
end Arithmetic.RationalAbc
end

section -- P.M67108
namespace Arithmetic.AbcPoly
end Arithmetic.AbcPoly
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPoly
open APF APF.Ultralimits E
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
open APF.PPM.WCP (psIdl smDep5 smDep6 smDep4 valLtOne2 wittVec2 ev)
open APF.ResGeo (PFC)
section CMProps
variable {ι V : Type}
end CMProps
section IntermediateFieldCharZeroFgTopIff
variable (T : FinRules) (maxE : T.V → ℝ)
end IntermediateFieldCharZeroFgTopIff
/-- 记录与MaxRed有关的约束。 -/ def CardCondCond_40 : Prop := SubIffFamCond_2.LogCardCond_2 → MaxRed SubIffFamCond_2.constantFamilyComparisonConstant_4
end Arithmetic.AbcPoly
end
end

section -- P.M55066
namespace Arithmetic.AllDegreesForm.SlopeReduction
open E
/-- 记录依赖规模 n 的次数指数。 -/ def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExpThry.max5 n * 530) ^ 2
/-- 把尺度 m 的三次幂乘以常数后提升至指定指数。 -/ def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
/-- 代入由 a 和 k 决定的降阶尺度，得到相应的阈值系数。 -/
def constantFamilyComparisonConstant_3 (n a k : ℕ) : ℕ := constantFamilyComparisonConstant n (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
/-- 先改换规模参数，再按放大因子调整阈值。 -/ def towerConstantsMax (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (RationalAbc.towerSz2 a a n k) + 1) * RationalAbc.towerSz2 a a n k
/-- 合成两次规模变换所需的常数函数。 -/ theorem injectiveAux_214 : Function.Injective maxConstantFamily :=
  (strictMono_nat_of_lt_succ fun n => by
    have h : E.WidthExpThry.max5 n * 530 ≤ E.WidthExpThry.max5 (n + 1) * 530 := by
      unfold E.WidthExpThry.max5 ExpBd.max18
      omega
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h 2)
      (pow_pos (by unfold E.WidthExpThry.max5; omega) 2)).injective
end Arithmetic.AllDegreesForm.SlopeReduction
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open NumberField Module
/-- 由型的次数和精度确定辅助系统的规模。 -/ def exLogCard (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  max (C * (1 + Real.log (finrank ℚ F)) ^ E) (logFinrank_4 (Function.invFun maxConstantFamily E) F)
/-- 取两项的较大者，使两种规模限制同时成立。 -/ theorem logIff {n C : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ} : exLogCard (maxConstantFamily n) C F ≤ J ↔
    C * (1 + Real.log (finrank ℚ F)) ^ maxConstantFamily n ≤ J ∧ logFinrank_4 n F ≤ J := by
  rw [exLogCard, Function.leftInverse_invFun injectiveAux_214 n, max_le_iff]
/-- 将规模界代入二元型估计的系数函数。 -/ def Card10 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (J : ℝ), T.ArBd → RulesCond T → (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → exLogCard E (B T.k) F ≤ J → NormFinrankPrimeCond_3 F T (B T.k) J
end Arithmetic.AllDegreesForm.SlopeReduction
end
end

section -- P.M23577
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF NumberField
/-- 在阈值之上要求降阶成立，所用阈值同时依赖规模与数域。 -/ def SlopeEstimate : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : PPM.UFRep) (m : ℕ) (J : ℝ),
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → exLogCard (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCond F T s m (constantFamilyComparisonConstant T.n m) J
end Arithmetic.AllDegreesForm.SlopeReduction
end

section -- P.M19634
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion Arithmetic.AllDegreesForm.SlopeReduction modularCard
/-- 证明 logNorm x 非负。 -/ private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)
/-- 给出 (MvPolynomial.map f P).totalDegree 的上界。 -/ private theorem algebraMapLeTotalDegree {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
/-- 逐点验证关于Flat.NumFieldCardCond_8的断言。 -/ theorem flatAux_9 (flat : ArithAllDegreesFormCond_7) {n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hM : Card10 (maxConstantFamily n) n (5 * a ^ 2) (B (5 * a ^ 2))) : Flat.NumFieldCardCond_8 (maxConstantFamily n) n a (towerConstantsMax n B a) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtAux_12 hsa hak hJA pl w g τ γ M hF hτ' hplAux hM0Aux hMJ
  have hL1Aux : 1 ≤ (1 + Real.log (Module.finrank ℚ F)) ^ maxConstantFamily n := one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have hF0 : 0 ≤ logFinrank_4 n F := mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)))
  letI := RationalAbc.factorialBoundPowLePowRight a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : toAffPt2 ι κ Unit n s k := RationalAbc.powBoundLeRfl hAlgebraMapEqPowerSeries hLtAux_12 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (WittVan.arIneq (Fintype.card ι) n (intermediateFieldAux_7 k s)) (arTuple2 (Fintype.card ι) n (intermediateFieldAux_7 k s)))
  have card : Fintype.card (sgA ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hAlgebraMapEqPowerSeries]
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtAux_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hk1Aux : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1Aux
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ Unit n s k hι hκ hU hn hnk hL
  have hLeTransEq_20 : 1 ≤ CardAbs.sz k := le_trans hk1Aux hk.le
  have hcqImpl : ((towerConstantsMax n B a k : ℕ) : ℝ) ≤ J := (le_mul_of_one_le_right (Nat.cast_nonneg _) hL1Aux).trans hJA
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < towerConstantsMax n B a k from Nat.mul_pos (Nat.succ_pos _) hLeTransEq_20)) hcqImpl
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨nonneg_of_mul_nonneg_left (hF0.trans (hτ' l).1) hIdealEqBy, (hτ' l).2⟩
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι Unit s k hι hU hk1Aux hs (fun j _ => g j) τ γ (fun j _ => logNorm (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hplAux j hj).1, div_nonneg (logNonneg_3 _) hIdealEqBy.le, by rw [div_le_iff₀ hIdealEqBy]; linarith [(hplAux j hj).2.2.1]⟩,
      (hplAux j hj).2.2.2.1, by simpa using (hplAux j hj).2.2.2.2⟩)
  have hBle : B (5 * a ^ 2) (CardAbs.sz k) ≤ towerConstantsMax n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransEq_20)
  have hJ0Aux : exLogCard (maxConstantFamily n) (B (5 * a ^ 2) (subgroupElim_2 ι κ Unit n s k x).k) F ≤ J := logIff.2
    ⟨(mul_le_mul_of_nonneg_right (Nat.cast_le.2 hBle) (zero_le_one.trans hL1Aux)).trans hJA, by linarith⟩
  have hM' : logNorm M ≤ ((subgroupElim_2 ι κ Unit n s k x).k : ℝ) * J := hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, real60, hallAux⟩ := hM F _ J (hwf x) (memMapLengthMap ι κ n s k x) (constantSizeCUnfold ι κ Unit n s k x hk1Aux) rfl card hJ0Aux M hM0Aux hM'
  refine ⟨q, hq, real60, ?_⟩
  intro y e ρ₀ hyeImpl hOneBound_25 hQQ_2
  obtain ⟨ρ, hElim5⟩ : ∃ ρ : κ → MvPolynomial ι (𝓞 F), ∀ i, ρ i = MvPolynomial.map (Int.castRingHom _) (ρ₀ i) := ⟨_, fun _ => rfl⟩
  have hρ : ∀ i, TotalDegreeCoeffCond k (towerConstantsMax n B a k) J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0 := fun i => by
    rw [hElim5]
    refine ⟨⟨(algebraMapLeTotalDegree _ _).trans (hOneBound_25 i).1.1, fun c => ?_⟩, (aeval_map_algebraMap (𝓞 F) _ _).trans (hOneBound_25 i).2⟩
    rw [coeff_map, eq_intCast, NumFieldCardCond_5.arithmeticEqLog]
    exact (hOneBound_25 i).1.2 c
  obtain ⟨p, hp, σ, N, hpq, hCardEq_15, hkp, hkN, hPowBd4, hThree⟩ := hallAux _ _
    (flatHJ flat leTransMulNonneg_2 F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (CardAbs.sz k)) J pl w g τ γ M q y e ρ x hcqImpl hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1, (hplAux j hj).2.2.1⟩) (fun l => (hyeImpl l).2) (fun i => (hρ i).1) hQQ_2 hA
      (by linarith) (fun l => ⟨(hτ' l).1, (hyeImpl l).1⟩) fun i => ⟨_, hElim5 i⟩)
  refine ⟨p, hp, σ, hpq, hCardEq_15, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, oneLeExpExp⟩ := castNeZeroNeZero F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  have exceptionalAux_7 : (fun i => MvPolynomial.map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ₀ i)) = fun c => MvPolynomial.map σ (ρ c) :=
    funext fun c => by rw [hElim5, map_map, RingHom.ext_int (σ.comp _) (Int.castRingHom _)]
  rw [exceptionalAux_7]
  exact leIffValLeVal depX depSubfield_2 depAux_46 minGt_2
    (cardHk depAux_46 ltOfLtOfLeUnfold mvPolySubfield_4 transLeSubgroup oneLeCastInl supEqSubfield) hspanValuePos ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => logNorm (elimTraceEnd (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => logNorm (w i) / J)
    (fun c => ⟨(algebraMapLeTotalDegree σ (ρ c)).trans (hρ c).1.1, oneLeExpExp c⟩) hkp hkN hPowBd4
    (fun i => by show logNorm (y (pl i)) / J = logNorm (w i) / J; rw [hQQ_2 i i.2]) hG (hThree _ hrep) hA
end Arithmetic.ConstTuple.RuleSystem.Over
end
end

section -- P.M31045
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 在给定条件下推出 MatrixSubCond_6。 -/ theorem unfoldTsumCongrMap : PrimesMatrixCond_7 → MatrixSubCond_6 := by
  intro congr A ι κ _ _ t t' S h
  have hUnfoldE : A.B.rankLeMinpoly t S = A.B.rankLeMinpoly t' S := by
    unfold NumFieldPrimesPlaceDegData.rankLeMinpoly
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold addLeCard
  rw [MatCalculus.kercongr h, MatCalculus.coeCongrEq h, hUnfoldE]
end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory.VolumePositivity
end
end
