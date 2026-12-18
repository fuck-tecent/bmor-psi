import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.HeightTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms3
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.PrimeReduction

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

/-! 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

/- P.M55115 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard BddDegA
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)

def BddDegA.cardIffValEq {σ : Type} {n : ℕ} (o : σ → ℕ) (q : σ × Fin n) : ℝ≥0 :=
  if (q.2 : ℕ) + 1 = o q.1 then 1 else 0

namespace LiftData
variable {A : SmMask} {n : ℕ} (L : LiftData A n)
structure FieldEqSubmatrixCond : Prop where
  arithmeticAllDegreesFormLe : 100 ≤ L.U ∧ 0 < n ∧ 10 * n ≤ L.U
  lam : (L.U : ℝ) ^ 30 ≤ L.S.lam ∧ (L.S.lam : ℝ) ^ 2 / 3 ≤ L.S.κ ∧ L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2
  low : L.U ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 16 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.algIndepEqZero ≤ 1 ∧
      2 * L.U ^ 13 < L.S.pmin
  powLeAdd : (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) ≤ L.J
  lamBinEntropy_2 : (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 40 * L.S.ratFuncSubmodule * ((L.U : ℝ) ^ 14 * L.top) / L.S.η ≤ L.μ₁ ∧
    (L.U : ℝ) ^ 15 * L.J ^ 2 ≤ L.μ₁ ∧ (L.U : ℝ) ^ 2 * L.μ₁ < L.S.card
  arithmeticOrder : 0 < L.π ∧ L.π ≤ 1 / 1000 ∧ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 0 ≤
      L.S.real18 ∧ 1 ≤ L.N ∧
    ∀ p, 0 ≤ p → p ≤ 300 * L.π → L.U * L.N * L.S.binBd p ≤ L.ε / 10
  size : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J ∧ logFinrank_2 A.F ≤ L.J ∧ 1 ≤ L.H ∧ L.U ≤ L.x
  elimA3 : FinSupportMonomMvPolyData A L.S.c₀ ∧ logFinrank_5 A.F ≤ L.H ∧ (L.U : ℝ) ^ 50 * L.top ≤ L.S.TrdegOverCondition ∧ L.S.η ≤ 1
  aux : ∃ 𝒬 : Finset Nat.Primes, (∀ q ∈ 𝒬, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x) ∧
      A.dim * L.μ₁ < 𝒬.card
def logA : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / L.U
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
def CosDist (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop :=
  L.Lift z w (cardIffValEq o) (L.S.κ * D + c * L.logA) c
structure ParTest (z : 𝒜 → ℝ) (o : σ → ℕ) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 + 1 ≤ L.N
  facBd : ∀ α, L.x ≤ z α
  order : ∀ α, o α ≤ n
  sum : ∑ α, o α + n ≤ L.U
  ht : 4 * |D| ≤ L.U * L.J
  logLeRk : c + 10 ≤ L.U
def NullH {B : Type} [Fintype B] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (top bot : B → σ) (Y : ℝ)
    (g : ℤ → sgEquiv) : Prop :=
  ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, saMvP (submodAux_21 (g N) Z) (eNNRealId φ Z) L.π ∧
      TopBotCond φ w (matrixAux_31 top bot (fun _ => N) w)
def MatAlg {B : Type} [Fintype B] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (top bot : B → σ) (Y : ℝ) : Prop :=
  ∀ Z, LocMes Z z 0 → ∃ g, L.NullH Z w top bot Y g
def BddDegreeCond_8 (z : ℝ) (c : ℕ) : Prop := ∀ j ≤ n,
    L.CosDist (fun _ : Unit => z) (fun _ _ : Unit => 1) (fun _ => j) (j * z) c
end LiftData

namespace BddDegA
def InjectiveElimCond {σ B : Type} (top bot : B → σ) (o : σ → ℕ) : Prop :=
  Function.Injective (Sum.elim top bot) ∧ ∀ β, o (bot β) = o (top β) - 1
def univFilter_9 {σ B : Type} [Fintype B] (top : B → σ) (o : σ → ℕ) : ℕ :=
  (Finset.univ.filter fun β => o (top β) ≠ 0).card
def submodEqCard {R 𝒜 σ : Type} [Mul R] (u : σ → R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  fun α l => u α * w α l
def smE {r : ℕ} (z ℓ : ℝ) (I : Finset (Fin r)) : ℝ := z - ℓ * I.card
structure ValEqElimCond (F : Type) [Field F] [NumberField F] where
  r : ℕ
  card : 2 ^ r ≤ 4 * Module.finrank ℚ F
  mon : Finset (Fin r) → 𝓞 F
  one : mon ∅ = 1
  le : ∀ I, varLocalHeight (mon I) ≤ logFinrank_2 F
  hCEq : ∀ x : 𝓞 F, ∃ c : Finset (Fin r) → ℤ, x = ∑ I, (c I : 𝓞 F) * mon I ∧ (x = 0 → c = 0) ∧
    ∀ I, |(c I : ℝ)| ≤ Real.exp (logFinrank_2 F + varLocalHeight x)
def NumFieldCond_7 : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (ValEqElimCond F)

def SubmodSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w : σ → 𝒜 → A.psIdl)
      (w' : σ → 𝒜' → A.psIdl)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F) (g : sgEquiv) (k : ℝ≥0) (D e m : ℝ), 0 < k → A.IsFinGenerated y →
      A.D y ≤ k * D →
  L.S.SmBd Z w (k • a) y (k * e) (90 * L.π) m → L.S.FamA Z L.π → (∀ α, Loc (Z α)) →
      saMvP (submodAux_21 g (eNNRealId φ Z)) Z' L.π →
  TopBotCond φ w' w → Fintype.card 𝒜' ≤ L.N → ∑ q, (a q : ℝ) ≤ L.U →
  ∃ y', A.FamInter L.ρ D y' ∧ L.S.SmBd Z' w' a y' (e + L.ε / 2) (100 * L.π) m
def BaseLiftCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    (∀ z, L.x ≤ z → L.Base z → ∀ j, L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1)
    (Pi.single ((), j) 1) 0 1) ∧ ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
        [DecidableEq σ] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl),
  ((∀ P, MatrixCond_2 P w) → L.Lift z w 0 0 0) ∧ ∀ (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ),
      L.Lift z w a D c →
    (∀ D' c', D + c * L.h ≤ D' + (c' : ℕ) * L.h → c ≤ c' → L.Lift z w a D' c') ∧
    (∀ {τ : Type} [Fintype τ] (f : τ → σ), Function.Injective f →
        (∀ q, q.1 ∉ Set.range f → a q = 0) →
      L.Lift z (w ∘ f) (fun q => a (f q.1, q.2)) D c) ∧
    ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜 → 𝒜') (z' : 𝒜' → ℝ) (w' : σ → 𝒜' → A.psIdl),
        Function.Injective f →
      z' ∘ f = z → (∀ α v, natDeg w' α v = natDeg w α (v ∘ f)) → L.Lift z' w' a D c
def BddDeg : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ) (w : σ → 𝒜 → A.psIdl)
      (w' : σ' → 𝒜' → A.psIdl) a a'
  (D D' : ℝ) (c c' : ℕ), 0 ≤ D → 0 ≤ D' →
      L.SrLam (Sum.elim z z') (inlInr_5 a a') (D + D') (c + c') → L.Lift z w a D c →
  L.Lift z' w' a' D' c' → L.Lift (Sum.elim z z') (inlInr_4 w w') (inlInr_5 a a') (D + D')
      (c + c' + 1)
def ElimLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z' : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n)
  (u : ℕ) (D : ℝ) (c : ℕ), L.SrLam (Sum.elim z z') (arithmeticAllDegreesForm_4 j) D c →
      (∀ α, z' α + 2 * L.x ≤ z α) → 0 < u →
  Real.log u ≤ L.J → L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0))
      (arithmeticAllDegreesForm_4 j) D c →
  L.Lift (Sum.elim z z') (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => u * w l))
      (arithmeticAllDegreesForm_4 j)
    (D + L.κ₁ * Real.log u) (c + 1)
def CardCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {σ' : Type} [Fintype σ']
  [DecidableEq σ'] (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜 → A.psIdl) (a : (σ ⊕ σ') × Fin n → ℝ≥0)
      (k : σ' → 𝒜 → ℤ)
  (D : ℝ) (c : ℕ), L.SrLam z a D c → Fintype.card σ' ≤ L.U → (∀ α β, natDeg w α (k β) = 0) →
  (Matrix.of fun β β' => natDeg w' β (k β')).det ≠ 0 →
      logNorm (Matrix.of fun β β' => natDeg w' β (k β')).det ≤ L.J ^ 2 →
  (∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) → L.Lift z (Sum.elim w w') a D c →
  L.Lift z w (fun q => a (.inl q.1, q.2)) D (c + 1)
def ElimLogCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (z z₁ : 𝒜 → ℝ) (w : 𝒜 → A.psIdl)
  (a : Unit × Fin n → ℝ≥0) (u : ℕ) (D : ℝ) (c : ℕ),
      L.SrLam (Sum.elim z₁ fun α => z α - Real.log u) a D c → 0 < u →
  (∀ α, Real.log u + L.x ≤ z₁ α ∧ z₁ α + L.x ≤ z α) →
  L.Lift (Sum.elim z₁ fun α => z α - Real.log u) (fun _ => Sum.elim w fun l => u * w l) a D c →
  L.Lift z (fun _ => w) a D (c + 1)

structure TopBotFinrankBoundBotData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ B : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (top bot : B → σ) (o : σ → ℕ)
    (z : A.psIdl → (A.rkBd P).M.F) : Prop where
  gram : ∀ s, IsUnit (P.2 s) → cPair (z s) (z 0) = valLtOne S (cardIffValEq o) 0 ^ 2 - univFilter_9 top o * S.κ
  evalEqMap : ∀ (k Q : ℕ) (N : Fin k → ℤ) (u : Fin k → (A.rkBd P).M.F) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1),
      IsUnit (Q : WittVectorSubfieldCarrier P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) →
        (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) →
    ∑ v, valLtOne S (cardIffValEq o) 0 * (valLtOne S (cardIffValEq o) 0 - dist (u v) (z (N v * Q))) - univFilter_9 top
        o * S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 t)) (z s)
  fibre : ∀ (k Q : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : A.psIdl) (t : WittVectorSubfieldCarrier P.1),
      IsUnit (Q : WittVectorSubfieldCarrier P.1) →
    Q * t = P.2 s → Function.Injective (fun v => (N v : ZMod P.1)) →
        (∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) → c 0 = 1 →
    c 1 = 1 → (∀ v, c v ≤ 1) → dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1))
        (fun v => c v • z (N v * Q)) (onePointSubfield_2 t))
      ((∑ v, c v) • z s) ≤ √(2 * (univFilter_9 top o * S.κ))
def TopBotCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ B : Type} [Fintype 𝒜]
    [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype B] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (top bot : B → σ)
      (o : σ → ℕ), P ∈ S.W →
  MatrixCond_2 P w → LocU (fun ω α => E α ω) → InjectiveElimCond top bot o → (∀ α, o α ≤ n) →
  TopBotFinrankBoundBotData S P w E top bot o fun t => S.mvPEqEval (matrixAux_31 top bot (fun _ => t) w) (cardIffValEq o) P E
def RankInjOnCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (o : σ → ℕ),
  (∀ α, o α ≤ n) → valLtOne S (cardIffValEq o) 0 ^ 2 = (∑ α, o α : ℕ) * S.κ ∧ ∑ q, (cardIffValEq (n := n) o q : ℝ) ≤
      (∑ α, o α : ℕ) ∧
  (∀ α l, subMemL (fun j : Fin n => cardIffValEq o (α, j)) l = if l < o α then 1 else 0) ∧
  (∀ o' : σ → ℕ, (∀ α, o' α ≤ n) → singleLe S (fun q => cardIffValEq o q) (fun q => cardIffValEq o' q) =
      (∑ α, min (o α) (o' α) : ℕ) * S.κ) ∧
  ∀ {B : Type} [Fintype B] (top bot : B → σ), InjectiveElimCond top bot o →
    (∀ β, SubMem (fun j : Fin n => cardIffValEq o (top β, j)) fun j => cardIffValEq o (bot β, j)) ∧
    ∑ β, (eNNRealLeMetric n S.κ (fun j => cardIffValEq o (top β, j)) - eNNRealLeMetric n S.κ fun j => cardIffValEq o (bot β, j)) =
        univFilter_9 top o * S.κ
def MatrixMatrixCondCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) (o : σ → ℕ) (g : Matrix σ σ A.psIdl), P ∈ S.W →
      MatrixCond_2 P w →
  LocU (fun ω α => E α ω) → (∀ α, o α ≤ n) → IsUnit (P.2 g.det) → (∀ α β, g α β ≠ 0 → o α ≤ o β) →
  MatrixCond_2 P (g * Matrix.of w) ∧ S.mvPEqEval (g * Matrix.of w) (cardIffValEq o) P E = S.mvPEqEval w (cardIffValEq o) P E
def SubmodIsUnitCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
  [DecidableEq σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      (∀ α, o α ≤ n) →
  (∀ u : σ → A.psIdl, (∀ α, IsUnit (P.2 (u α))) →
    (S.MatrixCondZModCond P Z (submodEqCard u w) (cardIffValEq o) y e p ↔ S.MatrixCondZModCond P Z w (cardIffValEq o) y e p)) ∧
  ∀ (α γ : σ) (N v M : ℤ), α ≠ γ → o γ ≤ o α → N * v = M → IsUnit (M : WittVectorSubfieldCarrier P.1) →
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => N) w) (cardIffValEq o) y e p →
    S.MatrixCondZModCond P Z (matrixAux_31 (fun _ : Unit => γ) (fun _ => α) (fun _ => v)
        (submodEqCard (Function.update 1 γ M) w))
      (cardIffValEq (o ∘ Equiv.swap α γ)) y e p

def TopBotCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {𝒜' σ' B : Type} [Fintype 𝒜']
  [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] [Fintype B] (z : 𝒜 → ℝ) (z' : 𝒜' → ℝ)
      (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl)
  (top : B → σ) (bot : B → σ') (Y : ℝ), Fintype.card 𝒜 + Fintype.card 𝒜' ≤ L.N →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∀ b, ∃ F : 𝒜 → ℤ,
      (∀ l, |(F l : ℝ)| * Real.exp (z' b + 2 * L.x) ≤ Real.exp (z l)) ∧
    ∀ α, natDeg w α F = ∑ β, if top β = α then N * w' (bot β) b else 0) →
  L.MatAlg (Sum.elim z z') (inlInr_4 w w') (Sum.inl ∘ top) (Sum.inr ∘ bot) Y
def SubmodTopCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (y : A.M.F)
  (g : Fin (L.U ^ 13) → sgEquiv) (c : ℕ)
  (m : ℝ), (∀ α, o α ≤ n) → ∑ α, o α ≤ L.U → InjectiveElimCond top bot o → A.FamInter L.ρ L.top y →
      L.S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧
    ∀ v : Fin (L.U ^ 13), L.S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => (-((v : ℕ) + 1) : ℤ)) w)
        (cardIffValEq o) (g v • y) (c * L.ε)
      (95 * L.π)) →
  ∃ C : A.MvPBall (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1)) fun v => g v • y, ∀ s : A.psIdl,
      varLocalHeight s ≤ 2 * L.J →
    (∀ v : ℕ, v < L.U ^ 13 → s ≠ (-(v + 1) : ℤ)) →
        A.FamInter (L.U ^ 13 * L.ρ) ((L.U : ℝ) ^ 45 * L.top) (C.rHBd s) ∧
      L.S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) (((L.U ^ 13 : ℕ) : ℝ≥0) • cardIffValEq o) (C.rHBd s)
        ((L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2)) (95 * L.π) (m + L.μ₁ / 2)
def SubmodTopCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B ι : Type} [Fintype B]
  [Fintype ι] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ)
      (y y' : A.M.F) (g : ℤ → sgEquiv)
  (t : ι → ℤ) (s : A.psIdl) (Y : ℝ) (c : ℕ), LocMes Z z 0 → L.ParTest z o 0 0 → c ≤ L.U → InjectiveElimCond top bot o →
  A.FamInter L.ρ L.top y →
  L.S.SmBd Z w (cardIffValEq o) y (c * L.ε) (100 * L.π) (c * L.μ₁) → L.NullH Z w top bot Y g → Y ≤
      2 * L.J →
  Fintype.card ι ≤ L.U ^ 13 → (∀ i, t i ∣ ((L.U ^ 13).factorial : ℤ) ∧ |(t i : ℝ)| *
      (L.U : ℝ) ^ 13 ≤ Real.exp Y) →
  A.FamInter L.ρ ((L.U : ℝ) ^ 32 * L.top) y' → radius y'.negShift ≤ L.U * L.S.lam → s ≠ 0 → varLocalHeight s ≤ 2 * L.J →
  ∃ q : Nat.Primes, 2 * L.U ^ 13 < (q : ℕ) ∧ Real.log (q : ℕ) ≤ L.x ∧ IsCoprime s ((q : ℕ) : A.psIdl) ∧
      ∀ m : ℕ, 0 < m →
    (A.natNeEval2 q).b y' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
        m * (cPair y.negShift y'.negShift + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3) ∧
    ∀ i, |(t i : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y →
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g (t i * (q : ℕ) ^ m) • y)) ≤
          m * (5 * (L.U * L.ε))
def PrimesSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} (q : Nat.Primes) {ι : Type} [Fintype ι] (y y' h : A.M.F)
    (u : ι → A.M.F) (g : ι → sgEquiv)
  (c : ι → ℝ≥0) (m : ℕ) (G r δ a b : ℝ), A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) h ≤
    ∑ i, A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) (u i) + G → radius y.negShift = r →
        (∀ i, dist (u i) (c i • g i • y) ≤ a) →
  (∀ i, dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)) ≤ m * δ) →
  dist h ((∑ i, c i) • y') ≤ (∑ i, c i : ℝ≥0) * δ →
      (A.natNeEval2 q).b y' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * b →
  A.D h ≤ ∑ i, A.D (u i) + G + m * Real.log (q : ℕ) *
      ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r)
def TopBotCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (top bot : B → σ) (s : A.psIdl) (Y D : ℝ) (c : ℕ),
      L.ParTest z o D c → InjectiveElimCond top bot o →
  L.MatAlg z w top bot Y → varLocalHeight s + 2 * L.x ≤ Y → Y ≤ 2 * L.J → (∀ v : ℤ, |v| ≤ L.U ^ 13 → s ≠ v) →
      L.CosDist z w o D c →
  L.CosDist z (matrixAux_31 top bot (fun _ => s) w) o D (c + 1)
def BddDegreeCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (α γ : σ) (Y D : ℝ) (c : ℕ), L.ParTest z o D (c - 5) →
      o γ + 1 = o α →
  L.MatAlg z w (fun _ : Unit => α) (fun _ => γ) Y → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
      L.CosDist z w o D c →
  L.CosDist z w (o ∘ Equiv.swap α γ) (D - Y) (c + 1)

/-- 规定有限类型的基数所需满足的全称条件。 -/
def MatrixCondCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (D : ℝ) (c : ℕ), ((∀ P, MatrixCond_2 P w) → L.CosDist z w 0 0 0) ∧
      (L.CosDist z w o D c →
    (∀ D' c', D ≤ D' → c ≤ c' → L.CosDist z w o D' c') ∧
        L.CosDist z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) ∧
    (∀ g : Matrix σ σ A.psIdl, (∀ α, o α ≤ n) → g.det ≠ 0 → logNorm g.det ≤ L.J →
        (∀ α β, g α β ≠ 0 → o α ≤ o β) →
      (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N → L.CosDist z (g * Matrix.of w) o D (c + 1)) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ), Function.Injective f →
        (∀ α, α ∉ Set.range f → o α = 0) →
      L.CosDist z (w ∘ f) (o ∘ f) D c) ∧
    (∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜) (w' : σ → 𝒜' → A.psIdl),
        Function.Injective f →
      (∀ α v, natDeg w α v = natDeg w' α (v ∘ f)) → (∀ α, L.x ≤ z α) → Fintype.card 𝒜 ≤ L.N →
          (∀ α, o α ≤ n) →
      ∑ α, o α ≤ L.U → L.CosDist (z ∘ f) w' o D (c + 1)) ∧
    ∀ {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ'] (z' : 𝒜' → ℝ)
        (w' : σ' → 𝒜' → A.psIdl) o' D' c',
      L.SrLam (Sum.elim z z') (cardIffValEq (Sum.elim o o')) (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.logA)
          (c + c') →
      L.CosDist z' w' o' D' c' → L.CosDist (Sum.elim z z') (inlInr_4 w w') (Sum.elim o o') (D + D')
          (c + c' + 2))
def BaseCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → L.Base (3 * L.x) →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (o : σ → ℕ) (α : σ) (δ : A.psIdl) (Y D : ℝ) (c : ℕ), L.ParTest z o D c →
      Fintype.card 𝒜 + 2 ≤ L.N →
  ∑ β, o β + 2 * n ≤ L.U → o α ≠ 0 → δ ≠ 0 → varLocalHeight δ ≤ L.J → (L.U : ℝ) ^ 15 * L.x ≤ Y → Y ≤ 2 * L.J →
  (∀ N : ℤ, |(N : ℝ)| ≤ Real.exp Y → ∃ F : 𝒜 → ℤ,
      (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z l)) ∧
    ∀ β, natDeg w β F = if α = β then N * δ else 0) →
  L.CosDist z w o D c → L.CosDist z w (Function.update o α (o α - 1)) (D - Y) (c + 7)
def LiftSingleCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ (z : ℝ) (j : Fin n) (c c' : ℕ), 2 ≤ L.N → 10 * L.x ≤ z → z ≤ 2 * L.J →
  c + c' + 5 ≤ L.U → L.Lift (fun _ : Unit => z / 2 + 3 * L.x) (fun _ _ : Unit => 1)
      (Pi.single ((), j) 1)
    (((j : ℕ) + 1) * L.κ₁ * (z / 2 + 3 * L.x)) c →
  (∀ i : Fin n, (i : ℕ) + 1 = j → L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z))
      (fun _ _ : Unit => 1)
    (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z))) c') →
  L.Lift (fun _ : Unit => z) (fun _ _ : Unit => 1) (Pi.single ((), j) 1) (((j : ℕ) + 1) * L.κ₁ * z)
      (c + c' + 5)
def CardMembershipBaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond → ∀ (p : ℕ) (z : ℝ), 2 ≤
    L.N → 6 * n * (p + 1) ^ n ≤ L.U → 2 ^ p * (10 * L.x) ≤ z →
  z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') → L.BddDegreeCond_8 z (6 * n * (p + 1) ^ n)

structure SignVec {A : SmMask} {n : ℕ} (L : LiftData A n) {H T : ℝ}
    (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ) : Prop where
  size : 4 * H ≤ L.J ∧ 0 ≤ T ∧ 4 * (n ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T) ≤ L.J ∧ 0 ≤
      logAux_4 A.F
  count : 2 * 2 ^ G.r + 2 ≤ L.N ∧ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U
  base : L.Base (3 * L.x) ∧ ∀ i ≤ G.r, L.BddDegreeCond_8 (L.J - (G.ℓ + 4 * L.x) * i) c₀
def CardSubmodEqCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ (S : Finset (Fin G.r)) (i j : ℕ), i + S.card ≤ G.r → j ≤ n →
  L.CosDist (fun I : {I // I ⊆ S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
    (fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1) (fun I => j - I.1.card)
    (∑ I : {I // I ⊆ S}, (j - I.1.card : ℕ) * smE (L.J - (G.ℓ + 4 * L.x) * i)
        (G.ℓ + 4 * L.x) I.1)
    ((c₀ + 3) * (S.card + 1) ^ j - 3)
def SubmodEqPhaseCond : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ → ∀ j ≤ n,
  L.CosDist (smE L.J (G.ℓ + 4 * L.x)) (fun _ : Unit => phaseAux G.s ∅) (fun _ => j)
    (j * L.J + (n ^ 5 * logAux_4 A.F + T)) (12 * n * (c₀ + 1) * (G.r + 1) ^ n)
def CardCond_17 : Prop := ∀ {A : SmMask} {n : ℕ} (L : LiftData A n), L.FieldEqSubmatrixCond →
    ∀ {H T : ℝ} (G : NumFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T) (c₀ : ℕ), SignVec L G c₀ →
  ∀ {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.psIdl) (z : ℝ), (∃ b, ω b = 1) →
      (∀ b, varLocalHeight (ω b) ≤ logFinrank_2 A.F) →
  2 ^ G.r + Fintype.card C + 2 ≤ L.N → L.x ≤ z → 4 * z ≤ L.J → ∀ j ≤ n,
      L.CosDist (fun _ : C => z) (fun _ : Unit => ω)
    (fun _ => j) (j * (z + (n ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * T)))
        (j * (30 * n * (c₀ + 1) * (G.r + 1) ^ n))

end BddDegA
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M07516 -/
section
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

def DepSpecialisesElimCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ),
  (∀ z (s t : InrD dep → ℝ≥0) b, SubgroupEquivLocCond (specialisesElim K z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 K dep) (x : sm6 α), (∀ i, SubgroupEquivLocCond (U i)) → SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def DepMatrixCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt a.wittVec4 (G.wt dep s t) - 3 * K.erA 9 * K.lam * K.J) ≤ A.D y
def DepMatrixCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (w : mat2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) w x (K.erA 60) 100 1 →
  radius x.negShift ≤ K.Q * K.lam → A.logAux_2 a.q a.Λ x ≤ 2 * K.erA 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.erA 4 ∧ -(K.erA 4 * K.J) ≤ A.poly2 a.q a.Λ (x.step l)
def DepStdCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → Nonempty a.DepSubMembershipFinDepData

def DepCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCond_2 s t → K.ssrMvP a.F (matrixDep_4 K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submodAux_47 (y.step l) (specialisesElim K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def DepSubCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 K dep) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c →
  (ϱ ≤ real38 → c ≤ c' → a.submodAux_47 T U real38 c') ∧ (a.submodAux_47 T' U' real38 c' → c + c' ≤ K.Q ^ 9 →
    a.submodAux_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submodAux_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def DepSubCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α),
    x.ForAllA (fun i => a.submodAux_47 (f i) (U i) ϱ c) → saMvP2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (saMvP2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c → a.submodAux_47 T' U real38 c' → c + c' ≤ K.Q ^ 9 →
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60)
def DepSubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π →
    a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SrLam x → a.submodAux_47 (V.val x) (V.valBd2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submodAux_47 (V.val x) (specialisesElim K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def DepForAllDataCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : sm6 (G.DepTight dep (ι → K.C → ℤ)), x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.SubBotBotCases (x.eval V.val) ∧ -A.idlEqP (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.NatDegreeBddDegreeCond_2 a.F ((N : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def DepIntegralEqCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : sm6 (G.DepTight dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.natNeEval2 a.q).intE p = 0 → MatrixDepCond K a.q a.Λ a.F ω p → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.poly2 a.q p (x.eval V.val) ≤ K.J * cPair (L2F.ofLatEl (x.eval V.val)).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift + K.erA 3 * K.J
def DepDist : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : InrD dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.erA 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
def DepForAllDataCond_4 : Prop := ∀ z (x : sm6 (G.DepTight dep (ι → K.C → ℤ))), a.IntLog z → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q → a.matDep2 z (x.eval V.val) ≤ K.erA 2 * K.J
def DepCond_12 : Prop := ∀ z (x : G.DepTight dep (ι → K.C → ℤ)), a.IntLog z → a.SrLam x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond x.y) → -(K.erA 2 * K.J) ≤ a.matDep2 z (V.val x)
def DepSigCond : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.psIdl) (G : ℕ) (g b : ℝ) (s : InrD dep → ℝ≥0), a.IntLog z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → logNorm (u ^ G) = G * logNorm u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if Arithmetic.G.InrD.submatId β = l then 1 else 0) →
  A.B.indepCondNorm a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.erA 2 * K.J
def DepForAllDataCond_3 : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : sm6 (G.DepTight dep (ι → K.C → ℤ))), a.IntLog z → a.IntegralEqLogCond_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllA a.SrLam → x'.ForAllA a.SrLam → saMvP2 x + saMvP2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ ≤ x'.eval V.val →
  A.B.boundCondPrimesLog a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) -
    a.matDep2 z (x.eval V.val) - a.matDep2 0 (x'.eval V.val) + K.erA 2 * K.J
def DepForAllDataCond_2 : Prop := ∀ (𝒲 : List (sm6 (G.DepTight dep (ι → K.C → ℤ)))) (M : A.psIdl), (∀ x ∈ 𝒲, x.ForAllA a.SrLam) → (𝒲.map saMvP2).sum ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∀ M' : A.psIdl, M' ≠ 0 → varLocalHeight M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : FilterPrimesPrimes A n P (mat2 dep × K.C), LocU (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RLat.val (x.eval V.val) -
      RLat.val (x.eval fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E)| ≤ saMvP2 x * (6 / (K.Q : ℝ) ^ 4)
end

def DepCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_4 V
def DepDepCondCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCond_12 V
def ToBlocksCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCond V
def Liouville : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_3 V
def NumRk : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_2 V

def OrderReductionHypothesesDepCond : Prop := ∀ {A : SmMask} (T : FinRules) (K : RealDep A T.n) (s : PPM.UFRep) (m : ℕ),
  E.AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ equivFin2 : List T.V, equivFin2.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ equivFin2) ∧
      ∀ x ∈ E.AtomRulesTh.unifEqRoot T s, x.ForAllA fun i => i.y.1 ∈ equivFin2
structure DepAdmDepData {A : SmMask} {T : FinRules} {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl)
    (e : T.V → T.ι → ℕ) (m₀ : A.psIdl) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ varLocalHeight m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.PrimrecConstCond l
  adm : ∀ v, a.IntLog (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)
  val : ∀ v ∈ equivFin2, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l) * y v l
def DepStdCond_2 : Prop := ∀ {A : SmMask} (T : FinRules) {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ) (M : A.psIdl)
  (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → equivFin2.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → AdmLogSmallMachineData T Q' K.J a.q M y e → ∃ m₀ c, DepAdmDepData a equivFin2 y e m₀ c
def DepOrderReductionHypothesesCond : Prop := ∀ {A : SmMask} (T : FinRules) {K : RealDep A T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PPM.UFRep) (m Q' : ℕ) (M m₀ : A.psIdl) (equivFin2 : List T.V) (y : T.V → T.ι → A.psIdl) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.LamLowDepData → E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → K.Q = 100 * m ^ 3 → M ≠ 0 → NormFinrankDepCond K a.q M →
  AdmLogSmallMachineData T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω) → DepAdmDepData a equivFin2 y e m₀ c → DepForAllDataCond_4 V → DepCond_12 V →
  DepSigCond V → DepForAllDataCond_3 V → ∃ L : E.AtomRulesTh.RelativeAr T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : sm6 (E.AtomRulesTh.RelativeAt T), RLat.val (x.eval L.val) =
      RLat.val ((x.map (G.DepTight.map fun v : E.AtomRulesTh.Pt T => c v.1)).eval V.val)
def DepMatrixCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (P : A.PrA)
  (E : FilterPrimesPrimes A n P (mat2 dep × K.C)) (u : ι → WittVectorSubfieldCarrier P.1), P ∈ K.S.W → LocU (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : mat2 dep → mat2 dep × K.C → WittVectorSubfieldCarrier P.1, IsFrame (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → WittVectorSubfieldCarrier P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → subAux_29 (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = specialisesElim K z s t (b * K.sig) P E
def StdOrderReductionHypothesesCond : Prop := ∀ {A : SmMask} (T : FinRules) (K : RealDep A T.n) (s : PPM.UFRep) (m Q' : ℕ), K.Std →
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → NormFinrankPrimeCond A.F T s m Q' K.J

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M95830 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits NumberField
open Arithmetic.E (PrimesPmin PowSqLe LogScale max18 maxSubmod)

variable {A : SmMask} {n : ℕ}
structure Over (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDiscr A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.real18 = S₀.real18 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ratFuncSubmodule = S₀.ratFuncSubmodule ∧
      S.TrdegOverCondition = S₀.TrdegOverCondition ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def PrimesResCond : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n)
    (ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.A₀.res P) n),
  ColumnAxioms A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, ModuleRealization (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubRead A n,
      Over S₀ S

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M99063 -/
section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExpThry.max5 n * 530) ^ 2
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField Module
open Arithmetic.E (PrimesPmin PowSqLe LogScale max18)

def logFinrank_9 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (logRootDiscr F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev IndicatorEqNumFieldCarrier (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  NumFieldRLeIndicatorEqData F n (U ^ 13) (indicatorEqLog F n (U ^ 13)) (indicatorEq_3 F n)
structure NumFieldDepthCountPminData (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  hLe_4 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * indicator2 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : indicator2 F ≤ U ∧ logFinrank_5 F ≤ t
  size : 4 * indicatorEqLog F n (U ^ 13) ≤ V * J ∧ 0 ≤ logAux_4 F ∧ logRootDiscr F ≤ logFinrank_2 F ∧
    (Q : ℝ) ^ 100 * (logAux_4 F + logFinrank_2 F + indicatorEq_3 F n) ≤ J
  level : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.WidthExpThry.max5 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def insertRange (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        LiftData.cardMembership (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : SmMask} {n : ℕ}
def expLogFinrank (S : SubRead A n) (V U : ℕ) (J t : ℝ) : LiftData A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def insertRangeSubmod (S : SubRead A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : ValEqElimCond A.F) : RealDep A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  hMonEqOne := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realAux_2 := t ^ 2
  realAux_5 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expLogFinrank S V U J t).ρ
  ρ₁ := (expLogFinrank S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure sm22 (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : IndicatorEqNumFieldCarrier A.F n U) (Ω : ValEqElimCond A.F) :
    Prop where
  par : NumFieldDepthCountPminData A.F n Q V U p j₀ J t
  num : PowSqLe S₀ b J t
  facBd : LogScale n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = insertRange p G.r (V * J) G.ℓ t
  elimA3 : FinSupportMonomMvPolyData A 2000

def NumFieldLogFinrankCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  logFinrank_9 (maxConstantFamily n) (constantFamilyComparisonConstant n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ constantFamilyComparisonConstant n m ∧ ∃ V U p j₀ t, NumFieldDepthCountPminData F n (100 * m ^ 3) V U p j₀ J t
def ContainsSpecialLinearCardCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : IndicatorEqNumFieldCarrier F n U),
  NumFieldDepthCountPminData F n Q V U p j₀ J t → (∀ z ∈ insertRange p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def LamExpCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.lamBinEnt ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤
        24 * J ^ 5 ∧ S.algIndepEqZero ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.ratFuncSubmodule ∧ (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def SubmodCond_19 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
      (expLogFinrank S V U J t).FieldEqSubmatrixCond
def SubmodInsertRangeCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ insertRange p G.r (V * J) G.ℓ t, (expLogFinrank S V U J t).Base z
def SubmodCond_21 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  SignVec (expLogFinrank S V U J t) G (6 * n * (p + 1) ^ n)
def LogFinrankSubmodCond : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
      (insertRangeSubmod S Q V U j₀ J t Ω).LamLowDepData
def LogFinrankSubmodCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {S₀ : PrimesPmin A.d₀ n} {S : SubRead A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorEqNumFieldCarrier A.F n U} {Ω : ValEqElimCond A.F}, sm22 S₀ S b C Q V U p j₀ J t G Ω →
  (insertRangeSubmod S Q V U j₀ J t Ω).SubmodLamCond_3 ∧ (insertRangeSubmod S Q V U j₀ J t Ω).CardExpCond
def SlopeEstimate : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (s : PPM.UFRep)
    (m : ℕ) (J : ℝ),
  E.AtomRulesTh.OrderHypotheses T s m → RulesCond T → logFinrank_9 (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCond F T s m (constantFamilyComparisonConstant T.n m) J

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M89658 -/
section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

def HeightTransferCond_5 : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmodDecCond → SubmodSubgroupEquivCond
def HeightTransferCond_21 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodSubgroupEquivCond → BaseLiftCond
def HeightTransferCond_25 : Prop := NumFieldCond_3 → HtTransferA → SubmodFamCond → SubmodCond_15 → SubmodSubgroupEquivCond → BddDeg
def TypCondCardCondCond : Prop := NumFieldCond_3 → NumFieldExpCond_2 → TypCond_2 → SubmodDecCond → SubmodFamCond → PminInjectiveCond →
    MetricSpaceDistCond → SubmodSubgroupEquivCond →
  ElimLogCond
def TypCondCardCondCond_3 : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodCardCond_7 → SubmodSubgroupEquivCond →
    CardCond_9
def CardCondCond_6 : Prop := NumFieldCond_3 → SubmodDecCond → SubmodFamCond → SubmodElimCond → SubmodSubgroupEquivCond → ElimLogCond_2
def TypCondCond : Prop := NumFieldCond_13 → NumFieldCond_7
def TypCondCond_7 : Prop := RankInjOnCond
def TypCondCond_2 : Prop := RankInjOnCond → MatrixMatrixCondCond
def TypCondCond_3 : Prop := TypCond_2 → RankInjOnCond → SubmodIsUnitCond
def TypCondCond_8 : Prop := TypCond_2 → RankInjOnCond → TopBotCond_4
def TypCondCond_4 : Prop := SubmodFamCond → TopBotCond_3
def TypCondCond_10 : Prop := NumFieldCond_3 → SubmodTopCond → RankInjOnCond → SubmodTopCond_3
def TypCondCond_9 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodFamCond → SubmodFamCond_2 → ArithAllDegreesFormCond_12 →
    SubmodIsUnitCond →
  SubmodTopCond_3 →
  SubmodTopCond_2
def TypCondCond_6 : Prop := PrimesSubgroupEquivCond_2
def TypCondCond_5 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodFamCond_2 →
    ArithAllDegreesFormCond_12 →
  MetricSpaceDistCond → SubmodSubgroupEquivCond → RankInjOnCond → TopBotCond_4 → SubmodTopCond_3 → SubmodTopCond_2 → PrimesSubgroupEquivCond_2 →
  TopBotCond_2
def CardCondCond_15 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodFamCond → SubmodFamCond_2 → ArithAllDegreesFormCond_12 →
    SubmodSubgroupEquivCond →
  RankInjOnCond → SubmodIsUnitCond → SubmodTopCond_3 → SubmodTopCond_2 → PrimesSubgroupEquivCond_2 →
  BddDegreeCond_5
def CardCondCond_12 : Prop := NumFieldCond_3 → SubmodDecCond → SubmodFamCond → SubmodSubgroupEquivCond → BaseLiftCond → BddDeg →
    RankInjOnCond → MatrixMatrixCondCond →
  MatrixCondCond_2
def CardCondCond_13 : Prop := NumFieldExpCond_2 → BaseLiftCond → CardCond_9 → RankInjOnCond → TopBotCond_3 → BddDegreeCond_5 →
    MatrixCondCond_2 → BaseCardCond
def CardCondCond_9 : Prop := BaseLiftCond → BddDeg → ElimLogCond → CardCond_9 → ElimLogCond_2 → LiftSingleCond
def CardCondHeightTransferCond_3 : Prop := BaseLiftCond → LiftSingleCond → CardMembershipBaseCond
def CardCondHeightTransferCond_4 : Prop := BaseLiftCond → RankInjOnCond → TopBotCond_3 → TopBotCond_2 → MatrixCondCond_2 → CardSubmodEqCond
def CardCondHeightTransferCond_2 : Prop := CardSubmodEqCond → BaseCardCond → MatrixCondCond_2 → SubmodEqPhaseCond
def CardCondHeightTransferCond : Prop := NumFieldExpCond_2 → RankInjOnCond → TopBotCond_3 → BddDegreeCond_5 → BaseCardCond → SubmodEqPhaseCond →
    MatrixCondCond_2 →
  CardCond_17
def HeightTransferDepCondCond_4 : Prop := HtTransferA → ArithCond_8
def HeightTransferDepCondCond_3 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodDecCond → SubmodLocCond_2 → ArithCond_8 → ArithCond_7
def DepCondCond_25 : Prop := DepMatrixDepCond
def DepCondCond_27 : Prop := NumFieldCond_3 → TypCond_2 → ArithCond_7 → DepMatrixDepCond → SubmodLocCond
def DepCondCond_11 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10
def ArithCondTypCond_2 : Prop := SubmodFamCond → SubmodCardCond_5
def ArithCondTypCond : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → SubmodDecCond → SubmodFamCond_2 → ArithCond_8 → FamDistCond
def HeightTransferCond_6 : Prop := PrimesLocCond
def HeightTransferCond_7 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodCardCond_7 → DepMatrixDepCond → StdSubmodCond
def HeightTransferCond_24 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodTopCond → SubmodSubgroupEquivCond_3
def HeightTransferDepCondCond_2 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → SubmodSubgroupEquivCond_3 →
    StdLogCond
def HeightTransferDepCondCond_6 : Prop := NumFieldCond_3 → HtTransferA → SubmodDecCond → SubmodCond_15 → ArithCond_8 → SubmodSubgroupEquivCond_2
def DepH : Prop := ArithCond_8 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → SubmodSubgroupEquivCond_2 → BlockCopies
def DepCondHeightTransferCond : Prop := PrimesSubCond_2
def DepCondHeightTransferCond_7 : Prop := PrimesSubgroupEquivCond
def DepCondHeightTransferCond_3 : Prop := DepCond_3
def DepCondHeightTransferCond_6 : Prop := DepCond_3 → DepCond_4
def DepCondHeightTransferCond_5 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5
def DepCondHeightTransferCond_4 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5 → DepCond_8
def DepCondHeightTransferCond_2 : Prop := DepCond_3 → StdSubmodCond → SubmodLocCond → BlockCopies → DepStdCond_4
def HeightTransferDepCondCond : Prop := NumFieldCond_3 → HtTransferA → DepCond_3 → ArithCond_8 → StdLogCond → DepStdCond
def DepCondCond_10 : Prop := DepCond_3 → PrimesLocCond → DepPrimesCond
def DepCondCond_9 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → PrimesLocCond →
    DepPrimesCond → DepPrimesCond_4
def DepCondCond_6 : Prop := NumFieldCond_3 → DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_2
def DepCondCond_28 : Prop := PlaceMatrixCond → DepCond_5 → ExplicitInequalitiesCond
def DepCondCond_17 : Prop := DepPrimesCond_4 → ExplicitInequalitiesCond → DepPrimesCond_5
def DepCondCond_4 : Prop := SubmodLocCond_2 → SubgroupEquivCond → ArithCond_8 → DepPrimesCond_4 → DepPrimesCond_2 → DepPrimesCond_5 →
    DepPrimesCond_3
def DepCondCond_7 : Prop := DepCond_3 → DepCond_5 → DepCond_8 → SubmodLocCond → SubmodCardCond_5 → FamDistCond → DepPrimesCond_7
def DepCondCond_2 : Prop := DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_4 → DepPrimesCond_9
def DepCondCond_5 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → DepPrimesCond_6
def DepCondCond_8 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → DepPrimesCond_8
def DepCondCond_3 : Prop := DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_10
def DepCondCond_14 : Prop := TypCond_2 → DepMatrixDepCond → DepSpecialisesElimCond
def DepCondCond_13 : Prop := SubmodLocCond_2 → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → SubmodCardCond_5 →
    FamDistCond → DepMatrixCond_3
def DepCondCond_12 : Prop := SubmodLocCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixCond_4
def DepCondCond_20 : Prop := DepCond_3 → DepCond_5 → StdSubmodCond → ArithCond_7 → SubmodCardCond_5 → FamDistCond → ArithCond_8 →
    DepMatrixCond_4 → DepStdCond_5
def DepCondCond_15 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → ArithCond_8 → DepCond_7
def DepCondCond_19 : Prop := NumFieldCond_3 → DepSubCond_2
def DepCondCond_26 : Prop := NumFieldCond_3 → DepCond_3 → SubmodCardCond_5 → DepSubCond_2 → DepSubCond
def DepCondCond_21 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10 → DepCond_7 → DepSubCond_2 → DepSubgroupEquivCond
def DepCondCond_22 : Prop := NumFieldCond_3 → DepSpecialisesElimCond → DepSubCond → DepSubgroupEquivCond → DepForAllDataCond
def DepCondCond_23 : Prop := SubmodLocCond_2 → ArithCond_8 → ArithCond_7 → DepForAllDataCond → PrimesSubCond_2 → DepIntegralEqCond
def DepCondCond_16 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → DepDist
def DepCondCond_18 : Prop := SubmodLocCond_2 → ArithCond_8 → DepMatrixDepCond → DepForAllDataCond → DepCond_9
def DepCondLiouvilleCond_3 : Prop := DepMatrixDepCond → DepSubCond → DepSubgroupEquivCond → DepDepCondCond
def DepCondLiouvilleCond_6 : Prop := NumFieldExpCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmodSubgroupEquivCond_3 →
    DepMatrixCond_3 →
  DepCond_7 → DepSubCond → DepSubgroupEquivCond →
  ToBlocksCond
def DepCondLiouvilleCond_4 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmodCardCond_5 → FamDistCond → PrimesSubgroupEquivCond →
    DepForAllDataCond →
  DepIntegralEqCond → DepDist →
  Liouville
def DepLiouville : Prop := NumFieldCond_3 → NumFieldExpCond_2 → DepCond_3 → SubmodCardCond_5 → DepSubCond → DepSubgroupEquivCond →
    NumRk
def DepCondLiouvilleCond_9 : Prop := OrderReductionHypothesesDepCond
def DepCondLiouvilleCond_2 : Prop := DepStdCond_2
def DepCondLiouvilleCond_8 : Prop := NumFieldExpCond_2 → OrderReductionHypothesesDepCond → DepOrderReductionHypothesesCond
def DepCondLiouvilleCond_5 : Prop := DepMatrixDepCond → DepMatrixCond_2
def DepCondLiouvilleCond_7 : Prop := OrderReductionHypothesesDepCond → DepStdCond_2 → DepMatrixCond_2 → DepStdCond_3 → DepStdCond_5 →
    DepCond_9 →
  DepDepCondCond → ToBlocksCond → Liouville → NumRk → DepOrderReductionHypothesesCond →
  StdOrderReductionHypothesesCond
def SubmodCondCond_14 : Prop := NumFieldLogFinrankCond_2
def ArithAllDegreesFormCond_19 : Prop := CardMembershipCardCond → ContainsSpecialLinearCardCond_10
def ArithAllDegreesFormCond_21 : Prop := LamExpCond
def CardCondCond_10 : Prop := LamExpCond → SubmodCond_19
def ArithAllDegreesFormCond_51 : Prop := NumFieldPrimesCond → ContainsSpecialLinearCardCond_10 → LamExpCond → SubmodInsertRangeCond
def CardCondCond_8 : Prop := LamExpCond → SubmodCond_19 → SubmodInsertRangeCond → CardMembershipBaseCond → SubmodCond_21
def ArithAllDegreesFormCond_36 : Prop := NumFieldExpCond_2 → LamExpCond → LogFinrankSubmodCond
def ArithAllDegreesFormCond_46 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → BaseLiftCond → CardCond_17 → LamExpCond →
    SubmodCond_19 →
  SubmodInsertRangeCond → SubmodCond_21 →
  LogFinrankSubmodCond_2

/-- 将 finish、liouvilleAux_54 等组织成一组数据。 -/
structure BirationalData : Prop where
  finish : HeightTransferCond_5
  liouvilleAux_54 : HeightTransferCond_21
  liouvilleAux_50 : HeightTransferCond_25
  liouvilleAux_65 : TypCondCardCondCond
  liouvilleAux_70 : TypCondCardCondCond_3
  liouvilleAux_47 : CardCondCond_6
  liouvilleAux_53 : TypCondCond
  codeEquivFin : TypCondCond_7
  liouvilleAux_68 : TypCondCond_2
  swapAt : TypCondCond_3
  liouvilleAux_58 : TypCondCond_8
  hflatCharZero : TypCondCond_4
  liouvilleAux_66 : TypCondCond_10
  liouvilleAux_69 : TypCondCond_9
  liouvilleAux_31 : TypCondCond_6
  hMap_30 : TypCondCond_5
  liouvilleAux_64 : CardCondCond_15
  liouvilleAux_51 : CardCondCond_12
  liouvilleAux_55 : CardCondCond_13
  liouvilleAux_61 : CardCondCond_9
  liouvilleAux_46 : CardCondHeightTransferCond_3
  liouvilleAux_62 : CardCondHeightTransferCond_4
  liouvilleAux_60 : CardCondHeightTransferCond_2
  liouvilleAux_56 : CardCondHeightTransferCond
  arithmeticCond : HeightTransferDepCondCond_4
  liouvilleAux_2 : HeightTransferDepCondCond_3
  liouvilleAux_6 : DepCondCond_25
  liouvilleAux_26 : DepCondCond_27
  liouvilleAux_9 : DepCondCond_11
  liouvilleAux_5 : ArithCondTypCond_2
  liouvilleAux_3 : ArithCondTypCond
  liouvilleAux_13 : HeightTransferCond_6
  liouvilleAux_45 : HeightTransferCond_7
  liouvilleAux_29 : HeightTransferCond_24
  liouvilleAux_17 : HeightTransferDepCondCond_2
  liouvilleAux_67 : HeightTransferDepCondCond_6
  exMatDiagonal : DepH
  upperBound : DepCondHeightTransferCond
  linearIndependentFintypeCardLe : DepCondHeightTransferCond_7
  liouvilleAux : DepCondHeightTransferCond_3
  liouvilleAux_38 : DepCondHeightTransferCond_6
  liouvilleAux_4 : DepCondHeightTransferCond_5
  liouvilleAux_12 : DepCondHeightTransferCond_4
  liouvilleAux_41 : DepCondHeightTransferCond_2
  pointRep : HeightTransferDepCondCond
  liouvilleAux_14 : DepCondCond_10
  liouvilleAux_15 : DepCondCond_9
  liouvilleAux_11 : DepCondCond_6
  denDom : DepCondCond_28
  liouvilleAux_16 : DepCondCond_17
  liouvilleAux_40 : DepCondCond_4
  liouvilleAux_42 : DepCondCond_7
  liouvilleAux_36 : DepCondCond_2
  liouvilleAux_34 : DepCondCond_5
  liouvilleAux_39 : DepCondCond_8
  liouvilleAux_37 : DepCondCond_3
  liouvilleAux_32 : DepCondCond_14
  liouvilleAux_19 : DepCondCond_13
  liouvilleAux_33 : DepCondCond_12
  liouvilleAux_22 : DepCondCond_20
  liouvilleAux_20 : DepCondCond_15
  liouvilleAux_35 : DepCondCond_19
  liouvilleAux_8 : DepCondCond_26
  liouvilleAux_7 : DepCondCond_21
  liouvilleAux_10 : DepCondCond_22
  liouvilleAux_21 : DepCondCond_23
  corner : DepCondCond_16
  liouvilleAux_23 : DepCondCond_18
  liouvilleAux_27 : DepCondLiouvilleCond_3
  congruence : DepCondLiouvilleCond_6
  liouville : DepCondLiouvilleCond_4
  reduction : DepLiouville
  liouvilleAux_28 : DepCondLiouvilleCond_9
  othersAux : DepCondLiouvilleCond_2
  liouvilleAux_24 : DepCondLiouvilleCond_8
  liouvilleAux_25 : DepCondLiouvilleCond_5
  liouvilleAux_43 : DepCondLiouvilleCond_7
  liouvilleAux_52 : SubmodCondCond_14
  liouvilleAux_18 : ArithAllDegreesFormCond_19
  liouvilleAux_30 : ArithAllDegreesFormCond_21
  liouvilleAux_57 : CardCondCond_10
  liouvilleAux_63 : ArithAllDegreesFormCond_51
  liouvilleAux_49 : CardCondCond_8
  liouvilleAux_48 : ArithAllDegreesFormCond_36
  liouvilleAux_59 : ArithAllDegreesFormCond_46

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

/- P.M89280 -/
section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod

def HeightTransferCond_16 : Prop := NumFieldPrimesCond → NumFieldCond_3
def HeightTransferCond_22 : Prop := NumFieldExpCond_2
def HeightTransferCond : Prop := NumFieldCond_3 → HtTransferA
def HeightTransferCond_23 : Prop := ArithAllDegreesFormCond_12
def HeightTransferCond_8 : Prop := TypCond_2
def HeightTransferCond_11 : Prop := SubmodDecCond
def HeightTransferCond_14 : Prop := SubmodFamCond
def HeightTransferCond_15 : Prop := SubmodElimCond
def HeightTransferCond_26 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodFamCond_2
def HeightTransferCond_9 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodDecCond → SubmodCardCond_7
def HeightTransferCond_12 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → PminInjectiveCond
def HeightTransferCond_13 : Prop := NumFieldCond_3 → TypCond_2 → PminInjectiveCond → SubmodTopCond
def HeightTransferCond_10 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodLocCond_2
def HeightTransferCond_19 : Prop := SubmodLocCond_4
def HeightTransferCond_27 : Prop := NumFieldCond_3 → HtTransferA → SubmodLocCond_4 → SubgroupEquivCardCond
def HeightTransferCond_20 : Prop := HtTransferA → SubgroupEquivCardCond → SubgroupEquivCond
def HeightTransferCond_18 : Prop := PlaceMatrixCond
def HeightTransferCond_17 : Prop := TypCond_2 → SubmodDecCond → SubmodCond_15
def TypCondCardCondCond_2 : Prop := MetricSpaceDistCond
def HeightTransferDepCondCond_5 : Prop := CardMembershipCardCond
def ArithAllDegreesFormCond_35 : Prop := NumFieldPrimesCond → PrimesResCond

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open scoped NumberField BigOperators
open NumberField Arithmetic.modularCard

namespace NumFieldExpCond_2

variable {F : Type} [Field F] [NumberField F]

theorem logNonneg_56 (t : ℝ) : 0 ≤ Real.log (max 1 t) :=
  Real.log_nonneg (le_max_left _ _)

theorem maxPos_4 (t : ℝ) : 0 < max 1 t :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem logIffMax (t X : ℝ) : Real.log (max 1 t) ≤ X ↔ max 1 t ≤ Real.exp X :=
  Real.log_le_iff_le_exp (maxPos_4 t)

theorem maxBound_14 {a b : ℝ} (hb : 0 ≤ b) : max 1 (a * b) ≤ max 1 a * max 1 b :=
  max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) hb (maxPos_4 a).le)

theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  unfold varLocalHeight
  rw [← Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
  refine Real.log_le_log (maxPos_4 _) ?_
  push_cast
  exact (max_le_max le_rfl (house_mul_le _ _)).trans (maxBound_14 (house_nonneg _))

/-- 给出 varLocalHeight (x + y) 的上界。 -/
theorem addLeMax_9 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ varLocalHeight x + varLocalHeight y + 1 := by
  unfold varLocalHeight
  have hA := le_max_left 1 (house (x : F))
  have hB := le_max_left 1 (house (y : F))
  have ha := le_max_right 1 (house (x : F))
  have hb := le_max_right 1 (house (y : F))
  have hle : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * (max 1 (house (x : F)) * max 1 (house (y : F))) := by
    push_cast
    refine max_le (by nlinarith) ((house_add_le _ _).trans (by nlinarith))
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
    linarith
  calc Real.log (max 1 (house ((x + y : 𝓞 F) : F)))
      ≤ Real.log (2 * (max 1 (house (x : F)) * max 1 (house (y : F)))) :=
        Real.log_le_log (maxPos_4 _) hle
    _ = Real.log 2 + (Real.log (max 1 (house (x : F))) + Real.log (max 1 (house (y : F)))) := by
        rw [Real.log_mul two_ne_zero (mul_pos (maxPos_4 _) (maxPos_4 _)).ne',
          Real.log_mul (maxPos_4 _).ne' (maxPos_4 _).ne']
    _ ≤ _ := by linarith

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  unfold varLocalHeight
  push_cast
  simp only [house, map_neg, norm_neg]

theorem normHouse (x : F) :
    |Algebra.norm ℚ x| ≤ house x ^ Module.finrank ℚ F := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← InfinitePlace.prod_eq_abs_norm x]
  gcongr with w
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house _ _

theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (logNonneg_56 _) (Nat.cast_nonneg _)

theorem finrankFinrankPosLe (x : 𝓞 F) : logNorm x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  unfold logNorm Arithmetic.intHt varLocalHeight
  rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
  refine Real.log_le_log (maxPos_4 _) (max_le (one_le_pow₀ (le_max_left _ _)) ?_)
  have hn : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ((|Algebra.norm ℚ (x : F)| : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]
    push_cast
    rfl
  rw [hn]
  exact (normHouse (x : F)).trans
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _)

theorem arithmeticLeMax {x y : 𝓞 F} (hy : y ≠ 0) (hxy : x ∣ y) : logNorm x ≤ logNorm y := by
  obtain ⟨z, rfl⟩ := hxy
  have hz : z ≠ 0 := right_ne_zero_of_mul hy
  have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 hz
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  unfold logNorm Arithmetic.intHt
  refine div_le_div_of_nonneg_right (Real.log_le_log (maxPos_4 _) (max_le_max le_rfl ?_))
    (Nat.cast_nonneg _)
  rw [map_mul, Int.cast_mul, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) h1

theorem mulBoundAux_99 (N : ℤ) {X : ℝ} (hX : 0 ≤ X) (hN : |(N : ℝ)| ≤ Real.exp X) :
    varLocalHeight (N : 𝓞 F) ≤ X := by
  have hc : ((N : 𝓞 F) : F) = (N : F) := map_intCast (algebraMap (𝓞 F) F) N
  unfold varLocalHeight
  rw [logIffMax, hc, house_intCast]
  exact max_le (Real.one_le_exp hX) (by exact_mod_cast hN)

theorem logFinrankNonneg : 0 ≤ logFinrank_2 F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold logFinrank_2 logRootDiscr
  exact add_nonneg (by positivity) (div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _))

theorem sumLeLog {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ} (hX : 0 ≤ X)
    (hf : ∀ i, varLocalHeight (f i) ≤ X) : varLocalHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) := by
  have hi : ∀ i, house (f i : F) ≤ Real.exp X := fun i =>
    (le_max_right _ _).trans ((logIffMax _ _).1 (hf i))
  have hs : house ((∑ i, f i : 𝓞 F) : F) ≤ Fintype.card ι * Real.exp X := by
    push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  have he := Real.one_le_exp hX
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  unfold varLocalHeight
  calc Real.log (max 1 (house ((∑ i, f i : 𝓞 F) : F)))
      ≤ Real.log ((Fintype.card ι + 1) * Real.exp X) :=
        Real.log_le_log (maxPos_4 _) (max_le (by nlinarith) (by nlinarith))
    _ = X + Real.log (Fintype.card ι + 1) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos X).ne', Real.log_exp, add_comm]

theorem prodLeCard {ι : Type} [Fintype ι] (f : ι → 𝓞 F) {X : ℝ}
    (hf : ∀ i, varLocalHeight (f i) ≤ X) : varLocalHeight (∏ i, f i) ≤ Fintype.card ι * X := by
  classical
  have key : ∀ s : Finset ι, varLocalHeight (∏ i ∈ s, f i) ≤ s.card * X := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 := mulBoundAux_99 (F := F) 1 le_rfl (by simp)
      rw [Int.cast_one] at h1
      simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using h1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      push_cast
      linarith [mulLeAdd_4 (f a) (∏ i ∈ s, f i), hf a]
  simpa using key Finset.univ

end NumFieldExpCond_2

open NumFieldExpCond_2 in
theorem logNonnegMulBound : HeightTransferCond_22 := by
  intro F _ _ x y
  exact ⟨logNonneg_3 x, finrankFinrankPosLe x, mulLeAdd_4 x y, addLeMax_9 x y, houseCanonicalEmbeddingEq x,
    fun hy hxy => arithmeticLeMax hy hxy, fun N X hX hN => mulBoundAux_99 N hX hN,
    logFinrankNonneg, fun f X hX hf => ⟨sumLeLog f hX hf, prodLeCard f hf⟩⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

section

open scoped NNReal BigOperators
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA

private theorem mulGt_38 {g : Nat.Primes → ℝ} {X : ℝ} (h : PrimePadicValNatCond g X) {k : ℝ}
    (hk : 0 ≤ k) : PrimePadicValNatCond (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem arithmeticAllDegreesForm_51 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : PrimePadicValNatCond g X) (hX : X ≤ X') :
    PrimePadicValNatCond g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

/-- 清除分母后证明条件 HeightTransferCond。 -/
theorem oneBoundBddDegree : HeightTransferCond := by
  intro mk A n S y y' hy hy'
  obtain ⟨xEqZero, ly, algMap8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  have hc := S.bGt.nonneg
  have hR : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
  have hη := S.hValuePos_2
  obtain ⟨hcol, hdist, hip⟩ := S.bGt.box.box y y' S.ratFuncSubmodule S.one_le xEqZero closeA ly hHy_3
  have D0Aux := A.valNonneg4 xEqZero
  have hSubtypeDistinct_4 := A.valNonneg4 closeA
  have hBoxEq_7 := A.valNonneg4 (xEqZero.box closeA)
  have diffExp : Real.log (2 * S.ratFuncSubmodule) ≤ 2 * S.ratFuncSubmodule :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmgAux : S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.lamBinEnt := by
    calc S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.c₀ * S.ratFuncSubmodule * (2 * S.ratFuncSubmodule) := by gcongr
      _ = S.lamBinEnt := by rw [SubRead.lamBinEnt]; ring
  have hLeTransEq_16 : 0 ≤ S.lamBinEnt := by rw [SubRead.lamBinEnt]; positivity
  have hX : PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y y') (2 * S.TrdegOverCondition + S.lamBinEnt) := arithmeticAllDegreesForm_51 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h8Aux : 0 < 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).hMulGt hdist (mulGt_38 hX (k := 8 * S.ratFuncSubmodule) (by positivity)) h8Aux
  have m₃ := (mk S).hMulGt hip (mulGt_38 hX (k := 4 * S.ratFuncSubmodule) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEnt)) / (8 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEnt) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEnt)) / (4 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEnt) / S.η := by
      field_simp
    rw [e₈, e₄, SubRead.lamBinEntropy_2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt h8Aux.le
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [RMA.cPair, SmMask.res3] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hTraceIntermediateField]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits

variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private lemma sumEq_358 (S : SubRead A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
      n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

/-- 给出 singleLe S c c 的上界。 -/
private lemma sumBound_26 (S : SubRead A n) (c : σ × Fin n → ℝ) :
    singleLe S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : singleLe S c c ≤
      ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold singleLe
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleImpl : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
        mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleImpl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleImpl hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sumEq_358 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma powLeSum_4 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) :
    valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := sumBound_26 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

private lemma sumBound_107 (S : SubRead A n) (a : σ × Fin n → ℝ≥0) :
    valLtOne S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.hValueNonneg_3
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤
      (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : valLtOne S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (powLeSum_4 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma valueEqZero_808 (S : SubRead A n) (a : σ × Fin n → ℝ≥0) : valLtOne S a a = 0 := by
  simp [valLtOne, singleLe]

theorem sumBound_35 : HeightTransferCond_23 := fun S _ _ _ a b =>
  ⟨powLeSum_4 S a b, sumBound_107 S a, valueEqZero_808 S a⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF RMA

/-- 逐步推得条件 HeightTransferCond_26。 -/
theorem hyHR : HeightTransferCond_26 := by
  intro parAux_21 hTr hEvalGtElim A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := parAux_21 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.cardAux_4 (L.and (L.and hR hR') (hTr S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.reduceFil P y') (S.mvPEqEval w b P E) ≤ e' := h2.2 E hE
  have heAux : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hEvalGtElim S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, charZeroSubEqZero, hgam⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.rkBd P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hENNRealGt : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have sqrtLog_7 : |radius y - valLtOne S a 0| ≤ e := by
    rw [← A.res3 P y, ← hna]
    exact (key _ _).trans d1
  have spanUniv_33 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.mvPEqEval w u P E).mom1 = 0 →
      dist (A.reduceFil P x) (S.mvPEqEval w u P E) ≤ c → |x.mom1| ≤ c := fun x c u hu hx => by
    have t := L2F.subLeDist2 hENNRealGt (A.reduceFil P x) (S.mvPEqEval w u P E)
    rw [A.resE2, hu, sub_zero] at t
    exact t.trans hx
  have hymImpl := spanUniv_33 y e a charZeroSubEqZero d1
  have hMEq_2 := spanUniv_33 y' e' b hmb d2
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (A.distBd3 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, sqrtLog_7, hymImpl⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.mvPEqEval w a P E) (S.mvPEqEval w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hMatrixBoundEq_2 := A.matBd4 P y y'
    rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric), ← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.mvPEqEval w b P E)
    have i2A := matLeDist2 (S.mvPEqEval w b P E) (A.reduceFil P y) (S.mvPEqEval w a P E)
    rw [matE (S.mvPEqEval w b P E) (A.reduceFil P y), matE (S.mvPEqEval w b P E) (S.mvPEqEval w a P E), hnb] at i2A
    rw [A.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.mvPEqEval w b P E) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have maxLeMaxRightMap : e' * radius y ≤ e' * (valLtOne S a 0 + e) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 sqrtLog_7).2]) heAux
    have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hymImpl hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    have hValGtPS := abs_le.1 hprodA
    rw [abs_le]
    constructor <;> nlinarith [j1A.1, j1A.2, j2A.1, j2A.2, hValGtPS.1, hValGtPS.2]
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, A.res9, ← A.resE2 P y]
      rfl
    have hz : (S.mvPEqEval w a P E).negShift = S.mvPEqEval w a P E := by
      rw [show (S.mvPEqEval w a P E).negShift = (S.mvPEqEval w a P E).shift (-(S.mvPEqEval w a P E).mom1) from rfl, charZeroSubEqZero,
        neg_zero]
      simp
    rw [← A.res3 P y.negShift, hc, ← hna, ← hz]
    exact (key _ _).trans ((L2F.distBd2 hENNRealGt _ _).trans d1)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0

theorem triDistTriangle : TypCondCardCondCond_2 := by
  intro X _ _ _ y z r e hr hd tendstoGtAtTop he
  have triA : radius y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [intIoi, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [intIoi, val3, mat4, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - radius y / 2) * (e ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - radius y), sq_nonneg (e ^ 2 / r)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
end

/- P.M55057 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.StrongSwapTheory
open APF APF.Ultralimits RMA
open Arithmetic.E.UFRep (SmLiftH)

section Cone
variable {X : Type*} [MetricSpace X] [RMA X] [CAT0 X]

theorem distNonpos_2 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) : dist h (APF.RMA.box (c • z) V) ≤ 0 := by
  have hy := matBd h (c • z) V
  rw [matE2] at hy
  have hn := powEqMat (c • z) V
  rw [val3, mat4] at hn
  have hsq : dist h V ^ 2 ≤ (c * radius z) ^ 2 := pow_le_pow_left₀ dist_nonneg hDistLeMul 2
  rw [intIoi] at hsq
  have hd := intIoi h (APF.RMA.box (c • z) V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (APF.RMA.box (c • z) V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := (APF.RMA.box (c • z) V))]

theorem distEqMul_6 {z V : X} {κ : ℝ}
    (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := intIoi V ((2 : ℝ≥0) • z)
  rw [val3, matE2, ← matEqPow, matE V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← hVV]
  ring_nf

theorem distBound_163 (z V : X) (c : ℝ≥0) :
    dist (APF.RMA.box (c • z) V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← add5 c 2 z]
  simpa using distBd (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem distLeMul_47 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (botAux_2 : (c + 2) * radius z ^ 2 - κ ≤ cPair h z) (hDistLeMul : dist h V ≤ c * radius z)
    (hzV : cPair z V = 2 * radius z ^ 2 - κ) (hVV : cPair V V + 4 * radius z ^ 2 - 4 * cPair z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (APF.RMA.box (c • z) V) + dist (APF.RMA.box (c • z) V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        (add_le_add) (distNonpos_2 botAux_2 hDistLeMul hzV) (distBound_163 z V c)
    _ = √(2 * κ) := by rw [zero_add, distEqMul_6 hVV]

omit [CAT0 X] in
theorem distEqMul_4 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * radius x := by
  have h := RMA.dist_smul_smul_eq_abs_sub c 1 x
  rw [one_smul] at h
  rw [h, RMA.radius, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : ResGeo.ResGG p)

theorem consAux_34 {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalE7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = (APF.RMA.box a b) := by
  classical
  have h01Aux : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalE7
  refine (ResGeo.offRangeEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvAux
    rcases hvAux with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v hvAux hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hvAux
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResGeo.injInjEq p _ s h01Aux).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem distBound_164 {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalE7 p N z s) (evalE7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalE7
  refine (ResGeo.distBd8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem distLeSucc (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : WittVectorSubfieldCarrier p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1)) ≤
      ∑ v : Fin k, radius (u v.succ.succ) := by
  have hK : Function.Injective (fun v => oneCl (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pair27 := consAux_34 W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s)) (APF.RMA.box (u 0) (u 1))
      = dist (evalE7 p (fun v => oneCl (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalE7 p (fun v => oneCl (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pair27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RMA.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RMA.radius]

end Strong

section TruncCarrier
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem topEq_36 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    matrixAux_31 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [matrixAux_31]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem topEq_33 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : matrixAux_31 top bot c w α l = w α l := by
  simp [matrixAux_31, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem fEqG_17 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (hotherImpl : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact hotherImpl α h h'

omit [Fintype B] [DecidableEq σ] in
def extendBot (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem extendBotEqD {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    extendBot bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem extendBotEqOne {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    extendBot bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def botTop (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  matrixAux_31 bot top (fun _ => 1) (submodEqCard (extendBot bot (y - x)) (matrixAux_31 top bot (fun _ => x) w))

theorem botTopEq {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : botTop top bot x y w α l = w α l := by
  rw [botTop, topEq_33 _ _ _ h', submodEqCard, extendBotEqOne _ h',
    one_mul, topEq_33 _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (disjointSpan : ∀ β β', top β ≠ bot β')
include ht disjointSpan

theorem botTopEqTop (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [botTop, topEq_33 _ _ _ (fun β' => (disjointSpan β β').symm), submodEqCard,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), one_mul, topEq_36 ht]

include hb in
theorem botTopEqTop_2 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    botTop top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [botTop, topEq_36 hb, submodEqCard, submodEqCard, extendBotEqD hb,
    extendBotEqOne _ (fun β' => (disjointSpan β β').symm), topEq_36 ht,
    topEq_33 _ _ _ (fun β' => disjointSpan β' β)]
  ring

end TruncCarrier

section Swap
variable {σ B : Type} {top bot : B → σ}

def extendTop (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem extendTopEqBot (ht : Function.Injective top) (β : B) :
    extendTop top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem extendTopEqTop (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (β : B) : extendTop top bot (bot β) = top β := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => disjointSpan β' β e, hb.extend_apply]

theorem extendTopEq {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    extendTop top bot α = α := by
  rw [extendTop, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem involutiveExtendTop (ht : Function.Injective top) (hb : Function.Injective bot)
    (disjointSpan : ∀ β β', top β ≠ bot β') : Function.Involutive (extendTop top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [extendTopEqBot ht, extendTopEqTop hb disjointSpan]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [extendTopEqTop hb disjointSpan, extendTopEqBot ht]
  simp only [not_exists] at h h'
  rw [extendTopEq h h', extendTopEq h h']

theorem botTopEq_2 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    botTop top bot x y w ∘ extendTop top bot = botTop top bot y x w := by
  refine fEqG_17 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, extendTopEqBot ht, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEqTop hb disjointSpan, botTopEqTop_2 ht hb disjointSpan,
      botTopEqTop ht disjointSpan]
  · funext l
    simp only [Function.comp_apply, extendTopEq h h', botTopEq _ _ _ h h']

end Swap

section Frames
variable {A : SmMask} {𝒜 σ : Type} (P : A.PrA)

theorem isUnitCoeff_2 {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCond_2 P (submodEqCard u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := ResGeo.PFC P.1))
  unfold MatrixCond_2 IsFrame at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [submodEqCard, WittVector.mul_coeff_zero, Units.smul_def]

theorem isUnitExtendBot {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.psIdl}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (extendBot bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [extendBotEqD hb]
  · rw [extendBotEqOne _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem matrixEq_499 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (disjointSpan : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.psIdl) (Q c : A.psIdl)
    (t : WittVectorSubfieldCarrier P.1) (h : P.2 Q * t = P.2 c) :
    matrixAux_83 top bot t (Matrix.of fun α l => P.2 (submodEqCard (extendBot bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (submodEqCard (extendBot bot Q) (matrixAux_31 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixAux_83, matrixAux_31, submodEqCard, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : SubRead A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem contUnitEq {P : A.PrA} (hP : P ∈ S.W) {E : FilterPrimesPrimes A n P 𝒜}
    (valE2 : LocU fun ω α => E α ω) {w : σ → 𝒜 → A.psIdl} {u : σ → A.psIdl} (hw : MatrixCond_2 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.mvPEqEval (submodEqCard u w) a P E = S.mvPEqEval w a P E := by
  have e := (S.cont P hP).matNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) valE2
    hw hu
  simp only [SubRead.mvPEqEval, submodEqCard, map_mul]
  exact e

end Frames
theorem isUnitAux_20 {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittVectorSubfieldCarrier p) - (b : WittVectorSubfieldCarrier p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (ResGeo.PFC p) (a : ZMod p) =
      algebraMap (ZMod p) (ResGeo.PFC p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (ResGeo.PFC p)).injective e'

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.StrongSwapTheory
end
end

/- P.M38946 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open APF.ResGeo (PFC)

section WittVan

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def MatrixCond_33 (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def ArithAllDegreesFormCond_86 (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma matrixMulAssoc {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab aMemB) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma matrixMulAssoc_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (aMemB : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab aMemB)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma matrixCondMatrix_3 {s : Finset σ} {g : Matrix σ σ R} (hg : MatrixCond_33 s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : MatrixCond_33 s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma matrixTransvection_5 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithAllDegreesFormCond_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithAllDegreesFormCond_86 o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma matrixTransvection_7 {o : σ → ℕ} {g : Matrix σ σ R} (hg : ArithAllDegreesFormCond_86 o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : ArithAllDegreesFormCond_86 o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma matrixEqDet_2 {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma matrixEqDet {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

/-- 用反证法证明 Q g。 -/
private lemma pushNotAux_4 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (hminAux : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : MatrixCond_33 s g) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases hkkImpl : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkkImpl)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have aMemB : o k ≤ o i := hminAux i hmem
    apply matrixMulAssoc hT hmul (Ne.symm hik) aMemB 1
    refine H _ (matrixCondMatrix_3 hg hk _ _)
      (by rw [matrixEqDet_2 (Ne.symm hik)]; exact hd)
      (matrixTransvection_5 ho aMemB _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkkImpl, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ hkkImpl)

omit [Field K] in
/-- 在给定条件下推出 Q g。 -/
private lemma matrixMatrixCond {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  -- 对 t 作归纳，分别处理初始情形与归纳步骤。
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho hkkImpl h0 => H g hg hd ho hkkImpl fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjtAux ih =>
    intro g hg hd ho hkkImpl h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho hkkImpl fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have aMemB : o k ≤ o j := ho k j hz.2
    apply matrixMulAssoc_3 hT hmul (Ne.symm hz.1) aMemB (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [matrixEqDet (Ne.symm hz.1)]; exact hd)
      (matrixTransvection_7 ho aMemB _) (by rw [hcol _ _ (Ne.symm hz.1), hkkImpl]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          (add_zero)]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hkkImpl, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
/-- 分情况证明 Q g。 -/
private lemma updateInverse {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, MatrixCond_33 (s.erase k) g → IsUnit g.det → ArithAllDegreesFormCond_86 o g → Q g)
    (g : Matrix σ σ R) (hg : MatrixCond_33 s g) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with hSubEqD
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with measurableEquivPiFinSuccAbove
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : MatrixCond_33 (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have hdetAux : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have hresp : ArithAllDegreesFormCond_86 o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows hdetAux hresp)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

/-- 用归纳法证明 Q g。 -/
private theorem matrixMatrixCond_3 {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : ArithAllDegreesFormCond_86 o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, MatrixCond_33 s g → IsUnit g.det → ArithAllDegreesFormCond_86 o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | hNeA
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, hminAux⟩ := s.exists_min_image o hNeA
    refine pushNotAux_4 hT hmul φ hφ hk hminAux (fun g hg hd ho hu => ?_) g hg hd ho
    refine matrixMatrixCond hT hmul hk hu (fun g hg hd ho hkkImpl hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact updateInverse hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (hkkImpl ▸ hu) hr

end WittVan

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma wittVectorConstantCoeff_2 {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (WittVectorSubfieldCarrier p)}
    (hG : IsUnit G.det) {M : Matrix σ B (WittVectorSubfieldCarrier p)} (hM : IsFrame M) : IsFrame (G * M) := by
  let φ : WittVectorSubfieldCarrier p →+* PFC p := WittVector.constantCoeff
  have hc : ∀ x : WittVectorSubfieldCarrier p, x.coeff 0 = φ x := fun _ => rfl
  have hIsUnitEqBy_4 : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have hLinearIndependentEqHM : LinearIndependent (PFC p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hLinearIndependentEqHM)
  have h := (Matrix.linearIndependent_rows_of_isUnit hIsUnitEqBy_4).map' _ hinj
  unfold IsFrame
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

/-- 分情况证明 ξ Z (G * M) a = ξ Z M a。 -/
private theorem mulEq_139 {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}
    (hξ : BaseSubmodZModBotData ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → MSS → ZMod (p ^ n)) (hZImpl : LocU fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (hlev : ∀ α γ, o α ≤ o γ → ∀ m, subMemL (fun j => a (α, j)) m ≤ subMemL (fun j => a (γ, j)) m)
    (G : Matrix σ σ (WittVectorSubfieldCarrier p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)) (hM : IsFrame M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (WittVectorSubfieldCarrier p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p), IsFrame M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : WittVectorSubfieldCarrier p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc aMemB
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : WittVectorSubfieldCarrier p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.mvPDvdEval Z M a b c 0 x hbc hZImpl hM fun m => hlev b c aMemB m
  have hD : ∀ d : σ → WittVectorSubfieldCarrier p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d hZImpl hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (wittVectorConstantCoeff_2 hh.1 hM), hh.2 M hM]⟩
  exact (matrixMatrixCond_3 hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

/-- 分情况证明条件 TypCondCond_2。 -/
theorem matrixMulApply_4 : TypCondCond_2 := by
  intro hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho hdetAux hg
  have hmapAux : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdetAux
  have hMapRingHomEq : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have hlev : ∀ α γ, o α ≤ o γ → ∀ m,
      subMemL (fun j : Fin n => cardIffValEq o (α, j)) m ≤ subMemL (fun j : Fin n => cardIffValEq o (γ, j)) m := by
    intro α γ hαγ m
    rw [(hAdjoinEqBy_2 S o ho).2.2.1 α m, (hAdjoinEqBy_2 S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold MatrixCond_2
    rw [hmapAux]
    exact wittVectorConstantCoeff_2 hG hw
  · unfold SubRead.mvPEqEval
    rw [hmapAux]
    exact mulEq_139 (S.cont P hP).matNeZero E hE (cardIffValEq o) o hlev _ hG hMapRingHomEq _ hw

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0

namespace TopBotCond_2
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 将 weight、range 等组织成一组数据。 -/
structure NumHt (L : LiftData A n) (K k : ℕ) : Prop where
  weight : (k : ℝ) = 2 + K / 2 ∧ k ≤ K + 2 ∧ K + 2 ≤ L.U ^ 13 ∧ 4 ≤ L.ρ
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ (L.U : ℝ) ^ 13 ≤
      Real.exp L.x ∧ 1 ≤ L.x ∧ L.x ≤ L.J
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π
  height : 0 ≤ L.h ∧ 0 ≤ L.logA ∧ L.h ≤ L.top ∧
      (∀ D c : ℝ, 4 * |D| ≤ L.U * L.J → c ≤ L.U → L.S.κ * D + c * L.logA + c * L.h ≤ L.top) ∧
    (((K + 2 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (K + 2) L.ρ (K + 2) +
        (((K + 2 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ L.h ∧
    k * L.top + logAux_6 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top ∧
    k * ((L.U : ℝ) ^ 32 * L.top) ≤ L.S.TrdegOverCondition ∧ 4 * L.top ≤ (L.U : ℝ) ^ 32 * L.top
  lamBinEntropy_2 : 2 * (2 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top)) / L.S.η +
      ((K + 2 : ℕ) * (2 * (5 * L.J)) + 2 * L.J) ≤ L.μ₁ ∧
    4 * L.J ≤ L.μ₁ ∧ L.S.lamBinEntropy_2 ≤ L.μ₁ ∧ 2 * (L.U * L.μ₁) < L.S.card
  placeForm : 1 ≤ L.ε ∧ 4 * ((K + 2 : ℕ) * L.ρ) * L.S.η ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * (L.U * L.S.κ)) ≤
      k * (L.ε / 2)
  norm : ∀ r : ℝ, 0 ≤ r → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ L.U * L.S.κ → 2 * (L.U * L.ε) ≤ r ∧
      r + L.U * L.ε ≤ L.U * L.S.lam ∧
    (L.S.lam : ℝ) ^ 2 / L.U ≤ r ^ 2 ∧ 2 * L.J * (2 * r ^ 2) ≤ 2 * L.top
  small : K * (L.U * L.ε) ^ 2 + L.U * L.S.lam * (20 * (L.U * L.ε)) + (L.S.lam : ℝ) ^ 2 /
      (L.U : ℝ) ^ 3 ≤
    (L.S.lam : ℝ) ^ 2 / L.U / 10 ∧ 4 * ((K : ℝ) + 2) + 1 ≤ L.U * L.ε

set_option maxHeartbeats 1000000 in
/-- 清除分母后证明 NumHt L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6)。 -/
theorem addLtCard (h : L.FieldEqSubmatrixCond) : NumHt L (8 * L.U ^ 6) (2 + 4 * L.U ^ 6) := by
  obtain ⟨⟨u, -, -⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, -⟩, lamBinEnt, ⟨l₁, l₂, l₃, l₄⟩, ⟨-, -, pr, -⟩,
      ⟨sz, -, H1, x⟩, ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 6 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 6 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 6 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have algMap6 : ((2 + 4 * L.U ^ 6 : ℕ) : ℝ) = 2 + 4 * (L.U : ℝ) ^ 6 := by push_cast; ring
  have lieAux_5 : 4 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 7 := by linarith [rkEqSm (show 6 < 7 by norm_num), one 6]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 6]
  have mU : ∀ {i : ℕ}, 7 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (lieAux_5.trans (pow_le_pow_right₀ U1Impl hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have HJ : (L.U : ℝ) ^ 36 * L.H ≤ L.J :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) sz
  have hLeTransEq_7 : L.x ≤ L.J := le_trans (le_trans (by linarith)
      (le_mul_of_one_le_left (by linarith) (one 36))) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := by linarith
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have facBd : (100 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=
    le_trans (by linarith [rkEqSm (show 0 < 9 by norm_num)])
        (le_mul_of_one_le_right (by positivity) lamEqInl)
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by linarith) (Nat.le_ceil _)
  have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulEq_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)).trans
        lam).trans
      (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
  have h0 : 0 ≤ L.h := by linarith
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have logA : L.logA = (L.U : ℝ) ^ 2 * L.h := by rw [LiftData.logA, LiftData.h]; field_simp
  have hT : L.h ≤ L.top := top ▸ le_mul_of_one_le_left h0 (one 4)
  have pSL : 0 ≤ L.top := h0.trans hT
  have hPowEq_41 : (L.U : ℝ) ^ 15 * L.J ≤ L.μ₁ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (by positivity)) l₃
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) hPowEq_41
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalEq_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalEq_11, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  have ex : (L.U : ℝ) ^ 13 ≤ Real.exp L.x := by
    refine le_trans ?_ ((Real.pow_div_factorial_le_exp L.U (by positivity) 33).trans
        (Real.exp_le_exp.2 x))
    rw [le_div_iff₀ (by positivity), show 33 = 13 + 20 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial])
        (pow_le_pow_left₀ (by norm_num) U 20))
      (by positivity)
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (rkEqSm hij) t0)
  have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Impl
  refine ⟨⟨by rw [algMap6, eK]; ring, by omega, hm ▸ mU (by norm_num), by exact_mod_cast hLeTransEq_14⟩,
    ⟨hm ▸ coeffIffRange, ?_, ex, by linarith, hLeTransEq_7⟩, ?_,
        ⟨h0, logA ▸ by positivity, hT, fun D c hD hc => ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨hε ▸ by linarith [one 25], ?_, ?_⟩, fun r tendstoGtAtTop r₁ r₂ => ?_, ?_, ?_⟩
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 13 by norm_num)]
  · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)])
      (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
  · have a₁ : L.S.κ * D ≤ L.top / 10 := ((mul_le_mul_of_nonneg_left
        (le_abs_self D) L.S.hValueNonneg_3).trans
      (mul_le_mul k₂ (show |D| ≤ L.U * L.J / 4 by linarith) (abs_nonneg _)
          (by positivity))).trans_eq
      (by rw [LiftData.top]; ring)
    have a₂ : c * L.logA ≤ (L.U : ℝ) ^ 3 * L.h :=
      (mul_le_mul_of_nonneg_right hc (logA ▸ by positivity)).trans_eq (by rw [logA]; ring)
    have a₃ : c * L.h ≤ (L.U : ℝ) ^ 1 * L.h := mul_le_mul_of_nonneg_right (by rwa [pow_one]) h0
    linarith [w h0 (show 3 < 4 by norm_num), w h0 (show 1 < 4 by norm_num)]
  · rw [← hm, log7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 14)
        (mul_nonneg (by linarith) (logAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1A)
      rw [show 14 = 7 + 7 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logAbs (by linarith)).2.trans (by linarith)) (logAbs (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 14) (logAbs (by linarith)).1
        ((logAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 0 < 14 by norm_num)]) hMulEq_17 (by positivity)
          (by positivity)))
    have t₃ := w xNeZeroIsHomogeneousXNotMem (show 21 < 60 by norm_num)
    have t₄ : ((m : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤ L.h / 2 := by
      have b₁ : (m : ℝ) * L.ρ ≤ (L.U : ℝ) ^ 7 / 4 * (2 * ((L.U : ℝ) ^ 9 * L.S.lam)) :=
        mul_le_mul (by linarith) impCastHomEq (by positivity) (by positivity)
      have b₂ : L.H ≤ L.J / (L.U : ℝ) ^ 35 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Impl (by norm_num))
            (by linarith)) HJ
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) b₁ 2) (by positivity))).trans
            (le_trans (le_of_eq ?_) (show L.h / 4 ≤ _ by linarith))
      rw [LiftData.h]
      field_simp
      ring
    refine (add_le_add ?_ t₄).trans_eq (add_halves L.h)
    calc _ ≤ (L.U : ℝ) ^ 7 * (2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 14 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 21 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h / 2 := by linarith
  · rw [← hm, logAux_6, algMap6]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logAbs one').1 ((logAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 60 by norm_num)]) hMulEq_17 (by positivity)
          (by positivity)))
    have := mul_le_mul_of_nonneg_right (show 2 + 4 * (L.U : ℝ) ^ 6 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [rkEqSm (show 6 < 14 by norm_num), one 6]) pSL
    linarith
  · rw [algMap6]
    refine le_trans ((mul_le_mul_of_nonneg_right (show _ ≤ (L.U : ℝ) ^ 18 by
      linarith [rkEqSm (show 6 < 18 by norm_num), one 6]) (by positivity)).trans_eq (by ring)) TrdegOverCondition
  · exact mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 32 by norm_num)]) pSL
  · rw [← hm]
    have a₁ := mul_le_mul_of_nonneg_right hMulEq_17
        (div_nonneg (show 0 ≤ (L.U : ℝ) ^ 14 * L.top by positivity) L.S.hValuePos_2.le)
    have a₂ := mul_le_mul_of_nonneg_right lieAux_5 (zero_le_one.trans LamAlgebraicNumbersCondition)
    have a₃ := w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 7 < 15 by norm_num)
    rw [mul_div_assoc] at l₂
    rw [mul_div_assoc, mul_div_assoc]
    linarith
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num)]
  · rcases le_total L.S.lamBinEntropy_2 0 with l | l
    · linarith
    · exact (le_mul_of_one_le_left l (one 15)).trans l₁
  · have := w valueNeZero_2 (show 1 < 2 by norm_num)
    rw [pow_one] at this
    linarith [mul_nonneg (zero_le_one.trans U1Impl) valueNeZero_2]
  · rw [← hm]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le) (Real.sqrt_le_one.1 tr)
  · have s : √(2 * (L.U * L.S.κ)) ≤ (L.U : ℝ) ^ 6 * ε := Real.sqrt_le_iff.2 ⟨by positivity, by
      calc _ ≤ L.U * (L.U * (L.S.lam : ℝ) ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (L.S.lam : ℝ)]) (by positivity))
                (mul_nonneg (by positivity) L.S.hValueNonneg_3) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring⟩
    rw [eK, algMap6, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 25 by norm_num),
        mul_nonneg (pow_nonneg (zero_le_one.trans U1Impl) 6) ε0.le]
  · rw [← hε]
    have l2A := sq_nonneg (L.S.lam : ℝ)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1
        (by linarith)
    have hMulLeMulOfNonnegLeftEq_34 := mul_le_mul_of_nonneg_left k₂ (zero_le_one.trans U1Impl)
    have hi : r ≤ L.U * L.S.lam / 2 := (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (by
      have := w l2A (show 1 < 2 by norm_num)
      rw [pow_one] at this
      linarith [mul_nonneg (zero_le_one.trans U1Impl) l2A])
    have v := w ε0.le (show 1 < 5 by norm_num)
    rw [pow_one] at v
    refine ⟨by linarith, by linarith [le_mul_of_one_le_left valueNeZero_21.le U1Impl],
      (div_le_div_of_nonneg_left l2A (by norm_num) U).trans (by linarith), ?_⟩
    rw [LiftData.top]
    linarith [mul_le_mul_of_nonneg_left (r₂.trans hMulLeMulOfNonnegLeftEq_34) (zero_le_one.trans LamAlgebraicNumbersCondition),
      mul_nonneg (mul_nonneg (zero_le_one.trans U1Impl) l2A) (zero_le_one.trans LamAlgebraicNumbersCondition)]
  · have q₁ : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q₃ : (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 = (L.U : ℝ) ^ 7 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    rw [q₁, q₃, eK, ← hε, hAevalEq_11]
    linarith [w (sq_nonneg ε) (show 7 < 8 by norm_num), w (sq_nonneg ε) (show 8 < 9 by norm_num),
      mul_nonneg (pow_nonneg (zero_le_one.trans U1Impl) 7) (sq_nonneg ε)]
  · rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 7 ≤ 25 by norm_num)]
end TopBotCond_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M74246 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)

structure VarRepInlCondLiouvilleData : Prop where
  var : SubmodCondZSubmod
  leAddRightGood : MaxCondCardCondCond
  rep : InlH.HeightTransferSubmodCond
  arithmeticArithFilter : InlH.ArithInlCondCond_2
  fib : PminBigOperatorsTheory.SubmodCondCond
  arithmeticAux_71 : PminBigOperatorsTheory.ArithCond_74
  steps : BdH.LieSubringCond_2
  cardBd : UnivFilterH.SubmodCondCond_2
  exact : ValMvP.PostCarrier
  unifEqRoot : AtomRulesTh.ArithOrderReductionHypotheses_2

end Arithmetic.E.UFRep
end
end

/- P.M19687 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)

theorem powBoundAux_74 {T : FinRules} {s : PPM.UFRep} {m : ℕ} (hyp : AtomRulesTh.OrderHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end Arithmetic.E.UFRep
end
end
