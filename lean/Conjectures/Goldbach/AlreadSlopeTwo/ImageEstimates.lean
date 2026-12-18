import Conjectures.Goldbach.AlreadSlopeTwo.VanishingOrders4
import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality2
import Conjectures.Goldbach.AlreadSlopeTwo.SlopeTwoReduction3
import Conjectures.Goldbach.AlreadSlopeTwo.WittVectorReduction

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

/-! 比较素数处约化的像，估计局部误差对整体界的贡献。 沿超滤子研究归一化随机变量的极限，比较概率分布和高度界。 在格表达式中组合消失条件，控制良素数处的秩与误差。 -/

section -- P.M89267
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
/-- 将 S、J 等组织成一组数据。 -/ structure RealDep {A : AGG} (d : ArakDeg A) (n : ℕ) where
  S : PrimesPmin d n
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
  k : ℕ
/-- 以 fun β ω => φ (fun α => Z α ω) β 定义此量。 -/ def eNNRealId {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) : τ → sm16 := fun β ω => φ (fun α => Z α ω) β
/-- 根据条件分段定义 topBot。 -/ def topBot {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
/-- 要求 Function.Injective top 等条件。 -/ def SmLiftH {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
/-- 要求存在 g 使 saMvP (submodAux_21 g Z) (eNNRealId φ Z) p。 -/
def SgSm {A : AGG} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId φ Z) p ∧ dist (g • pt) pt ≤ δ
namespace RealDep
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n)
/-- 以 K.S.lam 定义此量。 -/ def lam : ℝ := K.S.lam
/-- 以 K.S.lam / (K.Q : ℝ) ^ i 定义此量。 -/ def erA (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
/-- 以 K.J / (K.Q : ℝ) ^ 13 定义此量。 -/ def L : ℝ := K.J / (K.Q : ℝ) ^ 13
/-- 以 √K.S.κ' 定义此量。 -/ def sig : ℝ := √K.S.κ'
/-- 要求 A.IsFinGenerated y 等条件。 -/ def SubmodCond_8 (c : ℕ) (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
/-- 要求 BinFm.IntStep y K.ρ₀ 等条件。 -/ def SmSmH2 (y : A.M.F) : Prop := BinFm.IntStep y K.ρ₀ ∧ d.D y ≤ K.D₁
/-- 要求 A.IsFinGenerated y 等条件。 -/
def SubmodSubmodCondCond (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
/-- 要求 K.SubmodCond_8 c y 等条件。 -/ def ssrMvP {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.SubmodCond_8 c y ∧ SmBd K.S Z a y e (i * K.π) (c * K.μ)
/-- 给出 affHt 的逐点定义。 -/
def affHt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α
/-- 将 hLe_4、nStrictBound 等组织成一组数据。 -/ structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBd6 : n ≤ K.Q
  hJBound : (K.Q : ℝ) ^ 60 ≤ K.J
  powBd15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberHeights : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  eXA : 0 ≤ K.S.eXA ∧ K.S.eXA * (K.Q : ℝ) ^ 2 ≤ K.erA 60
  tr : K.S.algIndepEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEnt : 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  logBd : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.realAux_2) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π
  logDetEqMax : 0 ≤ K.realAux_2 ∧ 0 ≤ K.S.real18 ∧ K.realAux_2 + K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.realAux_2 ≤ K.realAux_5 ∧ K.realAux_5 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.realAux_2 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.realAux_5 + i * K.L ∈ K.S.sizes
  subA : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀
/-- 要求存在 y 使 K.SmSmH2 y。 -/ def StdSubmodCond : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ Sized (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SmSmH2 y ∧ K.ssrMvP Z a y (K.erA 60) 100 1 ∧ d.D y ≤ K.affHt z a + K.erA 60 * K.lam * K.J
/-- 将 hElimGt、facBd 等组织成一组数据。 -/
structure SubmodFactorialBoundCardSizesData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  hElimGt : LocMes Z z 0
  facBd : ∀ δ, K.realAux_2 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  completionE : z γ + K.realAux_2 ≤ z α
  cardGt2 : K.SmSmH2 y
  residueEqZero : K.ssrMvP Z a y (K.erA 60) 100 1
  ilImpl : SubMem (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
/-- 用存在条件刻画与指数函数有关的性质。 -/ def SubmodExpCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.SubmodFactorialBoundCardSizesData Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.ssrMvP (sm42 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.erA 60)) 98 2) ∧
    K.S.EvalGtNcard K.μ fun q => ∀ m : ℕ, dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.erA 60
/-- 用存在条件刻画与指数函数有关的性质。 -/ def SubmodExpCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.SubmodFactorialBoundCardSizesData Z z α γ a y → ∃ h : ℕ → A.M.F, (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.ssrMvP (sm42 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.erA 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * BdH.logRel A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
/-- 将 num、gMemPow 等组织成一组数据。 -/ structure Std : Prop where
  num : K.LamLowDepData
  gMemPow : K.StdSubmodCond
  step : K.SubmodExpCond_7
  con : K.SubmodExpCond_12
end RealDep
/-- 以 J / (Q : ℝ) ^ 12 + 2 * t ^ 2 定义此量。 -/ def insertRange_3 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
/-- 给出 insertRange_5 的逐点定义。 -/ def insertRange_5 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => insertRange_3 J t Q + i * (J / (Q : ℝ) ^ 13))
/-- 用乘方定义 insertRangeSubmod。 -/ def insertRangeSubmod {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : RealDep d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realAux_2 := t ^ 2
  realAux_5 := insertRange_3 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
/-- 将 num、facBd 等组织成一组数据。 -/ structure sm22 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : PowSqLe S b J t
  facBd : LogScale n b C S.c₀ J t
  hLe_4 : 100 ≤ Q
  nStrictBound : 0 < n
  addBd6 : n ≤ Q
  hPowBd14 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = insertRange_5 J t Q
end Arithmetic.E.UFRep
end
end

section -- P.M39727
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 将 hDepPos、tau 等组织成一组数据。 -/ structure DepTauDep (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (InrD dep) ≤ K.Q
/-- 根据条件分段定义 dep3。 -/ def dep3 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0
section depAux_150
variable (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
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
/-- 给出 dep11 的逐点定义。 -/ def dep11 (z : ι → ℤ) : (toLexA K dep → ℤ) → toLexA K dep → ℤ :=
  topBot (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.InrD.submatId β)
/-- 给出 depAux_21 的逐点定义。 -/ def depAux_21 (y : ι → ℤ) : (toLexA K dep → ℤ) → toLexA K dep → ℤ :=
  topBot (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) fun β => y (G.InrD.submatId β)
/-- 将 I、I' 等组织成一组数据。 -/ structure DepSmDep where
  I : Finset MAI
  I' : Finset MAI
  Z : toLexA K dep → sm16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x, DependsOn (Z (.inl x)) (I : Set MAI)
  dependsOnInr : ∀ x, DependsOn (Z (.inr x)) (I' : Set MAI)
  hElimGt : LocMes Z (logLeRk2 K dep) 0
  depFilter : LocMes (Z ∘ algMap K dep τ) (logLeRk2 K dep ∘ algMap K dep τ) 0
  inlDep : K.ssrMvP (Z ∘ Sum.inl) (rangeInclusionDep K dep τ) y₀ (K.erA 60) 100 1
  depAux_9 : K.ssrMvP Z (aevalEqCoeff K dep τ) y₀ (K.erA 60) 100 1
  toPDet : K.SmSmH2 yp ∧ K.ssrMvP Z (depAux_5 K dep τ) yp (K.erA 60) 100 1
  depMatrix : ∀ ω, K.ssrMvP (Z ∘ algMap K dep τ) (polyMvP K dep τ ω) (Θ ω) (K.erA 60) 100 1
  depAux_16 : ∀ ω, K.ssrMvP Z (depAux_19 K dep τ ω) (Θ ω) (K.erA 60) 100 1
variable {K dep τ}
/-- 以 R.Z ∘ algMap K dep τ 定义此量。 -/ def DepSmDep.F (R : DepSmDep K dep τ) : mat2 dep → sm16 := R.Z ∘ algMap K dep τ
/-- 用A.pl定义 mvPEqEval。 -/ def DepSmDep.mvPEqEval (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
/-- 用A.pl定义 sub19。 -/
def DepSmDep.sub19 (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).isUnitIffEval ((m : ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω)))
/-- 将 mem、pos 等组织成一组数据。 -/ structure ValH (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realAux_2
  step : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) → SgSm (A := A) (q := q) R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (zGtSub K dep β (i + 1)) (v (zGtSub K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (zGtSub K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
/-- 要求以 K.S.η 为上界。 -/ def DepSmDep.RampProfiles (R : DepSmDep K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
/-- 记录与乘方有关的约束。 -/ def DepSmDep.DepLamCond (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SgSm R.Z (R.mvPEqEval q m) (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depAux_150
section Laws
variable (K : RealDep d n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCond : ι → ℕ) (Λ : A.X q) (F : mat2 dep → sm16)
/-- 限制 |(z l : ℝ)| 的上界。 -/ def ExpLogCond (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
/-- 用存在条件刻画与指数函数有关的性质。 -/ def ExpLogCond_2 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ PrimrecConstCond l
/-- 限制 Real.log (q : ℕ) * dist Λ L2Pt.o 的上界。 -/ def LogDistCond : Prop := Real.log (q : ℕ) * dist Λ L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
/-- 限制 -logAux_2 d q Λ y 的上界。 -/
def LamMatrixCond_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmodSubmodCondCond y → 0 ≤ e → UnivFilterH.NatDegreeBddDegreeCond_2 K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -logAux_2 d q Λ y ≤ K.erA 10 * K.J * radius y.negShift + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erA 40 * K.J
/-- 要求以 Real.log (q : ℕ) * (A.pl q).b y Λ 为上界。 -/
def DepMatrixCond_5 (wittVec4 : mat2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP F ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt wittVec4 (G.wt dep s t) - K.erA 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
/-- 要求存在满足对数条件的 h。 -/ def SubgroupEquivLogCond : Prop := ∀ z, ExpLogCond_2 K q PrimrecConstCond z →
  ∃ h : sgEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erA 10 * K.J ∧ saMvP (submodAux_21 h F) (G.rkE dep z F) K.π
/-- 规定对数所需满足的全称条件。 -/ def MatrixDepCond (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.ssrMvP F (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.erA 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.negShift + K.erA 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * cPair v.negShift x.negShift - K.erA 10 * K.J * radius v.negShift ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws
/-- 将 q、Λ 等组织成一组数据。 -/ structure DepPrimesMatrixDepData (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : mat2 dep → sm16
  wittVec4 : mat2 dep → ℝ
  PrimrecConstCond : ι → ℕ
  mv : (ι → ℤ) → sgEquiv
  mem : q ∈ K.S.W
  intE : (A.pl q).intE Λ = 0
  hElimGt : LocMes F wittVec4 0
  size : ∀ α, wittVec4 α ∈ K.S.sizes ∧ K.realAux_2 ≤ wittVec4 α
  completionE : ∀ β, wittVec4 (β, true) + K.realAux_2 ≤ wittVec4 (β, false)
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCond l * Real.log (q : ℕ) ∧ PrimrecConstCond l * Real.log (q : ℕ) ≤ 2 * K.J
  exFilter : mv 0 = 1
  submodMatrixDep : ∀ z, ExpLogCond K q PrimrecConstCond z → saMvP (submodAux_21 (mv z) F) (G.rkE dep z F) K.π
  evalBd : LogDistCond K q Λ
  top : LamMatrixCond_2 K q Λ F
  mvP4 : DepMatrixCond_5 K q Λ F wittVec4
  small : SubgroupEquivLogCond K q PrimrecConstCond Λ F
/-- 用mat2定义 valuationEqAeval_2。 -/
def valuationEqAeval_2 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (PrimrecConstCond : ι → ℕ) (z : ι → ℤ) (E : mat2 dep → MSS → ZMod N) : mat2 dep → MSS → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.InrD.submatId β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ PrimrecConstCond (G.InrD.submatId β) * E (β, true) ω
/-- 用模整数环定义 matrixDep_5。 -/ abbrev matrixDep_5 (A : AGG) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → MSS → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
/-- 用存在条件刻画与商有关的性质。 -/ def DepCond_2 {dep : ι → ℕ} (s t : InrD dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β
namespace DepPrimesMatrixDepData
variable {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
/-- 引入条件 ExpLogCond K a.q a.PrimrecConstCond z。 -/ abbrev IntLog (z : ι → ℤ) : Prop := ExpLogCond K a.q a.PrimrecConstCond z
/-- 要求存在 p 使 (A.pl a.q).intE p = 0。 -/ def IntegralEqLogCond_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).intE p = 0 ∧ MatrixDepCond K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntLog z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.erA 10 * K.J
/-- 要求 a.IntLog x.y 等条件。 -/ def SrLam (x : G.DepTight dep (ι → ℤ)) : Prop := a.IntLog x.y ∧ DepCond_2 x.s x.t
/-- 以 poly2 d a.q (a.mv z • a.Λ) T 定义此量。 -/ def matDep2 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := poly2 d a.q (a.mv z • a.Λ) T
/-- 给出 specialisesElim 的逐点定义。 -/ def specialisesElim (z : ι → ℤ) (s t : InrD dep → ℝ≥0) (b : ℝ) : matrixDep_5 A n (mat2 dep) :=
  fun P E => (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCond z E) (G.wt dep s t)).step b
/-- 要求 A.StepGen T 等条件。 -/ def submodAux_47 (T : A.M.Sub Unit) (U : matrixDep_5 A n (mat2 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.StepGen T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcard (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, ZMod2 ((P : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.red P T) (U P E) ≤ ϱ
/-- 规定 ((A.res P).act.hom h).app Unit (U P E) 的等价表达式。 -/
def SubgroupEquivLocCond (U : matrixDep_5 A n (mat2 dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, LocU (fun ω α => E α ω) →
  ∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
/-- 将 x、subMemL 等组织成一组数据。 -/ structure DepSubMembershipFinDepData where
  x : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  subMemL : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFinGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SmSmH2 (x s t) ∧ K.ssrMvP a.F (G.wt dep s t) (x s t) (K.erA 60) 100 1 ∧
    d.D (x s t) ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius (x s t).negShift ≤ K.Q * K.lam ∧
    logAux_2 d a.q a.Λ (x s t) ≤ 2 * K.erA 9 * K.lam * K.J
  subA : ∀ s t b, b * K.sig ≤ subMemL s t b ∧ subMemL s t b ≤ b * K.sig + 2 * K.erA 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤ poly2 d a.q a.Λ ((x s t).step (subMemL s t b))
variable {a}
/-- 用cardPos2定义 val。 -/ def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → ℤ)) : A.M.Sub Unit :=
  cardPos2 A (a.mv x.y) ((V.x x.s x.t).step (V.subMemL x.s x.t x.β))
/-- 用a.specialisesElim定义 valBd2。 -/
def DepSubMembershipFinDepData.valBd2 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → ℤ)) : matrixDep_5 A n (mat2 dep) := a.specialisesElim x.y x.s x.t (V.subMemL x.s x.t x.β)
end DepPrimesMatrixDepData
end Arithmetic.E.UFRep
end
end

section -- P.M03238
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
/-- 要求 4000 ≤ t 等条件。 -/ def LamExpCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹
/-- 要求满足 (insertRangeSubmod S b J t Q).LamLowDepData。 -/
def SubmodCond_52 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).LamLowDepData
/-- 要求满足 (insertRangeSubmod S b J t Q).StdSubmodCond。 -/
def SubmodCond_58 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).StdSubmodCond
/-- 规定insertRangeSubmod所需满足的全称条件。 -/
def SubmodCond_57 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).SubmodExpCond_7
/-- 规定insertRangeSubmod所需满足的全称条件。 -/
def SubmodCond_59 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), sm22 S b C J t Q → (insertRangeSubmod S b J t Q).SubmodExpCond_12
/-- 将 low、mid 等组织成一组数据。 -/ structure LowMidMonoBotData {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) : Prop where
  low : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 60 → K.S.SmH y
  mid : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 10 → K.SubmodSubmodCondCond y
  submodCond_6 : ∀ y, K.SubmodSubmodCondCond y → K.S.SmH y
  mono : ∀ c c' y, K.SubmodCond_8 c y → c ≤ c' → K.SubmodCond_8 c' y
  mv : ∀ (g : sgEquiv) y, A.IsFinGenerated y → d.D (g • y) = d.D y ∧ radius (g • y).negShift = radius y.negShift ∧ (∀ c, K.SubmodCond_8 c y → K.SubmodCond_8 c (g • y)) ∧
    (K.SmSmH2 y → K.SmSmH2 (g • y)) ∧ (K.SubmodSubmodCondCond y → K.SubmodSubmodCondCond (g • y))
  box : ∀ c c' y y', K.SubmodCond_8 c y → K.SubmodCond_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmodCond_8 (c + c' + 1) (APF.RMA.box y y')
  smul : ∀ (N : ℕ) c y, K.SubmodCond_8 c y → K.SubmodCond_8 (N * c) ((N : ℝ≥0) • y)
  cardGt2 : ∀ y, A.IsFinGenerated y → K.SmSmH2 y → K.SubmodCond_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmodCond_8 c y → A.StepGen (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.StepGen T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmodCond_8 1 x →
    K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) ∧ K.SubmodSubmodCondCond (APF.RMA.box x ((N : ℝ≥0) • L2F.ofLatEl T))
  zero : K.SubmodCond_8 0 0
/-- 要求满足 LowMidMonoBotData K。 -/ def ArithCond_8 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → LowMidMonoBotData K
/-- 将 mono、mv 等组织成一组数据。 -/
structure MonoSubgroupEquivLocBotData {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → sm16) a y e e' i i' c c', K.ssrMvP Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.ssrMvP Z a y e' i' c'
  mv : ∀ (Z : σ → sm16) a y e i c (g : sgEquiv), (∀ α, Loc (Z α)) → K.ssrMvP Z a y e i c → K.ssrMvP (submodAux_21 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → sm16) a y e i c, saMvP Z Z' K.π → K.ssrMvP Z a y e (i + 1) c → K.ssrMvP Z' a y e i c
  box : ∀ (Z : σ → sm16) a b y y' e e' i c c', K.ssrMvP Z a y e i c → K.ssrMvP Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.ssrMvP Z (a + b) (APF.RMA.box y y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → sm16) a y e i c (N : ℕ), K.ssrMvP Z a y e i c → K.ssrMvP Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt2 : ∀ (Z : σ → sm16) a y e i, K.SmSmH2 y → K.ssrMvP Z a y e i 1 → K.ssrMvP Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → sm16) i, K.ssrMvP Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) → K.ssrMvP (Z ∘ f) b y e i c → K.ssrMvP Z a y e i c
  levelAux : ∀ (Z : σ → sm16) a y e i c, K.ssrMvP Z a y e i c → UnivFilterH.NatDegreeBddDegreeCond_2 K.S Z y e (i * K.π) (c * K.μ)
/-- 要求满足 MonoSubgroupEquivLocBotData K σ。 -/
def ArithCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], MonoSubgroupEquivLocBotData K σ
/-- 要求 FamA K.S Z K.π 0 等条件。 -/
def SubgroupEquivCardCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → sm16) (z : σ → ℝ) (g : sgEquiv),
  LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  FamA K.S Z K.π 0 ∧ FamA K.S Z (10 * K.π) 0 ∧ (saMvP (submodAux_21 g Z) Z' K.π → FamA K.S Z' (10 * K.π) 0)
/-- 规定半径所需满足的全称条件。 -/
def FamDistCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), FamA K.S Z (10 * K.π) 0 → K.ssrMvP Z a y e i c → K.ssrMvP Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - valLtOne K.S a b| ≤ e + e' + 1 ∧
  |cPair y.negShift y'.negShift - singleLe K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valLtOne K.S b 0 + e' * (valLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.negShift - valLtOne K.S a 0| ≤ e ∧ |y.mom1| ≤ e ∧ valLtOne K.S a a = 0
/-- 用存在条件刻画与指数函数有关的性质。 -/
def TopBotCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → sm16) (z : σ → ℝ), SmLiftH top bot → Fintype.card B ≤ K.Q → LocMes Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.realAux_2) ≤ Real.exp (z (top β))) →
  ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (topBot top bot c) Z) (K.π / 4)
/-- 规定K.ssrMvP所需满足的全称条件。 -/
def TopBotCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → sm16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), SmLiftH top bot →
  (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
  (K.ssrMvP (eNNRealId (topBot top bot c) Z) a y e i m ↔ K.ssrMvP Z a y e i m)
/-- 规定K.ssrMvP所需满足的全称条件。 -/
def DepCond_10 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep → sm16)
  (z : ι → ℤ) (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = 0) →
  (K.ssrMvP (G.rkE dep z F) (ξ • G.wt dep s t) y e i m ↔ K.ssrMvP F (ξ • G.wt dep s t) y e i m)
/-- 要求 SgSm Z pt id 0 0 等条件。 -/ def PrimesLocCond : Prop := ∀ {A : AGG} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : A.X q), (∀ α, Loc (Z α)) →
  SgSm Z pt id 0 0 ∧ (∀ φ p δ p' δ', SgSm Z pt φ p δ → p ≤ p' → δ ≤ δ' → SgSm Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SgSm Z pt φ p δ → SgSm Z pt φ' p' δ' → SgSm Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : A.X q), SgSm Z pt φ p δ → SgSm Z pt' φ p (δ + 2 * dist pt pt')
/-- 规定对数所需满足的全称条件。 -/
def StdLogCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (K : RealDep d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.SubmodFactorialBoundCardSizesData Z z α γ a y → K.S.EvalGtNcard K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.realAux_2 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → SgSm (A := A) (q := q) Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
/-- 限制 k * poly2 d q p T 的上界。 -/ def PrimesSubCond_2 : Prop := ∀ {A : AGG} (d : ArakDeg A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.LogLog C → 1 ≤ R → k ≤ R → A.IsFinGenerated x → BinFm.IntStep x R → A.StepGen T → (A.pl q).intE Λ = 0 →
  (A.pl q).intE p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.negShift + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * cPair x.negShift x.negShift - δ * J * radius x.negShift ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -logAux_2 d q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X → logAux_2 d q Λ x ≤ Y → k * poly2 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
/-- 限制 boundCondPrimesLog A q S K 的上界。 -/
def PrimesSubgroupEquivCond : Prop := ∀ {A : AGG} (d : ArakDeg A) (J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : sgEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.StepGen S → A.StepGen K → (A.pl q).intE p = 0 → 0 ≤ J → (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → poly2 d q p T ≤ J * cPair (L2F.ofLatEl T).negShift x.negShift + toFunFinsupp) →
  (∀ T, poly2 d q Λ T + J * cPair (L2F.ofLatEl T).negShift x.negShift - eL ≤ poly2 d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  boundCondPrimesLog A q S K ≤ J * c * RLat.rel S K - poly2 d q (g • Λ) S - poly2 d q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')
end Arithmetic.E.UFRep
end
end

section -- P.M08375
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
section
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 将 ringHomMembership_2、inlInjEqEq 等组织成一组数据。 -/ structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  inlInjEqEq : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → zGtSub K dep β i = zGtSub K dep β' i' → β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zGtSub K dep β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, zGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hDepEqAdd : ∀ β i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zGtSub K dep β i) = K.realAux_5 + i * K.L
  hDepEq_2 : ∀ β i j, i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zGtSub K dep β i, j) = dep3 (G.InrD.matDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j
  lamBound_6 : ∀ (β : InrD dep) i, SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i)
  injectiveAux_2 : Function.Injective (algMap K dep τ)
  hDepEq : ∀ ω, (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧ ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0
  card : Fintype.card (toLexA K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (mat2 dep) ≤ K.Q ^ 15
  size : ∀ x, logLeRk2 K dep x ∈ K.S.sizes ∧ K.realAux_2 ≤ logLeRk2 K dep x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depAux_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polyMvP K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
/-- 将 hDepEqFinrankEq、hDepEqInl_2 等组织成一组数据。 -/ structure DepFinrankEqInlDepData : Prop where
  hDepEqFinrankEq : ∀ z v, dep11 K dep τ z v ∘ algMap K dep τ = G.rkE dep z (v ∘ algMap K dep τ)
  hDepEqInl_2 : ∀ y v x, depAux_21 K dep y v (.inl x) = v (.inl x)
  hDepEq_4 : ∀ u y v, depAux_8 K dep τ u (depAux_21 K dep y v) ∘ algMap K dep τ =
    G.rkE dep (fun l => y l * u ^ rangeInc K τ l) (depAux_8 K dep τ u v ∘ algMap K dep τ)
  hDepEq_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false))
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
def DepCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → RangeInclusionDepDepData K dep τ
/-- 要求满足 DepFinrankEqInlDepData K dep τ。 -/
def DepCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepFinrankEqInlDepData K dep τ
/-- 要求满足 DepLamAllDepData K dep τ。 -/
def DepCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepLamAllDepData K dep τ
/-- 用存在条件刻画与像集有关的性质。 -/
def DepCond_8 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexA K dep × Fin n → ℝ≥0,
    (∀ α j, a (algMap K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (algMap K dep τ) → a x = 0) ∧
    valLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) - 2 * K.erA 10 * K.lam * K.J) ≤
      ℓ * singleLe K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
/-- 要求 (DepSmDep K dep τ) 的非空性。 -/
def DepStdCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → Nonempty (DepSmDep K dep τ)
/-- 要求存在 q 使 ValH R q m。 -/
def DepStdCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (rkBd7 : List (ι → ℝ≥0)) (M : ℤ), rkBd7.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), ValH R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ rkBd7, R.RampProfiles q ω
/-- 规定素数所需满足的全称条件。 -/
def DepPrimesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (q : Nat.Primes) (Z : toLexA K dep → sm16) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) → SgSm Z pt
    (fun v => Function.update v (zGtSub K dep β (i + 1)) (v (zGtSub K dep β (i + 1)) + u * v (zGtSub K dep β i))) p δ) →
  SgSm Z pt (depAux_8 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
/-- 要求 R.DepLamCond q m 等条件。 -/
def DepPrimesCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → R.DepLamCond q m ∧
  (∀ g : sgEquiv, saMvP (submodAux_21 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.erA 60)) ∧
  LogDistCond K q (R.mvPEqEval q m)
/-- 规定素数所需满足的全称条件。 -/
def DepPrimesCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (g : sgEquiv),
  saMvP (submodAux_21 g R.Z) (eNNRealId (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → UnivFilterH.LeadInlCarrier K.S R.I R.F g⁻¹ (10 * K.π) 1
/-- 规定素数所需满足的全称条件。 -/
def DepPrimesCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
  UnivFilterH.SubgroupEquivBoxPminData K.S R.I (fun y => -logAux_2 d q (R.mvPEqEval q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.erA 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
/-- 要求满足 LamMatrixCond_2 K q (R.mvPEqEval q m) R.F。 -/
def DepPrimesCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → LamMatrixCond_2 K q (R.mvPEqEval q m) R.F
/-- 规定矩阵所需满足的全称条件。 -/
def DepPrimesCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → DepMatrixCond_5 K q (R.mvPEqEval q m) R.F (logLeRk2 K dep ∘ algMap K dep τ)
/-- 规定素数所需满足的全称条件。 -/
def DepPrimesCond_9 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → SubgroupEquivLogCond K q (fun l => m * rangeInc K τ l) (R.mvPEqEval q m) R.F
/-- 规定矩阵所需满足的全称条件。 -/
def DepPrimesCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.RampProfiles q ω →
  MatrixDepCond K q (R.mvPEqEval q m) R.F ω (R.sub19 q m ω)
/-- 要求以 K.erA 10 * K.J 为上界。 -/
def DepPrimesCond_8 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : sgEquiv), (∀ l, ω l ≠ τ l → z l = 0) →
  saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ K.erA 10 * K.J
/-- 用存在条件刻画与对数有关的性质。 -/
def DepPrimesCond_10 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → (∀ l, τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → sgEquiv, mv 0 = 1 ∧ ∀ z, ExpLogCond K q (fun l => m * rangeInc K τ l) z →
    saMvP (submodAux_21 (mv z) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π ∧ saMvP (submodAux_21 (mv z) R.F) (G.rkE dep z R.F) K.π
/-- 要求存在 a 使 ¬ ((a.q : ℕ) : ℤ) ∣ M。 -/
def DepStdCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (rkBd7 : List (ι → ℝ≥0)) (M : ℤ), rkBd7.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : DepPrimesMatrixDepData K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralEqLogCond_2 ω
end Arithmetic.E.UFRep
end
end

section -- P.M24185
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 规定和所需满足的全称条件。 -/ def DepMatrixCond_6 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : PrimesPmin d n) {dep : ι → ℕ}
  (F : mat2 dep → sm16) (z : ι → ℤ) (g : sgEquiv) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → saMvP (submodAux_21 g F) (G.rkE dep z F) p' →
  UnivFilterH.NatDegreeBddDegreeCond_2 S F y e (p + p') m → UnivFilterH.NatDegreeBddDegreeCond_2 S F (g⁻¹ • y) e p m
/-- 规定赋值所需满足的全称条件。 -/
def DepMatrixCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (PrimrecConstCond : ι → ℕ) (z : ι → ℤ)
  (E : mat2 dep → MSS → ZMod N), IsUnit (q : ZMod N) → (LocU (fun ω α => E α ω) → LocU fun ω α => valuationEqAeval_2 q PrimrecConstCond z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ PrimrecConstCond l * y l = z l) → G.rkE dep y (valuationEqAeval_2 q PrimrecConstCond 0 E) = valuationEqAeval_2 q PrimrecConstCond z E
/-- 规定矩阵所需满足的全称条件。 -/
def DepSpecialisesElimCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), (∀ z s t b, a.SubgroupEquivLocCond (a.specialisesElim z s t b)) ∧
  ∀ {α : Type} (U : α → matrixDep_5 A n (mat2 dep)) (x : sm6 α), (∀ i, a.SubgroupEquivLocCond (U i)) → a.SubgroupEquivLocCond fun P E => x.eval fun i => U i P E
/-- 要求以 d.D y 为上界。 -/
def DepMatrixCond_3 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) → N * (K.affHt a.wittVec4 (G.wt dep s t) - 3 * K.erA 9 * K.lam * K.J) ≤ d.D y
/-- 要求存在 l 使 b ≤ l。 -/
def DepMatrixCond_4 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (w : mat2 dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.ssrMvP a.F w x (K.erA 60) 100 1 →
  radius x.negShift ≤ K.Q * K.lam → logAux_2 d a.q a.Λ x ≤ 2 * K.erA 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.erA 4 ∧ -(K.erA 4 * K.J) ≤ poly2 d a.q a.Λ (x.step l)
/-- 要求 a.DepSubMembershipFinDepData 的非空性。 -/
def DepStdCond_5 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → Nonempty a.DepSubMembershipFinDepData
/-- 规定矩阵所需满足的全称条件。 -/
def DepCond_7 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : InrD dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  DepCond_2 s t → K.ssrMvP (G.rkE dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.submodAux_47 (y.step l) (a.specialisesElim z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
/-- 规定矩阵所需满足的全称条件。 -/
def DepSubCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : matrixDep_5 A n (mat2 dep)) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c →
  (ϱ ≤ real38 → c ≤ c' → a.submodAux_47 T U real38 c') ∧ (a.submodAux_47 T' U' real38 c' → c + c' ≤ K.Q ^ 9 →
    a.submodAux_47 (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.submodAux_47 (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
/-- 规定矩阵所需满足的全称条件。 -/
def DepSubCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → matrixDep_5 A n (mat2 dep)) (ϱ : ℝ) (c : ℕ) (x : sm6 α),
    x.ForAllA (fun i => a.submodAux_47 (f i) (U i) ϱ c) → saMvP2 x * (c + 1) ≤ K.Q ^ 9 →
    a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E) (saMvP2 x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : matrixDep_5 A n (mat2 dep)) (ϱ real38 : ℝ) (c c' : ℕ), a.submodAux_47 T U ϱ c → a.submodAux_47 T' U real38 c' → c + c' ≤ K.Q ^ 9 →
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60)
/-- 规定矩阵所需满足的全称条件。 -/
def DepSubgroupEquivCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, (∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submodAux_21 g a.F) (G.rkE dep z a.F) K.π →
    a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.submodAux_47 (cardPos2 A g ((V.x s t).step l)) (a.specialisesElim 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.SrLam x → a.submodAux_47 (V.val x) (V.valBd2 x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.submodAux_47 (V.val x) (a.specialisesElim x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
/-- 要求 A.StepGen (x.eval V.val) 等条件。 -/
def DepForAllDataCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ x : sm6 (G.DepTight dep (ι → ℤ)), x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  A.StepGen (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    UnivFilterH.NatDegreeBddDegreeCond_2 K.S a.F ((N : ℝ≥0) • L2F.ofLatEl (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
/-- 限制 poly2 d a.q p (x.eval V.val) 的上界。 -/
def DepIntegralEqCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : sm6 (G.DepTight dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).intE p = 0 → MatrixDepCond K a.q a.Λ a.F ω p → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q →
  poly2 d a.q p (x.eval V.val) ≤ K.J * cPair (L2F.ofLatEl (x.eval V.val)).negShift (V.x 0 fun β => ω (G.InrD.submatId β)).negShift + K.erA 3 * K.J
/-- 要求存在 x' 使 dist (V.x 0 t) x' ≤ K.erA 10。 -/
def DepDist : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, ∀ t : InrD dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.erA 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0
section
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : DepPrimesMatrixDepData K dep τ} (V : a.DepSubMembershipFinDepData)
/-- 要求 a.matDep2 z (x.eval V.val) ≤ K.erA 2 * K.J。 -/
def DepForAllDataCond_4 : Prop := ∀ z (x : sm6 (G.DepTight dep (ι → ℤ))), a.IntLog z → x.ForAllA a.SrLam → saMvP2 x ≤ K.Q → a.matDep2 z (x.eval V.val) ≤ K.erA 2 * K.J
/-- 规定积所需满足的全称条件。 -/ def DepCond_12 : Prop := ∀ z (x : G.DepTight dep (ι → ℤ)), a.IntLog z → a.SrLam x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond x.y) → -(K.erA 2 * K.J) ≤ a.matDep2 z (V.val x)
/-- 要求以 3 * K.erA 2 * K.J 为上界。 -/
def DepSigCond : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : InrD dep → ℝ≥0), a.IntLog z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.InrD.submatId β = l then 1 else 0) →
  BdH.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.erA 2 * K.J
/-- 规定下确界所需满足的全称条件。 -/
def DepForAllDataCond_3 : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : sm6 (G.DepTight dep (ι → ℤ))), a.IntLog z → a.IntegralEqLogCond_2 ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.ForAllA a.SrLam → x'.ForAllA a.SrLam → saMvP2 x + saMvP2 x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.InrD.submatId β), γ⟩ ≤ x'.eval V.val →
  boundCondPrimesLog A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * RLat.rel (x.eval V.val) (x'.eval V.val) -
    a.matDep2 z (x.eval V.val) - a.matDep2 0 (x'.eval V.val) + K.erA 2 * K.J
/-- 要求存在 P 使 P ≠ a.q。 -/
def DepAll2 : Prop := ∀ (𝒲 : List (sm6 (G.DepTight dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.ForAllA a.SrLam) → (𝒲.map saMvP2).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : mat2 dep → MSS → ZMod ((P : ℕ) ^ n), LocU (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |RLat.val (x.eval V.val) -
      RLat.val (x.eval fun i => a.specialisesElim i.y i.s i.t (i.β * K.sig) P E)| ≤ saMvP2 x * (6 / (K.Q : ℝ) ^ 4)
end
/-- 要求满足 DepForAllDataCond_4 V。 -/
def DepCond_9 : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_4 V
/-- 要求满足 DepCond_12 V。 -/
def DepDepCondCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepCond_12 V
/-- 要求满足 DepSigCond V。 -/
def ToBlocksCond : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.Std → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepSigCond V
/-- 要求满足 DepForAllDataCond_3 V。 -/
def Liouville : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepForAllDataCond_3 V
/-- 要求满足 DepAll2 V。 -/
def NumRk : Prop := ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepAll2 V
/-- 给出 polynomialMvPoly_4 的逐点定义。 -/ def polynomialMvPoly_4 {ι V : Type} (q : ℕ) (PrimrecConstCond : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (PrimrecConstCond l - e v l)
/-- 要求 DepTauDep K T.dep T.τ 等条件。 -/
def OrderReductionHypothesesDepCond : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) (K : RealDep d T.n) (s : PPM.UFRep) (m : ℕ),
  AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → DepTauDep K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
/-- 要求 (∀ v l, e v l ≤ a.PrimrecConstCond l) 等条件。 -/
def DepStdCond_2 : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) {K : RealDep d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.LamLowDepData → K.Q ^ 12 ≤ Q' → AdmRules T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.PrimrecConstCond l) ∧ (∀ v, a.IntLog (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)) ∧ polynomialMvPoly_4 a.q a.PrimrecConstCond y e T.o = 0 ∧
    ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (polynomialMvPoly_4 a.q a.PrimrecConstCond y e v)
/-- 用存在条件刻画与矩阵有关的性质。 -/
def DepOrderReductionHypothesesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) {K : RealDep d T.n} (a : DepPrimesMatrixDepData K T.dep T.τ) (V : a.DepSubMembershipFinDepData)
  (s : PPM.UFRep) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.LamLowDepData → AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → AdmRules T Q' K.J a.q y e → (∀ r ∈ T.rules, a.IntegralEqLogCond_2 r.ω) → DepForAllDataCond_4 V → DepCond_12 V → DepSigCond V → DepForAllDataCond_3 V →
  ∃ L : AtomRulesTh.RelativeAr T s m (fun v l => intHt (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : sm6 (AtomRulesTh.RelativeAt T), RLat.val (x.eval L.val) =
      RLat.val ((x.map (G.DepTight.map fun v : AtomRulesTh.Pt T => polynomialMvPoly_4 a.q a.PrimrecConstCond y e v.1)).eval V.val)
/-- 要求满足 AtomRulesTh.ArithPrimeCond T s m Q' K.J。 -/
def StdOrderReductionHypothesesCond : Prop := ∀ {A : AGG} {d : ArakDeg A} (T : FinRules) (K : RealDep d T.n) (s : PPM.UFRep) (m Q' : ℕ), K.Std →
  AtomRulesTh.OrderHypotheses T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → AtomRulesTh.ArithPrimeCond T s m Q' K.J
end Arithmetic.E.UFRep
end
end

section -- P.M60383
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
namespace SmMask
variable (A : SmMask)
/-- 要求 A.IsFinGenerated y 等条件。 -/ def FamInter (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y R ∧ A.D y ≤ D
/-- 要求 (∀ P, 0 ≤ f P) 等条件。 -/ def BelowA (f : A.PrA → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
/-- 将 E、exIsFac 等组织成一组数据。 -/ structure MvPBall (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.SuppDeg k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
/-- 以 C.E.rHBd ((s : A.F), 1) 定义此量。 -/ def MvPBall.rHBd {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl) : A.M.F :=
  C.E.rHBd ((s : A.F), 1)
end SmMask
/-- 要求 (∀ P, 0 ≤ g P) 等条件。 -/ def PrimePadicValNatCond (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
/-- 用对数定义 logAux_6。 -/ def logAux_6 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))
variable (A : SmMask) (c : ℝ)
/-- 将 box、sup 等组织成一组数据。 -/ structure BoxSupportMonomScalarColumnData : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D (APF.RMA.box y z) + c * R * Real.log (2 * R)) ∧
    A.BelowA (fun P => dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2) (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.SubBotBotCases U → A.SubBotBotCases U' →
    PrimePadicValNatCond (fun ℓ => A.B.locJoinDefect ℓ U U') (4 - A.idlEqP U - A.idlEqP U') ∧
    A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊔ U') ∧ A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊓ U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.IsFinGenerated y → BinFm.IntStep y R → -A.idlEqP (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFinGenerated y → BinFm.IntStep y R → A.FamInter R (A.d₀.D y) (A.B.derivationAux_8 y)
/-- 将 inv、evalBd 等组织成一组数据。 -/ structure PrimesSubgroupEquivPolyData : Prop where
  inv : ∀ (q : Nat.Primes) (g : sgEquiv) (n : A.X q), (∀ T, A.SubBotBotCases T → A.poly2 q (g • n) (A.cardPos2 g T) = A.poly2 q n T) ∧
    ∀ y, A.IsFinGenerated y → A.logAux_2 q (g • n) (g • y) = A.logAux_2 q n y
  evalBd : ∀ (q : Nat.Primes) (n n' : A.X q), (A.natNeEval2 q).intE n = 0 → (A.natNeEval2 q).intE n' = 0 →
    (∀ T, |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natNeEval2 q).intE n = 0 → A.logAux_2 q n (x • L2F.ofLatEl T) = -(x * A.poly2 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z →
    BinFm.IntStep y R → BinFm.IntStep z R → A.logAux_2 q n (APF.RMA.box y z) ≤ A.logAux_2 q n y + A.logAux_2 q n z + c * R * Real.log (2 * R)
  fromColsBound : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases T → 0 ≤ A.B.boundCondPrimesLog q S T ∧
    A.poly2 q n S + A.poly2 q n T + A.B.boundCondPrimesLog q S T ≤ A.poly2 q n (S ⊔ T) + A.poly2 q n (S ⊓ T) + 4
  logPos : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natNeEval2 q).intE n = 0 → A.IsFinGenerated y → BinFm.IntStep y R →
    0 < L → A.FamInter (R + L) (A.D y) (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) = Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧ A.logAux_2 q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - A.logAux_2 q n y ≤ L * A.poly2 q n (y.step l)
  mvPEqLam : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval x) + cPair T.negShift Θ.negShift -
    radius T.negShift * √(2 * A.B.matrixSupportMonom q Θ x) ≤ (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (APF.RMA.box x Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R →
    0 < N → A.B.matrixSupportMonom q (m • Θ) (m • w) ≤ m * (A.B.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
/-- 将 le、triA 等组织成一组数据。 -/ structure PrimesRk : Prop where
  le : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 → 0 ≤ A.B.indepCondNorm q a U U' ∧ A.B.indepCondNorm q a U U' ≤ logNorm a * RLat.rel U U'
  triA : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepCondNorm q a U hGt_10 ≤ A.B.indepCondNorm q a U U' + A.B.indepCondNorm q a U' hGt_10
  index : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.indepCondNorm q a (U ⊔ U') V ≤ A.B.indepCondNorm q a U V + A.B.indepCondNorm q a U' V + A.B.boundCondPrimesLog q U U' ∧
    A.B.indepCondNorm q a V (U ⊓ U') ≤ A.B.indepCondNorm q a V U + A.B.indepCondNorm q a V U' + A.B.boundCondPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RLat.rel U U' - A.B.indepCondNorm q a U U' ≤ A.B.boundCondPrimesLog q U U'
/-- 将 cardAux_4、height 等组织成一组数据。 -/ structure CardInjectiveSupportMonomPrimes : Prop where
  cardAux_4 : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R) → Nonempty (A.MvPBall k R H N z)
  height : ∀ {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl), (∀ v, s ≠ N v) → A.FamInter (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * varLocalHeight s + 2 * (k * R) * logFinrank_2 A.F + logAux_6 c k R H) (C.rHBd s)
  red : ∀ {k R H N z} (C : A.MvPBall k R H N z), ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 c k R H)) ∧ ∀ (P : A.PrA) (s : A.psIdl), 2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.reduceFil P (C.rHBd s))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  mvP4 : ∀ {k R H N z} (C : A.MvPBall k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.rHBd u) ≤ ∑ v, A.D (z v) +
    Real.log u * (radius (C.rHBd u).negShift * (∑ v, radius (z v).negShift - radius (C.rHBd u).negShift)) + (k + 1) * log7 c k R H
  step : ∀ {k R H N z} (C : A.MvPBall k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCond g (∑ v, A.D (z v) + logAux_6 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd 0)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.MvPBall k R H N z) (q : Nat.Primes) (s u : A.psIdl) (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepCondNorm q (u ^ G) ((C.rHBd 0).step a) ((C.rHBd s).step ((a : ℝ) - G * k)) ≤ ∑ v, A.D (z v) - A.D (C.rHBd 0) + logAux_6 c k R H
/-- 将 nonneg、box 等组织成一组数据。 -/ structure ColumnAxioms : Prop where
  nonneg : 0 ≤ c
  box : BoxSupportMonomScalarColumnData A c
  twist : PrimesSubgroupEquivPolyData A c
  len : PrimesRk A
  evalEqMap : CardInjectiveSupportMonomPrimes A c
/-- 要求满足 ColumnAxioms A 2000。 -/ def ModelCondCond_3 : Prop := ∀ A : SmMask, ColumnAxioms A 2000
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M45369
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
/-- 将 c₀、bGt 等组织成一组数据。 -/ structure SubRead (A : SmMask) (n : ℕ) where
  c₀ : ℝ
  bGt : ColumnAxioms A c₀
  W : Finset A.PrA
  pmin : ℕ
  real18 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ real18
  lam : ℝ≥0
  κ : ℝ
  hValueNonneg_3 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, ModuleRealization (ζ P.1) (ξ P.1) κ lam
  ratFuncSubmodule : ℕ
  TrdegOverCondition : ℝ
  η : ℝ
  one_le : 1 ≤ ratFuncSubmodule
  hValuePos_2 : 0 < η
/-- 以 ∑ l, w α l * (v l : R) 定义此量。 -/ def natDeg {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R := ∑ l, w α l * (v l : R)
/-- 要求 (∀ v v', φ (v + v') = φ v + φ v') 等条件。 -/
def ValFinty {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop := (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
/-- 要求 ValFinty φ 等条件。 -/ def TopBotCond {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := ValFinty φ ∧ ∀ α v, natDeg w' α v = natDeg w α (φ v)
/-- 根据条件分段定义 matrixAux_31。 -/ def matrixAux_31 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R) (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
/-- 以 𝒜 → MSS → ZMod ((P.1 : ℕ) ^ n) 定义此量。 -/ abbrev FilterPrimesPrimes (A : SmMask) (n : ℕ) (P : A.PrA) (𝒜 : Type) : Type := 𝒜 → MSS → ZMod ((P.1 : ℕ) ^ n)
/-- 引入条件 IsFrame (Matrix.of fun α l => P.2 (w α l))。 -/
def MatrixCond_2 {A : SmMask} {𝒜 σ : Type} (P : A.PrA) (w : σ → 𝒜 → A.psIdl) : Prop := IsFrame (Matrix.of fun α l => P.2 (w α l))
namespace SubRead
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 以 S.W.card / A.dim 定义此量。 -/ def card : ℝ := S.W.card / A.dim
/-- 记录与子模有关的约束。 -/ def SmH (y : A.M.F) : Prop := A.FamInter S.ratFuncSubmodule S.TrdegOverCondition y
/-- 用子模定义 lamBinEnt。 -/ def lamBinEnt : ℝ := 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2
/-- 用商定义 lamBinEntropy_2。 -/ def lamBinEntropy_2 : ℝ := 12 * (S.TrdegOverCondition + S.lamBinEnt) / S.η
/-- 以 √(8 * S.ratFuncSubmodule * S.η) 定义此量。 -/ def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
/-- 用平方根定义 binBd。 -/ def binBd (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.real18))
/-- 要求存在 B 使 (B.card : ℝ) ≤ m * A.dim。 -/
def EvalGtNcard (m : ℝ) (q : A.PrA → Prop) : Prop := ∃ B : Finset A.PrA, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P
variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
/-- 给出 mvPEqEval 的逐点定义。 -/ def mvPEqEval (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (P : A.PrA) (E : FilterPrimesPrimes A n P 𝒜) : (A.rkBd P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
/-- 要求存在 E 使 ZMod2 ((P.1 : ℕ) ^ n) Z E p。 -/ def FamA (Z : 𝒜 → sm16) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p
/-- 要求 MatrixCond_2 P w 等条件。 -/ def MatrixCondZModCond (P : A.PrA) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop :=
  MatrixCond_2 P w ∧ ∀ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p → dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e
/-- 记录与矩阵有关的约束。 -/ def SmBd (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => S.MatrixCondZModCond P Z w a y e p
/-- 用存在条件刻画与距离有关的性质。 -/ def SmBd2 (I : Finset MAI) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (x : (A.rkBd P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : sgEquiv, moveVar h E = E → h • x = x) ∧ (∀ g : sgEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) ∧ dist (A.reduceFil P y) x ≤ e
/-- 要求存在满足距离条件的 x。 -/ def NatDegreeBddDegreeCond_2 (F : 𝒜 → sm16) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.rkBd P).M.F, (∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → h • x = x) ∧ dist (A.reduceFil P y) x ≤ e
/-- 用存在条件刻画与乘方有关的性质。 -/ def LeadInlCarrier (I : Finset MAI) (F : 𝒜 → sm16) (g : sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) F E p ∧ Indep (fun ω α => moveVar g (E α) ω) (ResGeo.smSz I)
/-- 将 box、inv 等组织成一组数据。 -/ structure SubgroupEquivBoxPminData (I : Finset MAI) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → sgEquiv) (a₀ a₁ a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ (APF.RMA.box y z)
  inv : ∀ (g : sgEquiv) (y : A.M.F), E.UnivFilterH.DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.SmH y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤ a₀ * radius y.negShift + a₁ * ε
end SubRead
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 用和式定义 singleLe。 -/ def singleLe (S : SubRead A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
/-- 给出 valLtOne 的逐点定义。 -/ def valLtOne (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) : ℝ := √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M71003
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 规定素数所需满足的全称条件。 -/ def PrimesSubgroupEquivCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (g : sgEquiv) (n : A.X q), (∀ T, A.SubBotBotCases T → A.poly2 q (g • n) (A.cardPos2 g T) = A.poly2 q n T) ∧
    ∀ y, A.IsFinGenerated y → A.logAux_2 q (g • n) (g • y) = A.logAux_2 q n y
/-- 规定对数所需满足的全称条件。 -/ def PrimesIntegralEqCond_5 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n n' : A.X q), (A.natNeEval2 q).intE n = 0 → (A.natNeEval2 q).intE n' = 0 →
    (∀ T, |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o
/-- 规定 A.logAux_2 q n (x • L2F.ofLatEl T) 的等价表达式。 -/ def PrimesSubCond_6 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natNeEval2 q).intE n = 0 →
    A.logAux_2 q n (x • L2F.ofLatEl T) = -(x * A.poly2 q n T)
/-- 限制 A.logAux_2 q n (APF.RMA.box y z) 的上界。 -/ def PrimesIntegralEqCond_4 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → 1 ≤ R → A.IsFinGenerated y →
    A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    A.logAux_2 q n (APF.RMA.box y z) ≤ A.logAux_2 q n y + A.logAux_2 q n z + 2000 * R * Real.log (2 * R)
/-- 要求 0 ≤ A.B.boundCondPrimesLog q S T 等条件。 -/ def PrimesSubCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases T → 0 ≤ A.B.boundCondPrimesLog q S T ∧
    A.poly2 q n S + A.poly2 q n T + A.B.boundCondPrimesLog q S T ≤ A.poly2 q n (S ⊔ T) + A.poly2 q n (S ⊓ T) + 4
/-- 用存在条件刻画与半径有关的性质。 -/ def PrimesIntegralEqCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natNeEval2 q).intE n = 0 → A.IsFinGenerated y →
    BinFm.IntStep y R → 0 < L → A.FamInter (R + L) (A.D y) (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) = Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧ A.logAux_2 q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - A.logAux_2 q n y ≤ L * A.poly2 q n (y.step l)
/-- 规定半径所需满足的全称条件。 -/ def PrimesMatrixCond_6 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (x Θ T : A.M.F), (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval x) + cPair T.negShift Θ.negShift -
    radius T.negShift * √(2 * A.B.matrixSupportMonom q Θ x) ≤ (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (APF.RMA.box x Θ))
/-- 规定半径所需满足的全称条件。 -/ def PrimesSupportMonomCond_2 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ → BinFm.IntStep w R → BinFm.IntStep Θ R → 0 < N →
    A.B.matrixSupportMonom q (m • Θ) (m • w) ≤ m * (A.B.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M98351
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 规定对数所需满足的全称条件。 -/ def LogLog : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D (APF.RMA.box y z) + 2000 * R * Real.log (2 * R)) ∧
    A.BelowA (fun P => dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2) (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
/-- 规定下确界所需满足的全称条件。 -/ def SubBelowCond : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.SubBotBotCases U → A.SubBotBotCases U' →
    PrimePadicValNatCond (fun ℓ => A.B.locJoinDefect ℓ U U') (4 - A.idlEqP U - A.idlEqP U') ∧
    A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊔ U') ∧ A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊓ U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U')
/-- 要求 -A.idlEqP (y.step l) ≤ A.D y。 -/ def SupportMonomStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ) (l : ℤ), A.IsFinGenerated y → BinFm.IntStep y R → -A.idlEqP (y.step l) ≤ A.D y
/-- 规定A.FamInter所需满足的全称条件。 -/ def SupportMonomDerivationCond : Prop :=
  ∀ (A : SmMask) (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFinGenerated y → BinFm.IntStep y R → A.FamInter R (A.d₀.D y) (A.B.derivationAux_8 y)
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M03082
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 要求以 A.idlEqP (S ⊔ S') + A.idlEqP (S ⊓ S') 为上界。 -/ def SubCond_5 : Prop :=
  ∀ (A : SmMask) (S S' : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases S' →
    A.idlEqP S + A.idlEqP S' + A.B.withZeroMultiplicative S S' - 4 ≤ A.idlEqP (S ⊔ S') + A.idlEqP (S ⊓ S')
/-- 规定对数所需满足的全称条件。 -/ def SubSummableCond : Prop :=
  ∀ (A : SmMask) (S S' : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases S' → Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ S S'
/-- 规定素数所需满足的全称条件。 -/ def PrimesSubCond_7 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.SubBotBotCases S → A.SubBotBotCases S' →
    A.B.grpPrimes q S n + A.B.grpPrimes q S' n - A.B.locJoinDefect q S S' ≤ A.B.grpPrimes q (S ⊔ S') n + A.B.grpPrimes q (S ⊓ S') n
/-- 规定 ∫ c, χ (y.step c) 的等价表达式。 -/ def SubStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ), BinFm.IntStep y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

section -- P.M65658
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用素数定义 InrInlH3。 -/ abbrev InrInlH3 (A : SmMask) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.natNeEval2 ℓ).T.toSMS.Sub Unit
/-- 为类型推断提供 IsModularLattice 实例。 -/ instance (A : SmMask) : IsModularLattice (InrInlH3 A) where
  sup_inf_le_assoc_of_le {_} b {_} h := ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩
variable {A : SmMask}
/-- 以 (S, fun ℓ => A.B.grpOver ℓ S) 定义此量。 -/ def cutWtGt (S : A.M.Sub Unit) : InrInlH3 A := (S, fun ℓ => A.B.grpOver ℓ S)
namespace InrInlH3
/-- 用A.natNeEval2定义 index。 -/ def index (a : InrInlH3 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ a.1) (a.2 ℓ)
/-- 将 word、le 等组织成一组数据。 -/ structure ValH (a : InrInlH3 A) : Prop where
  word : A.SubBotBotCases a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.grpOver ℓ a.1
  fin : PrimesReal (index a)
end InrInlH3
/-- 给出 convA 的逐点定义。 -/ def convA (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : InrInlH3 A :=
  NumRk10.conv r (fun j => cutWtGt (Y j)) (fun j => cutWtGt (Z j)) i
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

section -- P.M99255
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 规定对数所需满足的全称条件。 -/ def SubValCondCond : Prop :=
  ∀ A : SmMask, (∀ S : A.M.Sub Unit, A.SubBotBotCases S → InrInlH3.ValH (cutWtGt S)) ∧
    ∀ a b : InrInlH3 A, InrInlH3.ValH a → InrInlH3.ValH b → InrInlH3.ValH (a ⊔ b) ∧ InrInlH3.ValH (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (InrInlH3.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (InrInlH3.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (InrInlH3.index a ℓ).toReal + ∑' ℓ, w ℓ * (InrInlH3.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ a.1 b.1
/-- 规定对数所需满足的全称条件。 -/ def SubPrimesCond_2 : Prop :=
  ∀ (A : SmMask) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, NumRk10.AntiTopInfLeRightLe r Y → NumRk10.AntiTopInfLeRightLe r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.SubBotBotCases (Y j) ∧ A.SubBotBotCases (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.SubBotBotCases S → A.SubBotBotCases S' → χ S + χ S' + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) + ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (InrInlH3.index (convA r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤ ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumRk10.conv r Y Z i)
/-- 规定 A.B.scalarIm ℓ y z 的等价表达式。 -/ def PrimesScalarColumnImageCond : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → StepLog y δ R → StepLog z δ R →
    A.B.scalarIm ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal
/-- 规定对数所需满足的全称条件。 -/ def SubPrimesCond : Prop :=
  ∀ (A : SmMask) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.SubBotBotCases S → A.SubBotBotCases S' → χ S + χ S' + ∑' ℓ, w ℓ * A.B.locJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.scalarIm ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((APF.RMA.box y z).step (i * δ))
/-- 要求以 (A.natNeEval2 ℓ).b (APF.RMA.box y z) n 为上界。 -/ def PrimesIntegralEqCond_2 : Prop :=
  ∀ (A : SmMask) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.IsFinGenerated y → A.IsFinGenerated z → StepLog y δ R → StepLog z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.natNeEval2 ℓ).intE n = 0 →
      (A.natNeEval2 ℓ).b y n + (A.natNeEval2 ℓ).b z n - A.B.scalarIm ℓ y z ≤ (A.natNeEval2 ℓ).b (APF.RMA.box y z) n
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

section -- P.M32275
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 规定下确界所需满足的全称条件。 -/ def SubBelowCond_2 : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.SubBotBotCases U → A.SubBotBotCases U' →
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U')
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M62008
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 要求 0 ≤ A.B.indepCondNorm q a U U' 等条件。 -/ def PrimesSubCond_4 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepCondNorm q a U U' ∧ A.B.indepCondNorm q a U U' ≤ logNorm a * RLat.rel U U'
/-- 限制 A.B.indepCondNorm q a U hGt_10 的上界。 -/ def PrimesSubCond_12 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepCondNorm q a U hGt_10 ≤ A.B.indepCondNorm q a U U' + A.B.indepCondNorm q a U' hGt_10
/-- 规定素数所需满足的全称条件。 -/ def PrimesSubCond_5 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.indepCondNorm q a (U ⊔ U') V ≤ A.B.indepCondNorm q a U V + A.B.indepCondNorm q a U' V + A.B.boundCondPrimesLog q U U' ∧
    A.B.indepCondNorm q a V (U ⊓ U') ≤ A.B.indepCondNorm q a V U + A.B.indepCondNorm q a V U' + A.B.boundCondPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RLat.rel U U' - A.B.indepCondNorm q a U U' ≤ A.B.boundCondPrimesLog q U U'
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M60739
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
/-- 要求 SummableNeTopOfTsumNeTopTheory.SubCond_5 等条件。 -/
def SubCondCond_3 : Prop := SummableNeTopOfTsumNeTopTheory.SubCond_5 ∧ SummableNeTopOfTsumNeTopTheory.SubSummableCond ∧ SubBelowCond_2
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end

section -- P.M90930
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix
/-- 证明 matZ R (s * t) = matZ R s * matZ R t。 -/ private theorem mulEq_694 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t := Matrix.map_mul (f := Int.castRingHom R)
/-- 证明 matZ R (1 : Matrix ι ι ℤ) = 1。 -/ private theorem matrixEqOne_73 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 求出 mvPolyFractionRing (matZ (𝓞 F) t) 的等价表达式。 -/ private theorem matrixEq_108 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]
variable {A₀ : AGG} {F : Type} [Field F] [NumberField F]
/-- 证明 B.rankLeMinpoly t S 非负。 -/ private theorem valNonneg29 (B : NumFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.rankLeMinpoly t S := tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
/-- 给出 (B.grpOver ℓ S).map t 的上界。 -/ private theorem grpOverBound_5 (B : NumFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.grpOver ℓ S).map t ≤ B.grpOver ℓ (S.map (matZ F t)) :=
  calc (B.grpOver ℓ S).map t = B.op ℓ (matZ (𝓞 F) t) (B.grpOver ℓ S) := (B.matrixAux_101 ℓ t _).symm
    _ ≤ B.grpOver ℓ (S.map (mvPolyFractionRing (matZ (𝓞 F) t))) := B.matrixSub_2 ℓ _ S
    _ = B.grpOver ℓ (S.map (matZ F t)) := by rw [matrixEq_108]
/-- 给出 B.grpOver ℓ (S.map (matZ F u)) 的上界。 -/
private theorem grpOverBound_8 (B : NumFieldPrimesPlaceDegData A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) : B.grpOver ℓ (S.map (matZ F u)) ≤ (B.grpOver ℓ S).map u := by
  have h := grpOverBound_5 B ℓ v (S.map (matZ F u))
  rw [SMS.Sub.hIdL, ← mulEq_694, hvu, matrixEqOne_73, SMS.Sub.matEqS] at h
  calc B.grpOver ℓ (S.map (matZ F u)) = ((B.grpOver ℓ (S.map (matZ F u))).map v).map u := by
        rw [SMS.Sub.hIdL, huv, SMS.Sub.matEqS]
    _ ≤ (B.grpOver ℓ S).map u := SMS.Sub.monoE u h
/-- 以 fromBlocks 1 1 0 1 定义此量。 -/ private def mvPDvdEval : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1
/-- 以 fromBlocks 1 (-1) 0 1 定义此量。 -/ private def mvPolyAux_72 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1
/-- 化简后得到 mvPolyAux_72 * mvPDvdEval = 1。 -/
private theorem mvPolyEqOne_9 : mvPolyAux_72 * mvPDvdEval = 1 := by simp [mvPDvdEval, mvPolyAux_72, fromBlocks_multiply]
/-- 化简后得到 mvPDvdEval * mvPolyAux_72 = 1。 -/
private theorem mvPolyEqOne_16 : mvPDvdEval * mvPolyAux_72 = 1 := by simp [mvPDvdEval, mvPolyAux_72, fromBlocks_multiply]
/-- 求出 projLeftMat Unit Unit * mvPDvdEval 的等价表达式。 -/ private theorem matrixEqFromCols : projLeftMat Unit Unit * mvPDvdEval = fromCols 1 1 := by
  ext k (i | i) <;> simp [mvPDvdEval, Matrix.mul_apply, projLeftMat]
/-- 利用外延性证明 matZ R mvPDvdEval = fromBlocks 1 1 0 1。 -/ private theorem fromBlocksEq_20 (R : Type) [CommRing R] : matZ R mvPDvdEval = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [mvPDvdEval, matZ]
/-- 利用外延性证明矩阵的等式。 -/ private theorem mat150 (R : Type) [CommRing R] :
    matZ R (fromCols (1 : Matrix Unit Unit ℤ) 1) = (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [matZ]
/-- 求出 arAct W (matZ R (inclRightMat Unit Unit)) x 的等价表达式。 -/
private theorem arithmeticActionMatrix {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W] (x : Unit → W) :
    arAct W (matZ R (inclRightMat Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [arEqSum, inclRightMat, matZ]
/-- 改写后证明左端表达式等于 S ⊔ S'。 -/ private theorem directSumSubmodsEq_22 (B : NumFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (matZ F mvPDvdEval)).map (matZ F (projLeftMat Unit Unit)) = S ⊔ S' := by
  rw [SMS.Sub.hIdL, ← mulEq_694, matrixEqFromCols, mat150, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS]
/-- 逐点验证左端表达式等于 S ⊓ S'。 -/ private theorem directSumSubmodsEq_19 (B : NumFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (matZ F mvPDvdEval)).comap (matZ F (inclRightMat Unit Unit)) = S ⊓ S' := SMS.Sub.aEqB fun y => by
  simp only [SMS.Sub.sysActIff, SMS.Sub.specIffTop, SMS.Sub.iffIff, SMS.Sub.dirIffInl, arithmeticActionMatrix, fromBlocksEq_20,
    arEqElim2, arEqEval, arEqZero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp
/-- 给出 B.locJoinDefect ℓ S S' 的上界。 -/ private theorem matrixBound_146 (B : NumFieldPrimesPlaceDegData A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞) :
    B.locJoinDefect ℓ S S' ≤ (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := by
  have hle : (B.grpOver ℓ ((S.directSum S').map (matZ F mvPDvdEval))).map (projLeftMat Unit Unit) ≤ B.grpOver ℓ S ⊔ B.grpOver ℓ S' :=
    calc (B.grpOver ℓ ((S.directSum S').map (matZ F mvPDvdEval))).map (projLeftMat Unit Unit)
        ≤ ((B.grpOver ℓ (S.directSum S')).map mvPDvdEval).map (projLeftMat Unit Unit) := SMS.Sub.monoE _ (grpOverBound_8 B ℓ mvPolyEqOne_9 mvPolyEqOne_16 _)
      _ = B.grpOver ℓ S ⊔ B.grpOver ℓ S' := by
          rw [SMS.Sub.hIdL, matrixEqFromCols, B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS]
  unfold NumFieldPrimesPlaceDegData.localReal at h ⊢
  rw [directSumSubmodsEq_22] at h ⊢
  exact ENNReal.toReal_mono h (MSys.relBd _ _ hle)
/-- 给出 B.withZeroMultiplicative S S' 的上界。 -/ private theorem relBound_45 (B : NumFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit)
    (h : B.globalReal (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞) :
    B.withZeroMultiplicative S S' ≤ B.rankLeMinpoly (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) := by
  have fin : ∀ ℓ : Nat.Primes, B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.locJoinDefect ℓ S S' ≤
      Real.log ℓ * (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := fun ℓ =>
    mul_le_mul_of_nonneg_left (matrixBound_146 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have houseNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.locJoinDefect ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le houseNonneg hle) hsum
/-- 化简后得到 maxAbs mvPDvdEval ≤ 1。 -/ private theorem univSupLeOne : maxAbs mvPDvdEval ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [mvPDvdEval]
/-- 给出 logCost mvPDvdEval 的上界。 -/ private theorem logUnivLeLog_2 : logCost mvPDvdEval ≤ Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : mvPDvdEval = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := MatCalculus.cardBd11 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := MatCalculus.cardBd11 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, MatCalculus.matEqAdd9]
  exact_mod_cast add_le_add h₁ h₂
/-- 用线性估计证明条件 SubCond_5。 -/ theorem subCond_2 : SubCond_5 := by
  intro A S S' hS hS'
  have hX : A.B.StepGen (S.directSum S') := SMS.GeneratedBy.dirSubmodules hS hS'
  have hSmSF2 : A.B.StepGen ((S.directSum S').map (matZ A.F mvPDvdEval)) := SMS.GeneratedBy.map _ hX
  have inj : Function.Injective mvPDvdEval.mulVec := fun x y e => by
    have := congrArg mvPolyAux_72.mulVec e
    simpa [mulVec_mulVec, mvPolyEqOne_9] using this
  have himgAux := A.dg.evalNe mvPDvdEval _ hX inj
  have hCutEqMin := A.dg.cut _ hSmSF2
  rw [directSumSubmodsEq_22, directSumSubmodsEq_19] at hCutEqMin
  rw [A.dg.dirSubmodules _ _ hS hS'] at himgAux
  have hUnfoldE := valNonneg29 A.B mvPDvdEval (S.directSum S')
  have hRelBoundEq_4 := relBound_45 A.B S S' (A.dg.summable (projLeftMat Unit Unit) _ hSmSF2)
  have hnorm : Real.log (maxAbs mvPDvdEval) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast univSupLeOne)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (FMS.valNonneg5 (S.directSum S')) hnorm
  have hrows := logUnivLeLog_2
  have oneLeLog_6 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have existsAdjoinRange_2 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have hFromCols := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at hCutEqMin
  simp only [SmMask.idlEqP]
  push_cast at hCutEqMin
  linarith
end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

section -- P.M59388
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 给出 relGrpOver_6 的逐点定义。 -/ def relGrpOver_6 (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((APF.RMA.box y z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.grpOver ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))
/-- 规定 A.B.scalarIm ℓ y z 的等价表达式。 -/ def PrimesSupportMonomCond_3 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), BinFm.IntStep y R → BinFm.IntStep z R →
    A.B.scalarIm ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (relGrpOver_6 A ℓ y z R i).toReal
/-- 规定对数所需满足的全称条件。 -/ def SupportMonomSummableCond : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (i : ℤ), A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    (∀ ℓ, relGrpOver_6 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (relGrpOver_6 A ℓ y z R i).toReal
/-- 规定对数所需满足的全称条件。 -/ def SupportMonomScalarColumnImage : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D (APF.RMA.box y z) + 2000 * R * Real.log (2 * R))
/-- 要求以 A.dim * (relGrpOver_6 A P y z R i).toReal 为上界。 -/ def PrimesSupportMonomCond_5 : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) (i : ℤ), A.IsFinGenerated y →
    A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    ∑ τ ∈ s, RLat.rel ((A.reduceFil ⟨P, τ⟩ (APF.RMA.box y z)).step (i : ℝ)) ((APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z)).step (i : ℝ)) ≤
      A.dim * (relGrpOver_6 A P y z R i).toReal
/-- 要求以 A.dim * (2 * A.B.scalarIm P y z) 为上界。 -/ def PrimesSupportMonomCond_4 : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)), A.IsFinGenerated y → A.IsFinGenerated z →
    BinFm.IntStep y R → BinFm.IntStep z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂L2F.rankMeas (A.reduceFil ⟨P, τ⟩ (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil ⟨P, τ⟩ y) (A.reduceFil ⟨P, τ⟩ z)) ≤
      A.dim * (2 * A.B.scalarIm P y z)
/-- 规定极化配对所需满足的全称条件。 -/ def SupportMonomBelowCond : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    A.BelowA (fun P => dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2) (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M92620
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms
/-- 规定 A.B.grpOver ℓ (U ⊓ U') 的等价表达式。 -/ def PrimesSubCond_11 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.grpOver ℓ (U ⊓ U') = A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U'
/-- 规定对数所需满足的全称条件。 -/ def SubSummableCond : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.SubBotBotCases U → A.SubBotBotCases U' →
    (∀ ℓ : Nat.Primes, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ U U'
/-- 要求以 A.B.boundCondPrimesLog q U U' 为上界。 -/ def PrimesSubCond_16 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.SubBotBotCases U → A.SubBotBotCases U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ A.B.boundCondPrimesLog q U U'
/-- 限制 A.B.relReal2 ℓ a U U' 的上界。 -/ def PrimesSubCond_15 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.relReal2 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U'
/-- 限制 A.B.relReal2 ℓ a (U ⊔ U') V 的上界。 -/ def PrimesSubCond_13 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.relReal2 ℓ a (U ⊔ U') V ≤ A.B.relReal2 ℓ a U V + A.B.relReal2 ℓ a U' V + A.B.locJoinDefect ℓ U U'
/-- 限制 A.B.relReal2 ℓ a V (U ⊓ U') 的上界。 -/ def PrimesSubCond_14 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.relReal2 ℓ a V (U ⊓ U') ≤ A.B.relReal2 ℓ a V U + A.B.relReal2 ℓ a V U' + A.B.locJoinDefect ℓ U U'
/-- 规定素进赋值所需满足的全称条件。 -/ def PrimesSubCond_18 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U' ≤ A.B.relReal2 ℓ a U U' + A.B.locJoinDefect ℓ U U'
/-- 规定素进赋值所需满足的全称条件。 -/ def NumFieldPrimesCond_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 → logNorm a = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    normFinrankPadicValInt q a = ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)
/-- 要求满足 PrimesSubCond_4。 -/ def ArithAllDegreesFormCond_54 : Prop := PrimesSubCond_15 → NumFieldPrimesCond_4 → PrimesSubCond_4
/-- 要求满足 PrimesSubCond_5。 -/
def ArithAllDegreesFormCond_68 : Prop := PrimesSubCond_13 → PrimesSubCond_14 → PrimesSubCond_18 → NumFieldPrimesCond_4 → PrimesSubCond_16 → PrimesSubCond_5
end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end
end

section -- P.M33855
namespace APF.GeoPlace
/-- 满秩条件下，最大子空间的局部实现是基准格。 -/ theorem realizeTop {L : Type} [CRL L] (v : GeoPlace L) : v.realize ⊤ = v.T.o :=
  CSys.ClCmp.subE2 (T := v.T) (𝔏 := L) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
end APF.GeoPlace
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace CardIocSumNonposTheory
/-- 改写后证明 A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0。 -/
theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]
/-- 改写后证明 A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0。 -/ theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).realizeTop, top]
  exact mul_eq_zero_of_right _ hn
/-- 求出 (A.natNeEval2 q).b y n 的等价表达式。 -/ theorem stepE5 (A : SmMask) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite) {n : A.X q}
    (hn : (A.natNeEval2 q).intE n = 0) : (A.natNeEval2 q).b y n = ∫ c, A.B.grpPrimes q (y.step c) n := by
  simp only [(A.natNeEval2 q).grpOver2 y hy n hn, NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
/-- 逐点验证左端表达式等于 L2F.const (max (min c a) (c + -(k : ℝ)))。 -/ theorem constEq_7 (A : SmMask) (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith
/-- 以 radius y.negShift 为上界。 -/ theorem subCenterLe (A : SmMask) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    radius (Ultralimits.AMAlg.sumSm2 a k y).negShift ≤ radius y.negShift := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
    have e := L2F.distEqPow3 hm y (L2F.mom1 y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
  calc radius (Ultralimits.AMAlg.sumSm2 a k y).negShift
      ≤ dist (Ultralimits.AMAlg.sumSm2 a k y) (L2F.const (max (min (L2F.mom1 y) a) (L2F.mom1 y + -(k : ℝ)))) := L2F.distBd72 hm _ _
    _ = dist (Ultralimits.AMAlg.sumSm2 a k y) (Ultralimits.AMAlg.sumSm2 a k (L2F.const (L2F.mom1 y) : A.M.F)) := by
        rw [constEq_7]
    _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
    _ = radius y.negShift := center
end CardIocSumNonposTheory
open CardIocSumNonposTheory in
/-- 分情况证明条件 PrimesIntegralEqCond_3。 -/ theorem subBound_19 (split : SummableNeTopOfTsumNeTopTheory.SubStepCond) : PrimesIntegralEqCond_3 := by
  intro A q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) := hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hStepEqEq := split A y R hlab a L (fun S => A.idlEqP S) A.degEqZero A.degEqZero2
  have fEqSum := split A y R hlab a L (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n) (subEqZero4 A q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), A.idlEqP (y.step (i : ℝ)) ≤ 0 := Finset.sum_nonpos fun i _ => A.sMonNonpos (hfin.2 _)
  refine ⟨⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_⟩, subCenterLe A _ _ y, ?_, ?_⟩
  · simp only [SmMask.D]
    linarith
  · intro P
    apply L2F.ext
    funext c
    rw [SmMask.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨l, hl, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image (fun j : ℤ => A.poly2 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L)) (fun j : ℤ => A.poly2 q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.poly2 q n (y.step (i : ℝ)) = ∑ i ∈ Finset.Ioc a (a + L), A.idlEqP (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [SmMask.poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.grpPrimes q (y.step c) n) = Real.log q * (∫ c, A.B.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [SmMask.logAux_2, SmMask.D]
    rw [stepE5 A q existsRangeAtTop.1 hn, stepE5 A q hfin.1 hn]
    linarith
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M80107
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesScalarColumnImageCond
variable {A : SmMask} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
/-- 求出 A.B.grpOver ℓ (S ⊓ S') 的等价表达式。 -/ theorem comapMatEq (S S' : A.M.Sub Unit) : A.B.grpOver ℓ (S ⊓ S') = A.B.grpOver ℓ S ⊓ A.B.grpOver ℓ S' := by
  have h := A.B.grpOverE ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SMS.Sub.comapIffVal4] using h
/-- 改写后证明 A.B.grpOver ℓ (⊥ : A.M.Sub Unit) = ⊥。 -/ theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.realize_eq_pl, (A.natNeEval2 ℓ).subEqBot]
/-- 逐点验证 cutWtGt (⊥ : A.M.Sub Unit) = ⊥。 -/ theorem subEqBot13 : cutWtGt (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => subEqBot ℓ)
/-- 证明 (cutWtGt : A.M.Sub Unit → InrInlH3 A) 的单调性。 -/
theorem monotoneSub2 : Monotone (cutWtGt : A.M.Sub Unit → InrInlH3 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.grpOver ℓ).mono h⟩
/-- 改写后证明AntiTopInfLeRightLe的等式。 -/ theorem monotoneAntitoneGt {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : NumRk10.AntiTopInfLeRightLe r Y) :
    NumRk10.AntiTopInfLeRightLe r fun j => cutWtGt (Y j) :=
  ⟨monotoneSub2.comp_antitone hY.anti, fun j => monotoneSub2 (hY.top j), fun j hj => by rw [hY.bot j hj, subEqBot13]⟩
/-- 证明 (convA r Y Z i).1 = NumRk10.conv r Y Z i。 -/ theorem convE {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (convA r Y Z i).1 = NumRk10.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.1) (fun _ _ => rfl) rfl
/-- 化简后得到下确界的等式。 -/ theorem convEqIcc {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convA r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.grpOver ℓ (Y j ⊓ Z (i - j)) := by
  simp only [comapMatEq]
  exact Finset.apply_sup_eq_sup_comp (fun a : InrInlH3 A => a.2 ℓ) (fun _ _ => rfl) rfl
/-- 给出 relOver9 的逐点定义。 -/ def relOver9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ ((APF.RMA.box y z).step c)) (s.sup fun a => A.B.grpOver ℓ (y.step a ⊓ z.step (c - a)))
/-- 求出 A.B.scalarIm ℓ y z 的等价表达式。 -/ theorem scalarEqReal (y z : A.M.F) : A.B.scalarIm ℓ y z = ∫ c, (relOver9 ℓ y z c).toReal := rfl
/-- 求出 relOver9 ℓ y z c 的等价表达式。 -/ theorem conv2 (hδ : 0 < δ) (hy : StepLog y δ R) (hz : StepLog z δ R) (c : ℝ) : relOver9 ℓ y z c =
    (convA ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [relOver9, InrInlH3.index, convE, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.natNeEval2 ℓ).T.relBd _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.step27 hδ, le_refl]
  · refine ((A.B.grpOver ℓ).mono (hy.stepBd11 hδ c a)).trans ?_
    rw [hz.step27 hδ, comapMatEq]
    exact (NumRk10.subLeConv (monotoneAntitoneGt (hy.stepEqTop3 hδ le_rfl).1) (monotoneAntitoneGt (hz.stepEqTop3 hδ le_rfl).1).anti _ _).2 ℓ
end PrimesScalarColumnImageCond
open PrimesScalarColumnImageCond in
/-- 逐步推得条件 PrimesScalarColumnImageCond。 -/ theorem hyLeRfl_2 : PrimesScalarColumnImageCond := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.stepEqTop3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop3 hδ le_rfl
  simp only [scalarEqReal, conv2 ℓ hδ hy hz]
  refine intEqSum2 hδ (fun i => ((convA _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.natNeEval2 ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumRk10.subLeConv (monotoneAntitoneGt hY) (monotoneAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.grpOver ℓ).mono (le_top.trans hy'.ge))
      ((A.B.grpOver ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convE, NumRk10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le
end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end

section -- P.M53495
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesSupportMonomCond_5
/-- 利用外延性证明 (matZ (𝓞 A.F) t).map π.rkBd = matZ _ t。 -/ theorem finrankBoundEq_10 (A : SmMask) (π : A.PrA) {ι κ : Type} (t : Matrix κ ι ℤ) :
    (matZ (𝓞 A.F) t).map π.rkBd = matZ _ t := by
  ext k i
  simp
/-- 求出 mvPolyFractionRing (matZ (𝓞 A.F) t) 的等价表达式。 -/
theorem matrixEq_108 (A : SmMask) {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolyFractionRing (matZ (𝓞 A.F) t) = matZ A.F t := by
  ext k i
  simp
/-- 给出 (A.B.red π S).map (matZ _ t) 的上界。 -/ theorem redBd2 (A : SmMask) (π : A.PrA) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.red π S).map (matZ _ t) ≤ A.B.red π (S.map (matZ A.F t)) := by
  simpa only [finrankBoundEq_10, matrixEq_108] using A.B.pairMatrix π (matZ (𝓞 A.F) t) S
/-- 给出 (A.B.grpOver ℓ S).map t 的上界。 -/ theorem grpOverBound_8 (A : SmMask) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (matZ A.F t)) := by
  simpa only [A.B.matrixAux_101, matrixEq_108] using A.B.matrixSub_2 ℓ (matZ (𝓞 A.F) t) S
/-- 证明 matZ R (mat76 ℤ f) = mat76 R f。 -/ theorem castRingHomEq_5 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (mat76 ℤ f) = mat76 R f :=
  matE112 (Int.castRingHom R) f
/-- 求出 matZ R (mat76 ℤ f).transpose 的等价表达式。 -/ theorem transposeEq_3 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (mat76 ℤ f).transpose = (mat76 R f).transpose := by
  rw [← castRingHomEq_5 R]
  rfl
/-- 逐点验证matZ的等式。 -/ theorem castOneGt (R : Type) [CommRing R] (J : Type) :
    matZ R (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) = fun _ _ => 1 := by
  funext _ _
  exact Int.cast_one
/-- 逐步推得A.B.red的比较关系。 -/ theorem redLeSubmodSystem (A : SmMask) (π : A.PrA) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) :
    A.B.red π (SMS.Sub.pi S) ≤ SMS.Sub.pi fun j => A.B.red π (S j) := by
  rw [SMS.Sub.prodEqUniv fun j => A.B.red π (S j)]
  refine Finset.le_inf fun j _ => SMS.Sub.comapSmIff3.1 ?_
  have h := redBd2 A π (mat76 ℤ fun i : Unit => (i, j)) (SMS.Sub.pi S)
  rw [castRingHomEq_5, castRingHomEq_5] at h
  refine h.trans ((A.B.red π).mono (SMS.Sub.comapSmIff3.2 ?_))
  rw [SMS.Sub.prodEqUniv S]
  exact Finset.inf_le (Finset.mem_univ j)
/-- 给出 A.B.grpOver ℓ (S j) 的上界。 -/ theorem grpOverBound_13 (A : SmMask) (ℓ : Nat.Primes) {J : Type} [Fintype J] (S : J → A.M.Sub Unit) (j : J) :
    A.B.grpOver ℓ (S j) ≤ (A.B.grpOver ℓ (SMS.Sub.pi S)).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) := by
  classical
  have one : Matrix.of (fun (_ : Unit) (_ : Unit × J) => (1 : ℤ)) * (mat76 ℤ fun i : Unit => (i, j)).transpose = 1 := by
    ext a b
    simp [Matrix.mul_apply, mat76]
  have inc : (S j).map (matZ A.F (mat76 ℤ fun i : Unit => (i, j)).transpose) ≤ SMS.Sub.pi S := by
    rw [transposeEq_3]
    exact SMS.Sub.matLeProdSubms S j
  have key := SMS.Sub.monoE (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : ℤ))
    ((grpOverBound_8 A ℓ _ (S j)).trans ((A.B.grpOver ℓ).mono inc))
  rwa [SMS.Sub.hIdL, one, SMS.Sub.matEqS] at key
/-- 逐步推得维数的比较关系。 -/ theorem resLeFinrank (A : SmMask) (P : Nat.Primes) (s' : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) {J : Type} (s : Finset J)
    (S : J → A.M.Sub Unit) : ∑ τ ∈ s', (A.A₀.res P).M.rel (A.B.red ⟨P, τ⟩ (s.sup S)) (s.sup fun j => A.B.red ⟨P, τ⟩ (S j)) ≤
      Module.finrank ℚ A.F * (A.B.pl P).T.rel (A.B.grpOver P (s.sup S)) (s.sup fun j => A.B.grpOver P (S j)) := by
  have h := A.B.polyIdBd P s' (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SMS.Sub.pi fun j : s => S j)
  rw [castOneGt, SMS.Sub.smsEqUniv, Finset.univ_eq_attach, Finset.sup_attach s S, castOneGt] at h
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) (h.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · refine (A.A₀.res P).M.relBd _ ((SMS.Sub.monoE _ (redLeSubmodSystem A ⟨P, τ⟩ fun j : s => S j)).trans ?_)
    rw [SMS.Sub.smsEqUniv, Finset.univ_eq_attach, Finset.sup_attach s fun j => A.B.red ⟨P, τ⟩ (S j)]
  · exact (A.B.pl P).T.relBd _ (Finset.sup_le fun j hj => grpOverBound_13 A P (fun j : s => S j) (⟨j, hj⟩ : s))
end PrimesSupportMonomCond_5
open PrimesSupportMonomCond_5 in
/-- 逐步推得条件 PrimesSupportMonomCond_5。 -/ theorem stepSupportMonom (fin : SupportMonomSummableCond) : PrimesSupportMonomCond_5 := by
  intro A y z R P s' i xEqZero sr8 hy hz
  have step : ∀ {K : Type} [Field K] {M : FMS.{0} K} {y z : M.F}, BinFm.IntStep y R → BinFm.IntStep z R → (APF.RMA.box y z).step (i : ℝ) =
        (Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ) := by
    intro K _ M y z hy hz
    simpa only [mul_one, div_one, Nat.floor_natCast] using
      (suppMonomialIff.2 hy).stepEqIcc one_pos (suppMonomialIff.2 hz) i
  have hfin := (fin A y z R i xEqZero sr8 hy hz).1 P
  rw [relGrpOver_6, step hy hz] at hfin ⊢
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin)
    (resLeFinrank A P s' (Finset.Icc (-(R : ℤ)) R) fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  refine le_trans (Finset.sum_le_sum fun τ _ => ?_) real
  have low : ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => A.polyE ⟨P, τ⟩ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ))) ≤
      A.polyE ⟨P, τ⟩ ((Finset.Icc (-(R : ℤ)) R).sup fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) := Finset.sup_le fun j hj => (A.polyE ⟨P, τ⟩).mono
      (Finset.le_sup (f := fun j : ℤ => y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)) hj)
  rw [SmMask.resEqRed, step hy hz, step (SmMask.suppRes _ hy) (SmMask.suppRes _ hz)]
  simp only [SmMask.resEqRed]
  refine (RLat.relBd _ (Finset.sup_mono_fun fun j _ => (A.polyE ⟨P, τ⟩).mono.map_inf_le _ _)).trans ?_
  rw [RLat.rel, inf_eq_right.2 low, FMS.subCardEq, FMS.subCardEq, ← FMS.relEqSub low]
end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

section -- P.M94577
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF Arithmetic.AllDegreesForm.GaussianGeometryMethod
namespace PrimesSubCond_6
/-- 求出 A.D (x • L2F.ofLatEl T) 的等价表达式。 -/ theorem mulEq_820 (A : SmMask) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • L2F.ofLatEl T) = -(x * A.idlEqP T) := by
  have h := A.natAbsEqMul2 x 0 (L2F.ofLatEl T)
  rw [L2F.natAbsEqX, A.degE] at h
  rw [h, mul_neg]
/-- 求出 (A.natNeEval2 q).b (L2F.ofLatEl T) n 的等价表达式。 -/
theorem rangeStepGrpOverEq (A : SmMask) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.natNeEval2 q).intE n = 0) :
    (A.natNeEval2 q).b (L2F.ofLatEl T) n = A.B.grpPrimes q T n := by
  rw [(A.natNeEval2 q).grpOver2 _ (ValBotLiminfLe.rangeStep_5 T) n h0]
  have htop : (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ⊤) n.pt.1 = 0 := by
    have h := (A.natNeEval2 q).T.card6 (ι := Unit) n.pt.2
    rw [SMS.Sub.nId] at h
    rw [(A.natNeEval2 q).realizeTop, h, show (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ⊥) n.pt.1 = 0 := by
    rw [(A.natNeEval2 q).subEqBot]
    exact (A.natNeEval2 q).T.subEqZero2 n.pt.2
  have e : (fun β => (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ((L2F.ofLatEl T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, htop, Set.indicator_of_notMem fun h : a ∈ Set.Ioc 0 1 => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, hbot, Set.indicator_of_notMem fun h : a ∈ Set.Ioc 0 1 => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
end PrimesSubCond_6
/-- 改写后证明条件 PrimesSubCond_6。 -/ theorem logPoly : PrimesSubCond_6 := by
  intro A q n T x h0
  have hb := (A.natNeEval2 q).natAbsEqMul x 0 (L2F.ofLatEl T) n
  rw [L2F.natAbsEqX] at hb
  rw [SmMask.logAux_2, SmMask.poly2, PrimesSubCond_6.mulEq_820, hb, PrimesSubCond_6.rangeStepGrpOverEq A q n T h0]
  ring
end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

section -- P.M69823
namespace Arithmetic
/-- 由 abcStatementUniform 推出 AbcStatement.Uniform。 -/ theorem iocLeB : AbcStatement.Uniform :=
  abcStatementUniform cardHne ConstTuple.constantSizeCAux_3 blockSizeAux F.arithmeticAux_48 A.arithmeticAux_39 modularCard.liE
end Arithmetic
end
