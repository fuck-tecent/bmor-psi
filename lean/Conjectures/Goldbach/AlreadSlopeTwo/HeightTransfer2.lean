import Conjectures.Goldbach.AlreadSlopeTwo.HeightTransfer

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

/-! 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 沿超滤子比较点列的高度及相依矩阵的极限。 在格表达式中组合消失条件，控制良素数处的秩与误差。 -/

section -- P.M70817
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)
section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
/-- 将 ringHomMembership_2、inlInjEqEq 等组织成一组数据。 -/ structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  inlInjEqEq : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → zGtSub K dep β i = zGtSub K dep β' i' → β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zGtSub K dep β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, zGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hDepEqAdd : ∀ β i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zGtSub K dep β i) = K.realAux_5 + i * K.L
  hDepEq_2 : ∀ β i j, i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zGtSub K dep β i, j) = dep3 (G.InrD.matDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j
  lamBound_6 : ∀ (β : InrD dep) i, SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i)
  kind : (∀ β i, IntMetricSpaceMulActionDepClass.int (zGtSub K dep β i) = false) ∧ ∀ α, IntMetricSpaceMulActionDepClass.int (algMap K dep τ α) = IntMetricSpaceMulActionDepClass.int α
  injectiveAux_2 : Function.Injective (algMap K dep τ)
  hDepEq : ∀ ω, (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧ ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0
  card : Fintype.card (toLexA K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (mat2 dep) ≤ K.Q ^ 15
  size : ∀ x, K.CardAbs (IntMetricSpaceMulActionDepClass.int x) (logLeRk2 K dep x) ∧ K.realAux_2 ≤ logLeRk2 K dep x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depAux_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polyMvP K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
/-- 将 hDepEqFinrankEq、hDepEqInl_2 等组织成一组数据。 -/ structure DepFinrankEqInlDepData : Prop where
  hDepEqFinrankEq : ∀ z v, dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id = matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id)
  hDepEqInl_2 : ∀ y v x c, depAux_21 K dep y v (.inl x, c) = v (.inl x, c)
  hDepEq_4 : ∀ u y v, powNeZero (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
    matrixDep_3 K dep (fun l I => y l I * u ^ rangeInc K τ l) (powNeZero (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id)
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
    valLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) - 2 * K.erA 10 * K.lam * K.J) ≤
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
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
    SgSm Z pt (powNeZero (updateTop (zGtSub K dep β (i + 1)) (zGtSub K dep β i) u)) p δ) →
  SgSm Z pt (powNeZero (depAux_8 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
/-- 要求 R.DepLamCond q m 等条件。 -/
def DepPrimesCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → R.DepLamCond q m ∧
  (∀ g : sgEquiv, saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.erA 60)) ∧ LogDistCond K q (R.mvPEqEval q m)
/-- 要求满足 K.S.LeadInlCarrier R.I R.F g (10 * K.π) 1。 -/
def DepPrimesCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (g : sgEquiv),
  saMvP (submodAux_21 g R.Z) (eNNRealId (powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) → K.S.LeadInlCarrier R.I R.F g (10 * K.π) 1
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
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → DepMatrixCond_5 K q (R.mvPEqEval q m) R.F (logLeRk2 K dep ∘ algMap K dep τ)
/-- 规定素数所需满足的全称条件。 -/ def DepPrimesCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → SubgroupEquivLogCond K q (fun l => m * rangeInc K τ l) (R.mvPEqEval q m) R.F
/-- 规定矩阵所需满足的全称条件。 -/ def DepPrimesCond_6 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.RampProfiles q ω →
  MatrixDepCond K q (R.mvPEqEval q m) R.F ω (R.sub19 q m ω)
/-- 要求以 K.erA 10 * K.J 为上界。 -/
def DepPrimesCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : sgEquiv), (∀ l, ω l ≠ τ l → z l = 0) →
  saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ K.erA 10 * K.J
/-- 用存在条件刻画与对数有关的性质。 -/
def DepPrimesCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → (∀ l, τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → sgEquiv, mv 0 = 1 ∧ ∀ z, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z →
    saMvP (submodAux_21 (mv z) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π ∧ saMvP (submodAux_21 (mv z) R.F) (eNNRealId (matrixDep_3 K dep z) R.F) K.π
/-- 要求存在 a 使 NormFinrankDepCond K a.q M。 -/
def DepStdCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤ K.Q → M ≠ 0 → logNorm M ≤ K.Q * K.J →
  ∃ a : DepPrimesMatrixDepData K dep τ, NormFinrankDepCond K a.q M ∧ ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralEqLogCond_2 ω
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M24454
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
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
def DepAll2 : Prop := ∀ (𝒲 : List (sm6 (G.DepTight dep (ι → K.C → ℤ)))) (M : A.psIdl), (∀ x ∈ 𝒲, x.ForAllA a.SrLam) → (𝒲.map saMvP2).sum ≤ K.Q → M ≠ 0 →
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
/-- 要求满足 DepAll2 V。 -/ def NumRk : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : DepPrimesMatrixDepData K dep τ), K.LamLowDepData → DepTauDep K dep τ → ∀ V : a.DepSubMembershipFinDepData, DepAll2 V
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
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M95830
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用乘方定义 logLtLtLe。 -/ def logLtLtLe (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.maxSubmod 2000 m ^ 2)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits NumberField
open Arithmetic.E (PrimesPmin PowSqLe LogScale max18 maxSubmod)
/-- 将 hLe_4、depth 等组织成一组数据。 -/ structure NumFieldDepthCountPminData (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  hLe_4 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (logFinrank_11 F n (U ^ 13) + t ^ 2) ≤ J ∧ logFinrank_2 F ≤ logFinrank_11 F n (U ^ 13) ∧
    1 ≤ logFinrank_11 F n (U ^ 13) ∧ logRootDiscr F ≤ J
  level : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ maxSubmod 2000 n ≤ J ∧ Real.log J ≤ t
/-- 用乘方定义 insertRange_2。 -/ def insertRange_2 (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
/-- 给出 insertRange 的逐点定义。 -/ def insertRange (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (LiftData.cardMembership (t ^ 2) p (insertRange_2 Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : SmMask} {n : ℕ}
/-- 将 mem、card 等组织成一组数据。 -/ structure Over (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDiscr A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.real18 = S₀.real18 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ratFuncSubmodule = S₀.ratFuncSubmodule ∧ S.TrdegOverCondition = S₀.TrdegOverCondition ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
/-- 用指数函数定义 expLogFinrank。 -/ def expLogFinrank (S : SubRead A n) (U r : ℕ) (J t : ℝ) : LiftData A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, logFinrank_11 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
/-- 用指数函数定义 insertRangeSubmod。 -/
def insertRangeSubmod (S : SubRead A n) (Q U j₀ : ℕ) (J t : ℝ) (G : ComputableMatrixCond_4 A.F n (U ^ 13) (logFinrank_11 A.F n (U ^ 13))) : RealDep A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realAux_2 := t ^ 2
  realAux_5 := insertRange_2 Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expLogFinrank S U G.r J t).ρ
  ρ₁ := (expLogFinrank S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
/-- 将 par、num 等组织成一组数据。 -/ structure sm22 (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : NumFieldDepthCountPminData A.F n Q U p j₀ J t
  num : PowSqLe S₀ b J t
  facBd : LogScale n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = insertRange Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
/-- 规定基数所需满足的全称条件。 -/
def ContainsSpecialLinearCardCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), NumFieldDepthCountPminData F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ insertRange Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (insertRange Q p r J t).card ≤ t ^ 3
/-- 要求存在 S 使 Over S₀ S。 -/
def PrimesResCond : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n) (ξ : ∀ P : Nat.Primes, SubmodZModCarrier (p := P) (A.A₀.res P) n),
  ColumnAxioms A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, ModuleRealization (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubRead A n, Over S₀ S
/-- 要求 t ^ 20 ≤ (S.lam : ℝ) 等条件。 -/ def LamExpCond : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  sm22 S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.lamBinEnt ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤ 24 * J ^ 5 ∧ S.algIndepEqZero ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.ratFuncSubmodule ∧ (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
/-- 要求满足 (expLogFinrank S U r J t).LamLowDepData。 -/
def SubmodInsertRangeCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  sm22 S₀ S b C Q U p j₀ r J t → (expLogFinrank S U r J t).LamLowDepData
/-- 要求满足 (expLogFinrank S U r J t).Base z。 -/
def SubmodInsertRangeCond : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  sm22 S₀ S b C Q U p j₀ r J t → ∀ z ∈ insertRange Q p r J t, (expLogFinrank S U r J t).Base z
/-- 规定矩阵所需满足的全称条件。 -/ def LogFinrankSubmodCond : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : ComputableMatrixCond_4 A.F n (U ^ 13) (logFinrank_11 A.F n (U ^ 13))), sm22 S₀ S b C Q U p j₀ G.r J t → (insertRangeSubmod S Q U j₀ J t G).LamLowDepData
/-- 规定矩阵所需满足的全称条件。 -/ def LogFinrankSubmodCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S₀ : PrimesPmin A.d₀ n) (S : SubRead A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : ComputableMatrixCond_4 A.F n (U ^ 13) (logFinrank_11 A.F n (U ^ 13))), sm22 S₀ S b C Q U p j₀ G.r J t →
  (insertRangeSubmod S Q U j₀ J t G).SubmodLamCond_3 ∧ (insertRangeSubmod S Q U j₀ J t G).CardExpCond
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M18618
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 要求满足 NumFieldCond_3。 -/ def HeightTransferCond_16 : Prop := NumFieldPrimesCond → NumFieldCond_3
/-- 引入条件 NumFieldExpCond_2。 -/ def HeightTransferCond_22 : Prop := NumFieldExpCond_2
/-- 要求满足 HtTransferA。 -/ def HeightTransferCond : Prop := NumFieldCond_3 → HtTransferA
/-- 引入条件 ArithAllDegreesFormCond_12。 -/ def HeightTransferCond_23 : Prop := ArithAllDegreesFormCond_12
/-- 引入条件 TypCond_2。 -/ def HeightTransferCond_8 : Prop := TypCond_2
/-- 引入条件 SubmodDecCond。 -/ def HeightTransferCond_11 : Prop := SubmodDecCond
/-- 引入条件 SubmodFamCond。 -/ def HeightTransferCond_14 : Prop := SubmodFamCond
/-- 引入条件 SubmodElimCond。 -/ def HeightTransferCond_15 : Prop := SubmodElimCond
/-- 要求满足 SubmodFamCond_2。 -/ def HeightTransferCond_26 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodFamCond_2
/-- 要求满足 SubmodCardCond_7。 -/ def HeightTransferCond_9 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodDecCond → SubmodCardCond_7
/-- 要求满足 PminInjectiveCond。 -/ def HeightTransferCond_12 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → PminInjectiveCond
/-- 要求满足 SubmodTopCond。 -/ def HeightTransferCond_13 : Prop := NumFieldCond_3 → TypCond_2 → PminInjectiveCond → SubmodTopCond
/-- 要求满足 SubmodLocCond_2。 -/ def HeightTransferCond_10 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodLocCond_2
/-- 引入条件 SubmodLocCond_4。 -/ def HeightTransferCond_19 : Prop := SubmodLocCond_4
/-- 要求满足 SubgroupEquivCardCond。 -/ def HeightTransferCond_27 : Prop := NumFieldCond_3 → HtTransferA → SubmodLocCond_4 → SubgroupEquivCardCond
/-- 要求满足 SubgroupEquivCond。 -/ def HeightTransferCond_20 : Prop := HtTransferA → SubgroupEquivCardCond → SubgroupEquivCond
/-- 引入条件 PlaceMatrixCond。 -/ def HeightTransferCond_18 : Prop := PlaceMatrixCond
/-- 要求满足 SubmodCond_15。 -/ def HeightTransferCond_17 : Prop := TypCond_2 → SubmodDecCond → SubmodCond_15
/-- 要求满足 SubmodSubgroupEquivCond。 -/
def HeightTransferCond_5 : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmodDecCond → SubmodSubgroupEquivCond
/-- 要求满足 BaseLiftCond。 -/ def HeightTransferCond_21 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodSubgroupEquivCond → BaseLiftCond
/-- 要求满足 BddDeg。 -/ def HeightTransferCond_25 : Prop := NumFieldCond_3 → HtTransferA → SubmodFamCond → SubmodCond_15 → SubmodSubgroupEquivCond → BddDeg
/-- 要求满足 ElimInlCond_3。 -/
def TypCondCardCondCond_4 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodTopCond → SubmodSubgroupEquivCond → ElimInlCond_3
/-- 引入条件 MetricSpaceDistCond。 -/ def TypCondCardCondCond_2 : Prop := MetricSpaceDistCond
/-- 要求满足 ElimLogCond。 -/
def TypCondCardCondCond : Prop := NumFieldCond_3 → NumFieldExpCond_2 → TypCond_2 → SubmodDecCond → SubmodFamCond → PminInjectiveCond → MetricSpaceDistCond → SubmodSubgroupEquivCond → ElimLogCond
/-- 要求满足 CardCond_9。 -/
def TypCondCardCondCond_3 : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → TypCond_2 → SubmodDecCond → SubmodFamCond → SubmodCardCond_7 → SubmodSubgroupEquivCond → CardCond_9
/-- 要求满足 ElimLogCond_2。 -/ def CardCondCond_6 : Prop := NumFieldCond_3 → SubmodDecCond → SubmodFamCond → SubmodElimCond → SubmodSubgroupEquivCond → ElimLogCond_2
/-- 要求满足 GeneratorsCondCardCond。 -/ def HeightTransferCond_61 : Prop := BaseLiftCond → BddDeg → ElimInlCond_3 → GeneratorsCondCardCond
/-- 要求满足 GeneratorsCondBaseCond。 -/
def HeightTransferCond_59 : Prop := NumFieldExpCond_2 → BaseLiftCond → CardCond_9 → GeneratorsCondCardCond → GeneratorsCondBaseCond
/-- 要求满足 GeneratorsCondCond_5。 -/ def HeightTransferCond_62 : Prop := BaseLiftCond → BddDeg → ElimLogCond → CardCond_9 → ElimLogCond_2 → GeneratorsCondCond_5
/-- 要求满足 GeneratorsCondCardMembership。 -/
def HeightTransferCond_60 : Prop := BaseLiftCond → GeneratorsCondBaseCond → GeneratorsCondCond_5 → GeneratorsCondCardMembership
/-- 引入条件 CardMembershipCardCond。 -/ def HeightTransferDepCondCond_5 : Prop := CardMembershipCardCond
/-- 要求满足 ArithCond_8。 -/ def HeightTransferDepCondCond_4 : Prop := HtTransferA → ArithCond_8
/-- 要求满足 ArithCond_7。 -/
def HeightTransferDepCondCond_3 : Prop := NumFieldCond_3 → HtTransferA → TypCond_2 → SubmodDecCond → SubmodLocCond_2 → ArithCond_8 → ArithCond_7
/-- 引入条件 DepMatrixDepCond。 -/ def DepCondCond_25 : Prop := DepMatrixDepCond
/-- 要求满足 SubmodLocCond。 -/ def DepCondCond_27 : Prop := NumFieldCond_3 → TypCond_2 → ArithCond_7 → DepMatrixDepCond → SubmodLocCond
/-- 要求满足 DepCond_10。 -/ def DepCondCond_11 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10
/-- 要求满足 SubmodCardCond_5。 -/ def ArithCondTypCond_2 : Prop := SubmodFamCond → SubmodCardCond_5
/-- 要求满足 FamDistCond。 -/ def ArithCondTypCond : Prop := NumFieldCond_3 → ArithAllDegreesFormCond_12 → SubmodDecCond → SubmodFamCond_2 → ArithCond_8 → FamDistCond
/-- 引入条件 PrimesLocCond。 -/ def HeightTransferCond_6 : Prop := PrimesLocCond
/-- 要求满足 StdSubmodCond。 -/ def HeightTransferCond_7 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → SubmodCardCond_7 → DepMatrixDepCond → StdSubmodCond
/-- 要求满足 SubmodSubgroupEquivCond_3。 -/
def HeightTransferCond_24 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → SubmodDecCond → SubmodTopCond → SubmodSubgroupEquivCond_3
/-- 要求满足 StdLogCond。 -/
def HeightTransferDepCondCond_2 : Prop := NumFieldCond_3 → NumFieldExpCond_2 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → SubmodSubgroupEquivCond_3 → StdLogCond
/-- 要求满足 SubmodSubgroupEquivCond_2。 -/
def HeightTransferDepCondCond_6 : Prop := NumFieldCond_3 → HtTransferA → SubmodDecCond → SubmodCond_15 → ArithCond_8 → SubmodSubgroupEquivCond_2
/-- 要求满足 BlockCopies。 -/ def DepH : Prop := ArithCond_8 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → SubmodSubgroupEquivCond_2 → BlockCopies
/-- 引入条件 PrimesSubCond_2。 -/ def DepCondHeightTransferCond : Prop := PrimesSubCond_2
/-- 引入条件 PrimesSubgroupEquivCond。 -/ def DepCondHeightTransferCond_7 : Prop := PrimesSubgroupEquivCond
/-- 引入条件 DepCond_3。 -/ def DepCondHeightTransferCond_3 : Prop := DepCond_3
/-- 要求满足 DepCond_4。 -/ def DepCondHeightTransferCond_6 : Prop := DepCond_3 → DepCond_4
/-- 要求满足 DepCond_5。 -/ def DepCondHeightTransferCond_5 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5
/-- 要求满足 DepCond_8。 -/ def DepCondHeightTransferCond_4 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → DepCond_5 → DepCond_8
/-- 要求满足 DepStdCond_4。 -/ def DepCondHeightTransferCond_2 : Prop := DepCond_3 → StdSubmodCond → SubmodLocCond → BlockCopies → DepStdCond_4
/-- 要求满足 DepStdCond。 -/ def HeightTransferDepCondCond : Prop := NumFieldCond_3 → HtTransferA → DepCond_3 → ArithCond_8 → StdLogCond → DepStdCond
/-- 要求满足 DepPrimesCond。 -/ def DepCondCond_10 : Prop := DepCond_3 → PrimesLocCond → DepPrimesCond
/-- 要求满足 DepPrimesCond_4。 -/
def DepCondCond_9 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → PrimesLocCond → DepPrimesCond → DepPrimesCond_4
/-- 要求满足 DepPrimesCond_2。 -/ def DepCondCond_6 : Prop := NumFieldCond_3 → DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_2
/-- 要求满足 ExplicitInequalitiesCond。 -/ def DepCondCond_28 : Prop := PlaceMatrixCond → DepCond_5 → ExplicitInequalitiesCond
/-- 要求满足 DepPrimesCond_5。 -/ def DepCondCond_17 : Prop := DepPrimesCond_4 → ExplicitInequalitiesCond → DepPrimesCond_5
/-- 要求满足 DepPrimesCond_3。 -/
def DepCondCond_4 : Prop := SubmodLocCond_2 → SubgroupEquivCond → ArithCond_8 → DepPrimesCond_4 → DepPrimesCond_2 → DepPrimesCond_5 → DepPrimesCond_3
/-- 要求满足 DepPrimesCond_7。 -/ def DepCondCond_7 : Prop := DepCond_3 → DepCond_5 → DepCond_8 → SubmodLocCond → SubmodCardCond_5 → FamDistCond → DepPrimesCond_7
/-- 要求满足 DepPrimesCond_9。 -/ def DepCondCond_2 : Prop := DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_4 → DepPrimesCond_9
/-- 要求满足 DepPrimesCond_6。 -/ def DepCondCond_5 : Prop := DepCond_3 → DepCond_5 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → DepPrimesCond_6
/-- 要求满足 DepPrimesCond_8。 -/ def DepCondCond_8 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → DepPrimesCond_8
/-- 要求满足 DepPrimesCond_10。 -/ def DepCondCond_3 : Prop := DepCond_3 → DepCond_4 → SubmodCardCond_5 → DepPrimesCond_10
/-- 要求满足 DepSpecialisesElimCond。 -/ def DepCondCond_14 : Prop := TypCond_2 → DepMatrixDepCond → DepSpecialisesElimCond
/-- 要求满足 DepMatrixCond_3。 -/
def DepCondCond_13 : Prop := SubmodLocCond_2 → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → SubmodCardCond_5 → FamDistCond → DepMatrixCond_3
/-- 要求满足 DepMatrixCond_4。 -/ def DepCondCond_12 : Prop := SubmodLocCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixCond_4
/-- 要求满足 DepStdCond_5。 -/
def DepCondCond_20 : Prop := DepCond_3 → DepCond_5 → StdSubmodCond → ArithCond_7 → SubmodCardCond_5 → FamDistCond → ArithCond_8 → DepMatrixCond_4 → DepStdCond_5
/-- 要求满足 DepCond_7。 -/ def DepCondCond_15 : Prop := NumFieldCond_3 → TypCond_2 → SubmodDecCond → ArithCond_8 → DepCond_7
/-- 要求满足 DepSubCond_2。 -/ def DepCondCond_19 : Prop := NumFieldCond_3 → DepSubCond_2
/-- 要求满足 DepSubCond。 -/ def DepCondCond_26 : Prop := NumFieldCond_3 → DepCond_3 → SubmodCardCond_5 → DepSubCond_2 → DepSubCond
/-- 要求满足 DepSubgroupEquivCond。 -/ def DepCondCond_21 : Prop := ArithCond_7 → DepMatrixDepCond → DepCond_10 → DepCond_7 → DepSubCond_2 → DepSubgroupEquivCond
/-- 要求满足 DepForAllDataCond。 -/ def DepCondCond_22 : Prop := NumFieldCond_3 → DepSpecialisesElimCond → DepSubCond → DepSubgroupEquivCond → DepForAllDataCond
/-- 要求满足 DepIntegralEqCond。 -/ def DepCondCond_23 : Prop := SubmodLocCond_2 → ArithCond_8 → ArithCond_7 → DepForAllDataCond → PrimesSubCond_2 → DepIntegralEqCond
/-- 要求满足 DepDist。 -/
def DepCondCond_16 : Prop := ArithAllDegreesFormCond_12 → DepCond_3 → ArithCond_7 → DepMatrixDepCond → SubmodCardCond_5 → FamDistCond → DepDist
/-- 要求满足 DepCond_9。 -/ def DepCondCond_18 : Prop := SubmodLocCond_2 → ArithCond_8 → DepMatrixDepCond → DepForAllDataCond → DepCond_9
/-- 要求满足 DepDepCondCond。 -/ def DepCondLiouvilleCond_3 : Prop := DepMatrixDepCond → DepSubCond → DepSubgroupEquivCond → DepDepCondCond
/-- 要求满足 ToBlocksCond。 -/
def DepCondLiouvilleCond_6 : Prop := NumFieldExpCond_2 → ArithCond_8 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmodSubgroupEquivCond_3 → DepMatrixCond_3 → DepCond_7 → DepSubCond → DepSubgroupEquivCond → ToBlocksCond
/-- 要求满足 Liouville。 -/
def DepCondLiouvilleCond_4 : Prop := DepCond_3 → ArithCond_7 → DepMatrixDepCond → DepCond_10 → SubmodCardCond_5 → FamDistCond → PrimesSubgroupEquivCond → DepForAllDataCond → DepIntegralEqCond → DepDist → Liouville
/-- 要求满足 NumRk。 -/ def DepLiouville : Prop := NumFieldCond_3 → NumFieldExpCond_2 → DepCond_3 → SubmodCardCond_5 → DepSubCond → DepSubgroupEquivCond → NumRk
/-- 引入条件 OrderReductionHypothesesDepCond。 -/ def DepCondLiouvilleCond_9 : Prop := OrderReductionHypothesesDepCond
/-- 引入条件 DepStdCond_2。 -/ def DepCondLiouvilleCond_2 : Prop := DepStdCond_2
/-- 要求满足 DepOrderReductionHypothesesCond。 -/
def DepCondLiouvilleCond_8 : Prop := NumFieldExpCond_2 → OrderReductionHypothesesDepCond → DepOrderReductionHypothesesCond
/-- 要求满足 DepMatrixCond_2。 -/ def DepCondLiouvilleCond_5 : Prop := DepMatrixDepCond → DepMatrixCond_2
/-- 要求满足 StdOrderReductionHypothesesCond。 -/
def DepCondLiouvilleCond_7 : Prop := OrderReductionHypothesesDepCond → DepStdCond_2 → DepMatrixCond_2 → DepStdCond_3 → DepStdCond_5 → DepCond_9 → DepDepCondCond → ToBlocksCond → Liouville → NumRk → DepOrderReductionHypothesesCond → StdOrderReductionHypothesesCond
/-- 要求满足 ContainsSpecialLinearCardCond_10。 -/ def ArithAllDegreesFormCond_19 : Prop := CardMembershipCardCond → ContainsSpecialLinearCardCond_10
/-- 要求满足 PrimesResCond。 -/ def ArithAllDegreesFormCond_35 : Prop := NumFieldPrimesCond → PrimesResCond
/-- 引入条件 LamExpCond。 -/ def ArithAllDegreesFormCond_21 : Prop := LamExpCond
/-- 要求满足 SubmodInsertRangeCond_2。 -/ def ArithAllDegreesFormCond_97 : Prop := LamExpCond → SubmodInsertRangeCond_2
/-- 要求满足 SubmodInsertRangeCond。 -/
def ArithAllDegreesFormCond_51 : Prop := NumFieldPrimesCond → ContainsSpecialLinearCardCond_10 → LamExpCond → SubmodInsertRangeCond
/-- 要求满足 LogFinrankSubmodCond。 -/ def ArithAllDegreesFormCond_36 : Prop := NumFieldExpCond_2 → LamExpCond → LogFinrankSubmodCond
/-- 要求满足 LogFinrankSubmodCond_2。 -/
def ArithAllDegreesFormCond_46 : Prop := NumFieldCond_3 → SubmodDecCond → BaseLiftCond → GeneratorsCondCardMembership → LamExpCond → SubmodInsertRangeCond_2 → SubmodInsertRangeCond → LogFinrankSubmodCond_2
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end

section -- P.M22892
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA
namespace RenamingInvSmulEqIffTheory
/-- 证明 S.SmH (g • y)。 -/ theorem transLe_2 {A : SmMask} {n : ℕ} (S : SubRead A n) {y : A.M.F} (hy : S.SmH y) (g : sgEquiv) :
    S.SmH (g • y) := ⟨hy.1.valStrictBd g, TransIsLtOne.mapTopBot hy.2.1 g, (A.actAbsEq g hy.1).trans_le hy.2.2⟩
end RenamingInvSmulEqIffTheory
open RenamingInvSmulEqIffTheory in
/-- 分情况证明条件 HeightTransferCond_27。 -/ theorem subgroupEquivArith : HeightTransferCond_27 := by
  classical
  intro hM hT num5 A n S I y δ e m finrankLog_3 withTopAux_4
  have hK := hM S
  have algMap147 : ∀ (P : A.PrA) (k : sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  refine ⟨?_, fun hAddLeFoldl h => ?_⟩
  · obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval.val6 S.W (fun P J => P ∉ B1A →
        ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (J : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : sgEquiv, moveVar h V = V → h • w = w) ∧ (∀ g : sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e)
      (fun P J J' hJA hq hP => by
        obtain ⟨Γ, V, w, hE, hrestA⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval.dependsOnAux_10 hE hJA, hrestA⟩)
      (fun P hP => by
        by_cases logHt8 : P ∈ B1A
        · exact ⟨∅, fun h => absurd logHt8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestA⟩ := h1 P hP logHt8
          obtain ⟨J, hJA⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJA, overIndep_2, hrestA⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Aux : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) := Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have oneInfty2 : Arithmetic.E.UnivFilterH.DisjointRenamingCond I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Aux, (ResGeo.EquivPermH.renaming hEx).1⟩
    refine ⟨g, oneInfty2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmodFinrankBound : S.EvalGtNcard m fun P => ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (N₀ : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : sgEquiv, moveVar h V = V → h • w = w) ∧ (∀ g : sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e :=
      ⟨B1A, hB1, fun P hP logHt8 => hN₀ P hP logHt8⟩
    refine hK.mono (hK.and hSubmodFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesAux_23, overIndep_2, hfix, homMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algMap147 Q g] at h2b
    have hDependsOnEq_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MAI) : Set MAI) :=
      Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval.dependsOnAux_10 primesAux_23 (Finset.subset_union_right.trans hsub)
    have hGDivisibility := Arithmetic.E.UnivFilterH.ExpBd.Indep.disjointMonoRight V I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl hDependsOnEq_6 hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g V) V, (APF.RMA.box w (g • w)), hGDivisibility.2, fun h hh => ?_,
      fun g' => (num5 (A.rkBd Q) V w δ overIndep_2.1 hfix homMove).2 g g' hGDivisibility.1, ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (APF.RMA.box w (g • w)) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.rkBd Q) h w (g • w)
        _ = (APF.RMA.box w (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q (APF.RMA.box y (g • y))) (APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y)) (APF.RMA.box w (g • w))
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homMove, hdist⟩, -, -, distAux_13, -⟩ :=
      hK.cardAux_4 (hK.and withTopAux_4 hTr) hAddLeFoldl
    rw [algMap147 P h] at distAux_13
    have hx := (num5 (A.rkBd P) V x δ overIndep_2.1 hfix homMove).1 h
    have a1 := dist_triangle4 (A.reduceFil P y) x (h • x) (h • A.reduceFil P y)
    have b1A := dist_smul h x (A.reduceFil P y)
    have b2A := dist_comm x (A.reduceFil P y)
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M00260
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
open APF.ResGeo (pairV SameLaw)
namespace SubmodLocCond_4
variable {Γ : Type}
/-- 逐步推得关于SameLaw的断言。 -/ theorem allInjEq {E₁ E₂ E₃ E₄ : MSS → Γ} (h : Indep (pairV E₄ E₃) (pairV E₂ E₁)) (indepAux_50 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pairV (pairV E₄ E₃) (pairV E₂ E₁)) (pairV (pairV E₄ E₁) (pairV E₂ E₃)) := by
  have all : ∀ a b c d : Γ, eventProb (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      eventProb (fun ω => E₄ ω = a) * eventProb (fun ω => E₁ ω = b) * (eventProb (fun ω => E₂ ω = c) * eventProb fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, indepAux_50.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (ResGeo.ExpDep.propextSmEq fun ω => by tauto)))
  ring
/-- 逐点验证 moveVar g⁻¹ (moveVar g E) = E。 -/ theorem eIdL (g : sgEquiv) (E : MSS → Γ) : moveVar g⁻¹ (moveVar g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SubmodLocCond_4
open SubmodLocCond_4
/-- 逐点验证条件 HeightTransferCond_19。 -/ theorem locFix : HeightTransferCond_19 := by
  intro K _ W Γ E x δ loc fix cardBd
  have statement_eq_proof_type : ∀ a b : sgEquiv, moveVar a E = moveVar b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (moveVar b⁻¹) e).trans (eIdL b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have mat15 : ∀ a b : sgEquiv, Indep (moveVar a E) (moveVar b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.locA b⁻¹
    rw [eIdL] at h'
    have := cardBd (b⁻¹ * a) h'
    rwa [← dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResGeo.ExpDep.exDependsOn loc (loc.locA h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResGeo.exDisjoint I ∅
    rw [Finset.union_empty] at disjointSpan
    have hg := elimNeZero.dependsOn4 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := cardBd g (ResGeo.indepA hg hE disjointSpan)
    have d₂ := mat15 g h (ResGeo.indepA hg hh disjointSpan)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pairV (moveVar (g' * g) E) (moveVar g' E)) (pairV (moveVar g E) E) := h
    have hDistEqMono : dist x (g' • x) ≤ δ := cardBd g' (h'.mono (ResGeo.ExpDep.smInj2 _ _) (ResGeo.ExpDep.smInj2 _ _))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ := mat15 _ g (h'.mono (ResGeo.ExpDep.smInj _ _) (ResGeo.ExpDep.smInj _ _))
    obtain ⟨γ, hγ⟩ := ResGeo.conj' (h'.1.evalEqZero h'.2.1) (((loc.locA (g' * g)).evalEqZero loc).evalEqZero ((loc.locA g).evalEqZero (loc.locA g')))
      (allInjEq h' (h₂₁.locA g') h₂₁ (ResGeo.ExpDep.locA6 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x := (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : sgEquiv) (y z : W.M.F), a • (APF.RMA.box y z) = (APF.RMA.box (a • y) (a • z)) := W.sgAbsEq2
    have diag : dist (APF.RMA.box (g' • x) (g • x)) (APF.RMA.box x ((g' * g) • x)) = dist (APF.RMA.box x (g • x)) (APF.RMA.box (g' • x) ((g' * g) • x)) := by
      rw [← dist_smul γ (APF.RMA.box x (g • x)), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (APF.RMA.box x z) (APF.RMA.box (g' • x) z) ≤ δ := fun z =>
      (distBd _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (APF.RMA.box y (g • x)) (APF.RMA.box y ((g' * g) • x)) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBd _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBd4 (APF.RMA.box x (g • x)) (APF.RMA.box (g' • x) (g • x)) (APF.RMA.box x ((g' * g) • x)) (APF.RMA.box (g' • x) ((g' * g) • x))
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M94567
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA RenamingInvSmulEqIffTheory
open APF.ResGeo (pairV smSz)
/-- 分情况证明条件 HeightTransferCond_55。 -/ theorem submodSizeMono : HeightTransferCond_55 := by
  classical
  intro hM hT hX num5 A n S I₀ I y δ e m hI finrankLog_3 withTopAux_4
  have sub : ResGeo.DetBy (smSz I₀) (smSz I) := smSz2 ((ResGeo.ExpDep.dependsSz I₀).mono (Finset.coe_subset.2 hI))
  have hK := hM S
  have algMap147 : ∀ (P : A.PrA) (k : sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  refine ⟨?_, fun hAddLeFoldl h hMap => ?_⟩
  · obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval.val6 S.W (fun P J => P ∉ B1A →
        ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (J : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : sgEquiv, DifferentiableIcc I₀ h → moveVar h V = V → h • w = w) ∧
        (∀ g : sgEquiv, DifferentiableIcc I₀ g → Indep (moveVar g V) (pairV V (smSz I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e)
      (fun P J J' hJA hq hP => by
        obtain ⟨Γ, V, w, hE, hrestA⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval.dependsOnAux_10 hE hJA, hrestA⟩)
      (fun P hP => by
        by_cases logHt8 : P ∈ B1A
        · exact ⟨∅, fun h => absurd logHt8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestA⟩ := h1 P hP logHt8
          obtain ⟨J, hJA⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJA, overIndep_2, hrestA⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Aux : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Impl : Disjoint K' ((I ∪ N₀) \ I) := Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have oneInfty2 : Arithmetic.E.UnivFilterH.DisjointRenamingCond I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Aux, (ResGeo.EquivPermH.renaming hEx).1⟩
    refine ⟨g, oneInfty2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmodFinrankBound : S.EvalGtNcard m fun P => ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (N₀ : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : sgEquiv, DifferentiableIcc I₀ h → moveVar h V = V → h • w = w) ∧
        (∀ g : sgEquiv, DifferentiableIcc I₀ g → Indep (moveVar g V) (pairV V (smSz I₀)) → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e :=
      ⟨B1A, hB1, fun P hP logHt8 => hN₀ P hP logHt8⟩
    refine hK.mono (hK.and hSubmodFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesAux_23, overIndep_2, hfix, homMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algMap147 Q g] at h2b
    have hDependsOnEq_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MAI) : Set MAI) :=
      Arithmetic.E.UnivFilterH.ExpBd.TranscendentalEval.dependsOnAux_10 primesAux_23 (Finset.subset_union_right.trans hsub)
    obtain ⟨matrixAux_172, free⟩ := hX V I ((I ∪ N₀) \ I) K' g hd1Aux hd2Impl hDependsOnEq_6 hEx overIndep_2
    have neBotIffMemIff := matrixAux_172.mono hI
    have copy : Indep (moveVar g V) (pairV V (smSz I)) := free.mono (fun _ _ e => e) fun _ _ e => Prod.ext (smSz2 hDependsOnEq_6 _ _ e)
      (smSz2 ((ResGeo.ExpDep.dependsSz I).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    refine ⟨Γ × Γ, pairV (moveVar g V) V, (APF.RMA.box w (g • w)), (copy.elimA overIndep_2).1, fun h hMap hh => ?_, fun g' copyAux =>
      (num5 (A.rkBd Q) V I₀ w δ (overIndep_2.mono (fun _ _ e => e) sub) hfix homMove).2 g g' neBotIffMemIff copyAux (copy.mono (fun _ _ e => e)
        fun _ _ e => Prod.ext (congrArg Prod.fst e :) (sub _ _ (congrArg Prod.snd e))), ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hMap hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) ((neBotIffMemIff.fderivE.mul hMap).mul neBotIffMemIff) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (APF.RMA.box w (g • w)) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.rkBd Q) h w (g • w)
        _ = (APF.RMA.box w (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q (APF.RMA.box y (g • y))) (APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y)) (APF.RMA.box w (g • w))
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homMove, hdist⟩, -, -, distAux_13, -⟩ :=
      hK.cardAux_4 (hK.and withTopAux_4 hTr) hAddLeFoldl
    rw [algMap147 P h] at distAux_13
    have hx := (num5 (A.rkBd P) V I₀ x δ (overIndep_2.mono (fun _ _ e => e) sub) hfix homMove).1 h hMap
    have a1 := dist_triangle4 (A.reduceFil P y) x (h • x) (h • A.reduceFil P y)
    have b1A := dist_smul h x (A.reduceFil P y)
    have b2A := dist_comm x (A.reduceFil P y)
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M21652
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0 SubmodLocCond_4
open APF.ResGeo (pairV smSz)
open APF.ResGeo.ExpDep (smInj smInj2 smInjSm)
/-- 逐点验证条件 HeightTransferCond_53。 -/ theorem exchangeInd : HeightTransferCond_53 := by
  intro exchange K _ W Γ E I₀ x δ ind fix cardBd
  classical
  have loc := ind.1
  have statement_eq_proof_type : ∀ a b : sgEquiv, DifferentiableIcc I₀ a → DifferentiableIcc I₀ b → moveVar a E = moveVar b E → a • x = b • x := fun a b isNonarchimedeanFactorial cardFac e => by
    have := fix (b⁻¹ * a) (cardFac.fderivE.mul isNonarchimedeanFactorial) ((congrArg (moveVar b⁻¹) e).trans (eIdL b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have mat15 : ∀ a b : sgEquiv, DifferentiableIcc I₀ a → DifferentiableIcc I₀ b → Indep (moveVar a E) (pairV (moveVar b E) (smSz I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b isNonarchimedeanFactorial cardFac h => by
    have h' : Indep (moveVar (b⁻¹ * a) E) (pairV (moveVar b⁻¹ (moveVar b E)) (moveVar b⁻¹ (smSz I₀))) := h.locA b⁻¹
    rw [eIdL, cardFac.fderivE] at h'
    have := cardBd (b⁻¹ * a) (cardFac.fderivE.mul isNonarchimedeanFactorial) h'
    rwa [← dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h hMap => ?_, fun g g' neBotIffMemIff copyAux h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResGeo.ExpDep.exDependsOn loc (loc.locA h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResGeo.exDisjoint (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at disjointSpan
    have sub : (I : Set MAI) ⊆ (I₀ ∪ I \ I₀ : Finset MAI) := Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨neBotIffMemIff, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, disjointSpan.2.symm⟩) disjointSpan.1
      (hE.mono sub) elimNeZero ind
    have copy : ∀ E' : MSS → Γ, DependsOn E' (I : Set MAI) → Indep (moveVar g E) (pairV E' (smSz I₀)) := fun E' d =>
      free.mono (smInjSm _) fun _ _ e => Prod.ext (smSz2 (d.mono sub) _ _ e) (smSz2
        ((ResGeo.ExpDep.dependsSz I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (cardBd g neBotIffMemIff (copy E hE)) (mat15 g h neBotIffMemIff hMap (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (pairV (moveVar (g' * g) E) (moveVar g' E)) (pairV (pairV (moveVar g E) E) (smSz I₀)) := h
    have hDistEqMono : dist x (g' • x) ≤ δ := cardBd g' copyAux (h'.mono (smInj2 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ := mat15 _ g (copyAux.mul neBotIffMemIff) neBotIffMemIff (h'.mono (smInj _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (moveVar g E) E := h₂₁.mono (smInjSm _) (smInj _ _)
    have four := (h'.elimA (h₂₁.elimA ind).1).1
    have powEqZ_2 : Indep (pairV (pairV (moveVar (g' * g) E) E) (pairV (moveVar g E) (moveVar g' E))) (smSz I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (smInjSm _)
    obtain ⟨γ, hγ⟩ := ResGeo.conj' (four.1.evalEqZero four.2.1) (powEqZ_2.1.evalEqZero powEqZ_2.2.1)
      (ResGeo.ExpDep.extIffHE four powEqZ_2 (allInjEq (h'.mono (smInjSm _) (smInj _ _)) (two.locA g')
        two (ResGeo.ExpDep.locA6 loc g')) fun _ => rfl)
    have hCopy : DifferentiableIcc I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (statement_eq_proof_type _ _ (hCopy.mul (copyAux.mul neBotIffMemIff)) (copyAux.mul neBotIffMemIff) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x := (mul_smul γ _ x).symm.trans (fix _ (hCopy.mul copyAux) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (hCopy.mul neBotIffMemIff) neBotIffMemIff (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ hCopy copyAux (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
    have box : ∀ (a : sgEquiv) (y z : W.M.F), a • (APF.RMA.box y z) = (APF.RMA.box (a • y) (a • z)) := W.sgAbsEq2
    have diag : dist (APF.RMA.box (g' • x) (g • x)) (APF.RMA.box x ((g' * g) • x)) = dist (APF.RMA.box x (g • x)) (APF.RMA.box (g' • x) ((g' * g) • x)) := by
      rw [← dist_smul γ (APF.RMA.box x (g • x)), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (APF.RMA.box x z) (APF.RMA.box (g' • x) z) ≤ δ := fun z =>
      (distBd _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (APF.RMA.box y (g • x)) (APF.RMA.box y ((g' * g) • x)) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBd _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBd4 (APF.RMA.box x (g • x)) (APF.RMA.box (g' • x) (g • x)) (APF.RMA.box x ((g' * g) • x)) (APF.RMA.box (g' • x) ((g' * g) • x))
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M62629
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
namespace ElimLogCond
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 将 range、arithmeticOrder 等组织成一组数据。 -/ structure FieldEqSubmatrixCond (L : LiftData A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤ Real.exp L.x ∧ 4 ≤ L.ρ
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧ (((K + 2 : ℕ) : ℝ) + 1) * log7 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + logAux_6 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  lamBinEntropy_2 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) * (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  placeForm : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤ (2 + K / 2) * (L.ε / 2)
  mvP4 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 → (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧ L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- 清除分母后证明 FieldEqSubmatrixCond L (8 * L.U ^ 5)。 -/ theorem sumEqSm (h : L.LamLowDepData) : FieldEqSubmatrixCond L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, instIsUltrametricDistMat⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, lamBinEnt, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, real18, -, -⟩, sz, -, H1, x⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have rkEqSm : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have modelAux_3 : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [rkEqSm (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (modelAux_3.trans (pow_le_pow_right₀ U1Impl hi))
  have valueNeZero_21 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := (one 36).trans J
  have coeffIffRange : m * L.ρ ≤ L.S.ratFuncSubmodule := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMulEq_17 : (m : ℝ) * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
  have hLeTransEq_14 : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [rkEqSm (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have R1A : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have c0 := L.S.bGt.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMulEq_17 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.ratFuncSubmodule → L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have logAbs : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hMulEqOneLeMulOfOneLeOfOneLe_3 : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have hJA : L.J ≤ L.h := by
    rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)]) (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftData.top, LiftData.h]; field_simp
  have valueNeZero_2 : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hAevalEq_11 : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftData.ε]; field_simp
  have hPowEqLeOfMulLeMulLeft : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hAevalEq_11, ← pow_add]; exact lam) (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ coeffIffRange, ?_, ?_, by exact_mod_cast hLeTransEq_14⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, valueNeZero_2⟩, ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [rkEqSm (show 6 < 7 by norm_num), rkEqSm (show 7 < 8 by norm_num), rkEqSm (show 8 < 9 by norm_num), rkEqSm (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.real18 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [rkEqSm (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _)) (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) real18]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [rkEqSm (show 1 < 4 by norm_num)]
  · rw [← hm, log7]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12) (mul_nonneg (by linarith) (logAbs (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) R1A)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((logAbs (by linarith)).2.trans (by linarith)) (logAbs (by linarith)).1 (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (logAbs (by linarith)).1 ((logAbs (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 0 < 12 by norm_num)]) hMulEq_17 (by positivity) (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (rkEqSm (show 18 < 60 by norm_num)) xNeZeroIsHomogeneousXNotMem
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, logAux_6, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hMulEqOneLeMulOfOneLeOfOneLe_3
    have t := term (i := 60) (logAbs one').1 ((logAbs one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 60 by norm_num)]) hMulEq_17 (by positivity) (by positivity)))
    have hT : L.J ≤ L.top := hJA.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [rkEqSm (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have pSL : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.hValuePos_2.le
    have a₁ := mul_le_mul_of_nonneg_right hMulEq_17 pSL
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [rkEqSm (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith) (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) valueNeZero_2) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.hValuePos_2.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨valueNeZero_21.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ U1Impl (show 6 ≤ 30 by norm_num)]
  · intro r e tendstoGtAtTop e0 he r₁ r₂
    rw [eK, LiftData.κ₁, ← hε] at *
    have hMulEqBy_9 : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) tendstoGtAtTop two_ne_zero).1 (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ tendstoGtAtTop (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.hValueNonneg_3 (by positivity)) (by positivity)
        _ = _ := by rw [hAevalEq_11]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hAevalEq_11]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [hAevalEq_11]; ring
    have hMulEqLeMulOfOneLeLeft_7 : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le U1Impl
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [rkEqSm (show 5 < 25 by norm_num), one 5]) (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) valueNeZero_21.le).trans_eq (by rw [hAevalEq_11]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 := fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (rkEqSm hij) (sq_nonneg ε))
    have hHeight_3 := w (show 6 < 9 by norm_num)
    have hHeight_2 := w (show 7 < 9 by norm_num)
    have hHeight := w (show 8 < 9 by norm_num)
    have hHeight_4 := w (show 9 < 10 by norm_num)
    have hPowEq_196 : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (rkEqSm (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨valueNeZero_21, lo, by linarith, by linarith, by linarith⟩
end ElimLogCond
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M43902
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
namespace ElimLogCond
section Weights
variable {n : ℕ} (j : Fin n)
/-- 改写后证明subMemL的比较关系。 -/ theorem subMembershipEq_31 (l : ℕ) : subMemL (fun i => arithmeticAllDegreesForm_4 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [subMemL, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h]) (by simp)]
  simp [arithmeticAllDegreesForm_4]
/-- 分情况证明和式的比较关系。 -/ theorem sumEqSub_6 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp), if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
/-- 分情况证明和的比较关系。 -/ theorem subMembershipEqAdd_2 (l : ℕ) : subMemL (fun i => arithmeticAllDegreesForm_4 j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [subMemL, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [arithmeticAllDegreesForm_4, if_true]; split_ifs <;> rfl, sumEqSub_6 j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
/-- 分情况证明SubMem的等式。 -/
theorem lamBound_6 : SubMem (fun i => arithmeticAllDegreesForm_4 j (false, i)) fun i => arithmeticAllDegreesForm_4 j (true, i) := fun l => by
  simp only [subMembershipEq_31, subMembershipEqAdd_2]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
/-- 分情况证明差的等式。 -/ theorem subEqCard3 (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (false, i)) - Ultralimits.eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_4 j (true, i)) = κ := by
  rw [Ultralimits.eNNRealLeMetric, Ultralimits.eNNRealLeMetric, Finset.sum_eq_single j (fun i _ h => by simp [arithmeticAllDegreesForm_4, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [arithmeticAllDegreesForm_4, if_true]; split_ifs <;> simp, sumEqSub_6 j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [arithmeticAllDegreesForm_4]
    ring
  · simp [arithmeticAllDegreesForm_4, Nat.eq_zero_of_not_pos h]
/-- 分情况证明和式的比较关系。 -/ theorem sumBound_41 {A : SmMask} (S : SubRead A n) :
    S.κ ≤ valLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ∧ valLtOne S (arithmeticAllDegreesForm_4 j) 0 ^ 2 ≤ n * S.κ * (∑ q, (arithmeticAllDegreesForm_4 j q : ℝ)) ^ 2 := by
  have mvPA := S.hValueNonneg_3
  have g0A : ∀ x y, 0 ≤ cardEqT Bool n S.κ x y := fun x y => by unfold cardEqT; split_ifs <;> positivity
  have g1 : ∀ x y, cardEqT Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold cardEqT
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ mvPA
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g0A x y)) (NNReal.coe_nonneg _)
  simp only [valLtOne, singleLe, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (arithmeticAllDegreesForm_4 j x : ℝ) * cardEqT Bool n S.κ x y * arithmeticAllDegreesForm_4 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [arithmeticAllDegreesForm_4, cardEqT, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left mvPA (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (arithmeticAllDegreesForm_4 j x).coe_nonneg (arithmeticAllDegreesForm_4 j y).coe_nonneg)
    linarith
end Weights
/-- 给出 finsuppEqAdd 的逐点定义。 -/ def finsuppEqAdd {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
/-- 以 Sum.elim (fun α => N * v (.inr α)) 0 定义此量。 -/ def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
/-- 以 if (v : ℕ) < 2 then 1 else 2⁻¹ 定义此量。 -/ def ncardCard {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹
/-- 逐点验证和的等式。 -/ theorem shiftGt_3 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    TopBotCond (fun v => v + shift N v) (finsuppEqAdd w 0) (finsuppEqAdd w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [natDeg, finsuppEqAdd, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
/-- 利用外延性证明矩阵的等式。 -/ theorem matrixEq_285 {A : SmMask} {𝒜 : Type} (P : A.PrA) (w : 𝒜 → A.psIdl) (s : A.psIdl) :
    (Matrix.of fun α l => P.2 (finsuppEqAdd w s α l)) =
      matrixAux_83 (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (finsuppEqAdd w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [finsuppEqAdd, matrixAux_83]
/-- 改写后证明左端表达式等于 2 * a + K * b。 -/ theorem sumEqAdd_5 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
/-- 求出 ∑ v : Fin (K + 2), (ncardCard v : ℝ) 的等价表达式。 -/ theorem minEqQ (K : ℕ) : ∑ v : Fin (K + 2), (ncardCard v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold ncardCard; split_ifs <;> simp, sumEqAdd_5]
  ring
/-- 以 ∑ v, r * (r - dist (u v) (z v)) 为上界。 -/
theorem powLeDist_5 (mulReal : MetricSpaceDistCond) {X : Type} [MetricSpace X] [RMA X] [CAT0 X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, radius (z v) = r) (hy : ∀ v, radius (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sumEqAdd_5]
    field_simp
    ring
  · have triA := dist_triangle (u v) (ncardCard v • y v) (z v)
    have hu := hu v
    unfold ncardCard at triA hu
    split_ifs at triA hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at triA hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) tendstoGtAtTop.le
    · have := mulReal (y v) (z v) r e (hz v) (hd v) tendstoGtAtTop he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) tendstoGtAtTop.le
/-- 逐步推得 h * (S - h) ≤ k * κ₁。 -/ theorem mulBd15 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (mvPA : 0 ≤ k) (e0 : 0 ≤ e) (valueNeZero_21 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (EvalEvalCondition : 0 ≤ G) (submonoidAux : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg mvPA (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos valueNeZero_21)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) mvPA
end ElimLogCond
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M00884
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId)
namespace ElimLogCond
variable {A : SmMask} {n : ℕ} {S : SubRead A n} {P : A.PrA} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.psIdl} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.psIdl} {E : FilterPrimesPrimes A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.rkBd P).M.F} {x : (A.rkBd P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (valE2 : LocU fun ω α => E α ω) (frame : MatrixCond_2 P (finsuppEqAdd w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)))
  (hd : ∀ v, dist (y v) (S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ e) (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) ≤ 1)
include hP valE2 frame inj unit hd hu hx
/-- 分情况证明距离的比较关系。 -/ theorem distLeAdd_20 : dist x ((∑ v : Fin (K + 2), ncardCard v) • S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N ncardCard (P.2 s) valE2 frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold ncardCard; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrixEq_285] at exact
  have evalBd := (distBd22 P.1 (N := fun v => oneCl (N v : ZMod P.1)) (PrimesMass.injGtMod.comp inj) u
    (fun v => ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) (onePointSubfield_2 (P.2 s))).1
  have sum : ∑ v, dist (u v) (ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have triA := dist_triangle (u v) (ncardCard v • y v) (ncardCard v • S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)
      rw [RMA.distE] at triA
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBd.trans sum)) exact).trans_eq (by ring))
/-- 以 radius x.negShift * r 为上界。 -/
theorem powLeMul_13 (mulReal : MetricSpaceDistCond) {r ρ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, radius (y v) = ρ)
    (hr : ∀ t, radius (S.mvPEqEval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E) = r ∧ (S.mvPEqEval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E).mom1 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ radius x.negShift * r := by
  have hm : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have evalEqMap := (S.cont P hP).evalEqMap E _ (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) valE2 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => lamBound_6 j) inj unit
  simp only [← map_intCast P.2, ← matrixEq_285, subEqCard3, Finset.univ_unique, Finset.sum_singleton] at evalEqMap
  have hDistBound_18 : ∑ v, r * (r - dist (u v) (S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)) - S.κ ≤
      cPair (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) (S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E) :=
    (hr 0).1 ▸ evalEqMap
  have oneInf := powLeDist_5 mulReal tendstoGtAtTop he (fun v => (hr (N v)).1) hy hd hu
  have opTgt := matLeDist (S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E)
    (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) x
  have cs := (abs_le.1 (matLeMul x.negShift (S.mvPEqEval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E).negShift)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2F.rBd2 hm _).trans_eq (hr s).1) (valNN x.negShift)
  rw [L2F.matE23 hm, (hr s).2, mul_zero, sub_zero, matE] at cs
  rw [(hr s).1, dist_comm, matE] at opTgt
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end ElimLogCond
open ElimLogCond
/-- 分情况证明条件 TypCondCardCondCond。 -/ theorem housePoint : TypCondCardCondCond := by
  intro algMapGt house point move boxFrame finishAux_8 mulReal finish A n L hN 𝒜 _ _ z z' w j u D c ok completionE u0 hu lift Z hElimGt
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.psIdl) = finsuppEqAdd w 0 := by
    funext b l
    cases b <;> cases l <;> simp [finsuppEqAdd]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, lab, hD⟩, rep⟩ := lift Z hElimGt
  obtain ⟨K, un⟩ : ∃ K, FieldEqSubmatrixCond L K := ⟨_, sumEqSm hN⟩
  have M := algMapGt L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have cUA : (c : ℝ) ≤ L.U := by exact_mod_cast ok.logLeRk
  have hAlgebraMapNeZero_2 := hN.arithmeticOrder.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have evalEqZero_3 : L.S.FamA Z L.π := fun P hP => ((boxFrame Z _ L.x hElimGt).1 L.S ok.facBd P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.1)⟩
  obtain ⟨N, aevalAux_81⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [aevalAux_81]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), aevalAux_81]
    omega
  have atTopAlgebraMap : ∀ v, ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((boxFrame Z _ L.x hElimGt).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.arithmeticOrder.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [completionE α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using atTopAlgebraMap
  have msLeVolume : ∀ v : Fin (K + 2), ∃ y', A.FamInter L.ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := fun v => by
    unfold ncardCard
    split_ifs
    · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, opTgt⟩ := A.suppLeDist fin lab.exComputableCase 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, opTgt⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj opTgt using msLeVolume
  obtain ⟨C⟩ := L.S.bGt.evalEqMap.cardAux_4 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [aevalAux_81, aevalAux_81] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.valStrictBd _, TransIsLtOne.mapTopBot (obj v).2.1 _⟩
  have hSumEqBy : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.actAbsEq (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, minEqQ]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.psIdl) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hByEq_47 : modularCard.varLocalHeight (u : A.psIdl) ≤ L.J := by
    have := (house (0 : A.psIdl) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right cUA un.height.1
  have red := finishAux_8 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (hSumEqBy.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.lamBinEntropy_2.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.lamBinEntropy_2.1]) fun _ _ h => h
  have oneInf : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) → ∀ E,
      ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFil P (g v • y)) (L.S.mvPEqEval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFil P (g v • p v)) (ncardCard v • A.reduceFil P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hElimGt.1 (off v) (shiftGt_3 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← SmMask.resE, show (ncardCard v • g v • y : A.M.F) = g v • ncardCard v • y from (A.toGsGeo.sgAbsEq _ _ _).symm]
      refine ((SmMask.distBd3 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, dist_smul]
      exact opTgt v⟩
  have frames : ∀ P ∈ L.S.W, MatrixCond_2 P (finsuppEqAdd w 0) → ∀ t, MatrixCond_2 P (finsuppEqAdd w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := evalEqZero_3 P hP
    have := ((point L.S P _ E hP f hE.1).mvPDvdEval (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show matrixAux_31 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (finsuppEqAdd w 0) = finsuppEqAdd w t by
      funext b l; cases b <;> cases l <;> simp [finsuppEqAdd, matrixAux_31]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), ncardCard v := ⟨_, rfl⟩
  have algMap6 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, minEqQ]
  have placeForm : ∀ P ∈ L.S.W, L.S.MatrixCondZModCond P Z (finsuppEqAdd w 0) (arithmeticAllDegreesForm_4 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.reduceFil P (C.rHBd u))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (g v • p v)) (onePointSubfield_2 (P.2 u))) ≤ 1 → ∀ E, ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFil P (C.rHBd u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) ≤ k * (c * L.ε + L.ε / 2) := fun P hP h E hE => by
      have := distLeAdd_20 (x := A.reduceFil P (C.rHBd u)) (s := (u : A.psIdl)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (oneInf P hP h.1 E hE).1 (oneInf P hP h.1 E hE).2 h.2.2.2
      rw [algMap6, hk]
      linarith [un.placeForm.2.2]
  have height : A.D (C.rHBd u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.cardAux_4 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.lamBinEntropy_2.2.2.2) un.lamBinEntropy_2.2.2.1)
    obtain ⟨E, dist12⟩ := evalEqZero_3 P hP
    have hE : ZMod2 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨dist12.1, dist12.2.trans (by linarith)⟩
    have hx := hx.trans un.placeForm.2.1
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.placeForm.1.le
    have normLeEval := sumBound_41 j L.S
    obtain ⟨valueNeZero_21, lo, small, G₁, G₂⟩ := un.mvP4 (valLtOne L.S (arithmeticAllDegreesForm_4 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right cUA un.placeForm.1.le)
      normLeEval.1 (normLeEval.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.hValueNonneg_3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (arithmeticAllDegreesForm_4 j) (arithmeticAllDegreesForm_4 j)).2
    have exMatFull : ∀ (a : sgEquiv) (x : A.M.F), radius (a • x) = radius x := fun a x =>
      (pow_left_inj₀ (valNN _) (valNN _) two_ne_zero).1 (by rw [← matEqPow, ← matEqPow]; exact A.toGsGeo.mat34 a x x)
    have tendstoGtAtTop := (half_pos valueNeZero_21).trans_le lo
    have low := powLeMul_13 hP hE.1 h.1 inj unit (oneInf P hP h E hE).1 (oneInf P hP h E hE).2 hx mulReal tendstoGtAtTop small
      (fun v => (SmMask.res3 P _).trans (exMatFull _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have statement_eq_proof_type : radius (A.reduceFil P (C.rHBd u)).negShift = radius (C.rHBd u).negShift := by
      rw [L2F.negShift, SmMask.resE2, ← SmMask.res9, SmMask.res3, L2F.negShift]
    have up : radius (C.rHBd u).negShift ≤ k * (valLtOne L.S (arithmeticAllDegreesForm_4 j) 0 + (c * L.ε + L.ε / 2)) := by
      have triA : radius (A.reduceFil P (C.rHBd u)) ≤ _ + RMA.radius (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) :=
        dist_triangle (A.reduceFil P (C.rHBd u)) (k • L.S.mvPEqEval (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) P E) 0
      rw [SmMask.res3, val3, (hr u).1] at triA
      linarith [L2F.rBd2 hm (C.rHBd u), placeForm P hP ⟨h, inj, unit, hx⟩ E hE]
    have sumBound_17 : ∑ v, radius (g v • p v).negShift ≤ (2 + K / 2) * radius y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * radius y + 2) fun v _ => ?_).trans_eq ?_
      · have triA : radius (p v) ≤ _ + RMA.radius (ncardCard v • y) := dist_triangle (p v) (ncardCard v • y) 0
        rw [val3] at triA
        linarith [L2F.rBd2 hm (g v • p v), exMatFull (g v) (p v), opTgt v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
        simp
        ring
    rw [statement_eq_proof_type] at low
    have mvPA := L.S.hValueNonneg_3
    have mvP4 := mulBd15 (S := ∑ v, radius (g v • p v).negShift) (valNN _) k.coe_nonneg (by linarith [un.placeForm.1]) valueNeZero_21 lo up
      (by linarith [mul_le_mul_of_nonneg_right sumBound_17 tendstoGtAtTop.le]) (by positivity) G₁ G₂
    have law := L.S.bGt.evalEqMap.mvP4 C u u0 neg
    have := mul_le_mul_of_nonneg_left mvP4 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [algMap6] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', coeffEqAeval⟩ := finish L hN Z Z id (finsuppEqAdd w u) (finsuppEqAdd w u) (arithmeticAllDegreesForm_4 j) (C.rHBd u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, algMap6]; positivity) (L.S.bGt.evalEqMap.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [SubRead.mvPEqEval, (L.S.cont P hP).matNeZero.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact placeForm P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.placeForm.2.1⟩ E hE⟩) evalEqZero_3 hElimGt.1
    (le_trans (show eventProb (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [ResGeo.eventProb]) hAlgebraMapNeZero_2.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at coeffEqAeval
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M90449
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA
namespace SubmodTopCond
variable {p : ℕ} [Fact p.Prime]
/-- 逐点验证 IsFrame (matrixAux_83 top bot s M)。 -/ theorem matrixTop {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittVectorSubfieldCarrier p) {M : Matrix σ 𝒜 (WittVectorSubfieldCarrier p)} (hM : IsFrame M) :
    IsFrame (matrixAux_83 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → ResGeo.PFC p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixAux_83, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul, map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this
/-- 利用外延性证明矩阵的等式。 -/ theorem matrixEq_595 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ] (f : R →+* WittVectorSubfieldCarrier p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) : (Matrix.of fun α l => f (matrixAux_31 top bot (fun _ => c) w α l)) =
      matrixAux_83 top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [matrixAux_31, matrixAux_83, map_add, map_sum, apply_ite f, map_mul]
end SubmodTopCond
/-- 逐步推得条件 HeightTransferCond_13。 -/ theorem topBot_6 : HeightTransferCond_13 := by
  intro parAux_21 typCond_2 hRed A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ hsN hH hX hT hrep
  refine (parAux_21 S).mono ((parAux_21 S).and hrep (hRed S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, hvAux⟩, hunitAux_12, hunit, hred⟩
  have hMatrixEq_102 : IsFrame (matrixAux_83 top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) := SubmodTopCond.matrixTop hinj _ hfr
  have hFrMembership : MatrixCond_2 P (matrixAux_31 top bot (fun _ => s) w) := by
    unfold MatrixCond_2
    rw [SubmodTopCond.matrixEq_595]
    exact hMatrixEq_102
  refine ⟨hFrMembership, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (WittVectorSubfieldCarrier P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.rkBd P).M.F := fun v => S.ξ P.1 E (matrixAux_83 top bot ((N v : ℤ) : WittVectorSubfieldCarrier P.1) M) a with cardAux_146
  set Y := S.ξ P.1 E (matrixAux_83 top bot (P.2 s) M) a with hKAlgebraMap
  have hy : ∀ v, S.mvPEqEval (matrixAux_31 top bot (fun _ => (N v : A.psIdl)) w) a P E = y v := fun v => by
    simp only [cardAux_146, SubRead.mvPEqEval, SubmodTopCond.matrixEq_595, map_intCast, hM]
  have hY : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) a P E = Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmodTopCond.matrixEq_595, hM]
  have hValEq4 : S.mvPEqEval (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [hKAlgebraMap, SubRead.mvPEqEval, SubmodTopCond.matrixEq_595, hM]
    exact cont.matNeZero.smul _ _ _ _ hU hMatrixEq_102
  set r := valLtOne S a 0 with aevalCoeff_6
  have logAux_151 : radius Y = r := hY ▸ ((typCond_2 S P _ E hP hFrMembership hU).metric a a).2.1
  have hny : ∀ v, radius (y v) = r := fun v => hy v ▸ ((typCond_2 S P _ E hP (hvAux v).1 hU).metric a a).2.1
  have hn0Aux : radius (S.ξ P.1 E M a) = r := ((typCond_2 S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.reduceFil P (z v)) (y v) ≤ e := fun v => hy v ▸ (hvAux v).2 E hE
  have hInjectiveEqAlgebraMap : Function.Injective fun v => oneCl (N v : ZMod P.1) := CombToNNRealThry.injGtMod.comp hunitAux_12
  have evalBd := (distBd22 P.1 hInjectiveEqAlgebraMap (fun v => A.reduceFil P (z v)) y (onePointSubfield_2 (P.2 s))).1
  have normLeMul := (distBd22 P.1 hInjectiveEqAlgebraMap y y (onePointSubfield_2 (P.2 s))).2
  set h := evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) y (onePointSubfield_2 (P.2 s)) with hh
  have hPolyMembership := cont.evalEqMap E M a top bot k N y (P.2 s) hU hfr hinj hint hunitAux_12 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier P.1) M) a) = 0 := fun v => dist_self _
  simp only [hd, sub_zero, hn0Aux, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hPolyMembership
  have hip : k * r ^ 2 - μ ≤ cPair h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hAddBd20 : radius h ≤ k * r := normLeMul.trans_eq (by simp [hny])
  have hfarAux : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [RMA.intIoi, RMA.val3, RMA.matE2, logAux_151, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (valNN h) hAddBd20 2
    nlinarith
  have hsum : ∑ v, dist (A.reduceFil P (z v)) (y v) ≤ k * e := (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [hValEq4]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc dist (A.reduceFil P (C.rHBd s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.reduceFil P (C.rHBd s)) (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
          (onePointSubfield_2 (P.2 s))) + dist (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M53504
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
open APF APF.Ultralimits RMA Arithmetic.AllDegreesForm
namespace PrimeNeZeroCond_51
/-- 证明Function.Injective的等式。 -/ theorem injectiveGt_8 {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl
section ValFilter
variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}
/-- 改写后证明左端表达式等于 f β。 -/ theorem topEq_62 {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNeA
    have h : top β' ≠ top β := fun h => hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp
/-- 求出 matrixAux_83 top bot t w α 的等价表达式。 -/ theorem matrixEqTop_2 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) : matrixAux_83 top bot t w α = matrixAux_163 (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp
  · simp [matrixAux_83, matrixAux_163, hsep]
/-- 逐点验证左端表达式等于 matrixAux_163 (top β) (bot β) t' w α。 -/
theorem topEq_22 (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : WittVectorSubfieldCarrier p)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    matrixAux_163 (top β) (bot β) (t' - u) (matrixAux_83 top bot u w) α = matrixAux_163 (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [matrixAux_83, matrixAux_163, topEq_62 hinj β]
    simp [hsep]
    ring
  · simp [matrixAux_83, matrixAux_163, hsep]
/-- 逐点验证左端表达式等于 matrixAux_83 top bot u w α。 -/
theorem topEqMatrix_5 (β : B) (t' u : WittVectorSubfieldCarrier p) (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    matrixAux_163 (top β) (bot β) (t' - u) (matrixAux_83 top bot u w) α = matrixAux_83 top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [matrixAux_163, matrixAux_83, h]
end ValFilter
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → MSS → ZMod (p ^ n)}
/-- 逐点验证 ξ Z M a = ξ Z M' a。 -/ theorem rangeEmbeddingEq (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) (hM' : IsFrame M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZImpl hM hs, hr.sub Z M' (Function.Embedding.subtype S) a hZImpl hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l
/-- 分情况证明 cPair (ξ Z M a) (ξ Z M b) = 0。 -/
theorem matrixEqZero_160 [DecidableEq σ] (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : cPair (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b hZImpl hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [Ultralimits.cardEqT, hxy]
  · simp [hb y hy]
/-- 求出 cPair (ξ Z M a) (ξ Z M e) 的等价表达式。 -/
theorem matrixEqPow_29 [DecidableEq σ] (hr : BaseSubmodZModBotData ζ ξ κ) (hZImpl : LocU (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : IsFrame M) (hM' : IsFrame M') {a e : σ × Fin n → ℝ≥0}
    (hSingleEqDivisibility : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) : cPair (ξ Z M a) (ξ Z M e) = radius (ξ Z M' e) ^ 2 := by
  have hsq : radius (ξ Z M' e) ^ 2 = cPair (ξ Z M' e) (ξ Z M' e) := by simp [RMA.cPair]
  rw [hsq, hr.gram Z M a e hZImpl hM, hr.gram Z M' e e hZImpl hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [hSingleEqDivisibility x (hxy ▸ hy)]
    · simp [Ultralimits.cardEqT, hxy]
  · simp [he y hy]
end PrimeNeZeroCond_51
open Classical in
/-- 用归纳法证明条件 PrimeNeZeroCond_51。 -/ theorem topBot_17 : PrimeNeZeroCond_51 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c hZImpl hw hinj hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, IsFrame (matrixAux_83 top bot t w) := fun t => GaussianGeometryMethod.SubmodTopCond.matrixTop hinj t hw
  have hTopEq_14 : ∀ (t : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}, IsFrame M → IsFrame (matrixAux_163 (top β) (bot β) t M) :=
    fun t _ hM => GaussianGeometryMethod.SubmodTopCond.matrixTop (PrimeNeZeroCond_51.injectiveGt_8 (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := subAux_51 (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have hSingleEqDivisibility : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have onePoint_33 : ∀ t, ξ Z (matrixAux_83 top bot t w) e = ξ Z (matrixAux_163 (top β) (bot β) t w) e := fun t =>
    PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopEq_14 t hw) (PrimeNeZeroCond_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (onePoint_33 s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBImpl
    exact ht ((hB t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1.trans (onePoint_33 _).symm)
  have torsionPoints : c.rHEqSupp ≤ topBot_3 κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · intro β' _ hNeA
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hNeA (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeA (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvAux : ∀ v, cPair (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) e) ≤
      c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    set u : WittVectorSubfieldCarrier p := (N v : WittVectorSubfieldCarrier p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [hSingleEqDivisibility x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have hptAux : oneCl (N v : ZMod p) = ((u.coeff 0 : ResGeo.PFC p) : OnePoint (ResGeo.PFC p)) := by
      simp only [oneCl, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : radius (ξ Z w e) ^ 2 ≤ c.intSubr (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot u w) e) := by
      rw [hptAux, onePoint_33]
      exact (hB _ huB u rfl).2
    have hcst : cPair (BinFm.monEnd.coeffEqSupp (BinFm.Frobenius.ofPerfectRing (ResGeo.PFC p) p) (ξ Z (matrixAux_83 top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (BinFm.monEnd.tendstoGtMat _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : ResGeo.PFC p => (t : OnePoint (ResGeo.PFC p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBImpl
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : IsFrame (matrixAux_163 (top β) (bot β) (t' - u) (matrixAux_83 top bot u w)) := hTopEq_14 _ (hframe u)
        have h1 := PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl (fun α => ¬ S α) hw' (hframe u)
          (PrimeNeZeroCond_51.topEqMatrix_5 β t' u w) hr0
        have h2 := PrimeNeZeroCond_51.rangeEmbeddingEq hr hZImpl S hw' (hTopEq_14 t' hw)
          (PrimeNeZeroCond_51.topEq_22 hinj β t' u w) he0
        beta_reduce
        rw [BinFm.monEnd.zId3, (hB t htBImpl t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (PrimeNeZeroCond_51.matrixEqZero_160 hr hZImpl S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (matrixAux_83 top bot u w) a = (APF.RMA.box (ξ Z (matrixAux_83 top bot u w) e) (ξ Z (matrixAux_83 top bot u w) r)) := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r hZImpl (hframe u)
    have prodMulDistribHprod := BinFm.monEnd.addBd8 c (oneCl (N v : ZMod p)) (ξ Z (matrixAux_83 top bot u w) e) (ξ Z (matrixAux_83 top bot u w) r)
    rw [hcst, ← hza] at prodMulDistribHprod
    rw [PrimeNeZeroCond_51.matrixEqPow_29 hr hZImpl S (hframe u) hw hSingleEqDivisibility he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hvAux v
  linarith
end Arithmetic.AllDegreesForm.ModuleRealization.SaturatedFil
end
end

section -- P.M20713
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA CAT0
/-- 清除分母后证明条件 TypCondCardCondCond_2。 -/ theorem triDistTriangle : TypCondCardCondCond_2 := by
  intro X _ _ _ y z r e hr hd tendstoGtAtTop he
  have triA : radius y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [intIoi, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [intIoi, val3, mat4, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - radius y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - radius y), sq_nonneg (e ^ 2 / r)]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end
