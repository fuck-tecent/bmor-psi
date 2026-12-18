import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison
import Conjectures.Goldbach.AlreadSlopeTwo.HouseAndTraceBounds6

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

/-! 沿超滤子缩放高斯几何，在极限中比较距离、表示和坐标条件。 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 在整数盒子的乘积概率空间中研究剪切、约化和坐标独立性。 -/

section -- P.M68977
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 规定 valSr 的组成与条件。 -/ inductive valSr
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
/-- 用valSr定义 u。 -/ def valSr.u : valSr → ℕ → ℕ | .fin u => u | .inf u => u
/-- 用valSr定义 finInf。 -/ def valSr.finInf : valSr → unifOnA | .fin u => coeffEqSupp u | .inf _ => 1
/-- 用valSr定义 natDeg。 -/ def valSr.natDeg : valSr → smVarieties → smVarieties → smVarieties
  | .fin u, X, Y => X + coeffEqSupp u • Y
  | .inf u, X, Y => coeffEqSupp u • X + Y
/-- 以 R.logLeRk2 fun i => Real.log (𝔭.u i) 定义此量。 -/ noncomputable def valSr.depth (R : UFTopUnif) (𝔭 : valSr) : ℝ := R.logLeRk2 fun i => Real.log (𝔭.u i)
/-- 规定depth所需满足的全称条件。 -/ def valSr.SrLam (R : UFTopUnif) (𝔭 : valSr) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.FilterExp2 (coeffEqSupp 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
/-- 用valSr定义 LinearIndependentCond_2。 -/ def valSr.LinearIndependentCond_2 (R : UFTopUnif) : valSr → valSr → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True
/-- 以 if (j : ℕ) + 1 = n then i else 1 定义此量。 -/ def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
/-- 以 if (j : ℕ) + 1 = n then t else 0 定义此量。 -/ def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
/-- 将 X、isoWithEq 等组织成一组数据。 -/ structure LimitGeometry (R : UFTopUnif) where
  X : Type
  [cone : MetricCone X]
  [act : MulAction ProjVarsAux X]
  isoWithEq : ∀ (g : ProjVarsAux) (x y : X), g • (APF.Ultralimits.MetricCone.box x y) = (APF.Ultralimits.MetricCone.box (g • x) (g • y))
  projectiveVarieties_8 : ∀ (g : ProjVarsAux) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  mat11 : ∀ (g : ProjVarsAux) (x y : X), matA (g • x) (g • y) = matA x y
  D : X → ℝ
  valNonneg4 : ∀ x, 0 ≤ D x
  natAbsEqMul2 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  antisymmInvSmulSmulEq : ∀ (g : ProjVarsAux) x, D (g • x) = D x
  lowerSemicontinuousAux : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  hClipMemBdd : ∀ A x, clip A x ∈ bdd (2 * A)
  repLeastLe : ∀ A x, D (clip A x) ≤ D x
  shortLipschitzWithLe : ∀ A x, idealEqLog (clip A x) ≤ idealEqLog x
  tendstoGtAtTop_11 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  hValuePos_7 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → smVarieties) → (σ × Fin R.n → ℝ≥0) → X
  combEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties), (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z →
    ∃ c : CombAddEqMatrixCombData X (σ × Fin R.n) (cardEqT σ R.n κ), c.comb = K Z
  locLamGt : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → smVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) → K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  impSmulGt : ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) (g : ProjVarsAux) a, (∀ α, ∃ z, R.MesUnif (Z α) z) → g • K Z a = K (fun α => g • Z α) a
  impLocEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) a, (∀ α, ∃ z, R.MesUnif (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.RealCond_2 (Z α) (Z' α)) → K Z a = K Z' a
  updateEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) a, α ≠ γ →
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → R.FilterExp2 β → R.FilterExp2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.MesUnif (β • Z α + χ • Z γ) z) → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  mulBoundAux_50 : ∀ (Z : smVarieties) z (a : Fin R.n → ℝ≥0), R.MesUnif Z z → D (K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n κ a * R.logLeRk2 z
  B : valSr → Type
  [mBImpl : ∀ 𝔭, MetricSpace (B 𝔭)]
  [cBImpl : ∀ 𝔭, CAT0 (B 𝔭)]
  [botGt : ∀ 𝔭, MulAction ProjVarsAux (B 𝔭)]
  [iMemRules : ∀ 𝔭, IsIsometricSMul ProjVarsAux (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  limTop : ∀ 𝔭, X → B 𝔭 → ℝ
  subgroupEquiv_5 : ∀ 𝔭 (g : ProjVarsAux) x, 𝔭.SrLam R → ν 𝔭 (g • x) = g • ν 𝔭 x
  hDistBound : ∀ 𝔭 x y, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  hDistEq_3 : ∀ 𝔭 x, 𝔭.SrLam R → dist (ν 𝔭 x) (ν 𝔭 0) = idealEqLog x
  distZero : ∀ 𝔭 x, 𝔭.SrLam R → CAT0.IsGeodesicallyConcave (limTop 𝔭 x)
  valueEqZero_54 : ∀ 𝔭 x, 𝔭.SrLam R → limTop 𝔭 x (ν 𝔭 0) = 0
  natAbsEqMul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.SrLam R → limTop 𝔭 (t • x) p = t * limTop 𝔭 x p
  subgroupEquiv_6 : ∀ 𝔭 (g : ProjVarsAux) x p, 𝔭.SrLam R → limTop 𝔭 (g • x) (g • p) = limTop 𝔭 x p
  subLeDist_3 : ∀ 𝔭 x y p q, 𝔭.SrLam R → (limTop 𝔭 x p - limTop 𝔭 y p) - (limTop 𝔭 x q - limTop 𝔭 y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ 𝔭 x z, 𝔭.SrLam R → matA x z ≤ limTop 𝔭 x (ν 𝔭 z)
  hDistBound_4 : ∀ 𝔭 x p, 𝔭.SrLam R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + idealEqLog x ^ 2 - 2 * limTop 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).SrLam R) →
    Pairwise (fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * limTop _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * limTop _ z (p a)) ≤
      -D (APF.Ultralimits.MetricCone.box x z) + ∑ a, (𝔭 a).depth R * limTop _ (APF.Ultralimits.MetricCone.box x z) (p a)
  distLeE : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e
/-- 以 T 定义此量。 -/ private abbrev fieldProjectionType68977 {T : Sort*} (_ : T) := T
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux1Part0 : fieldProjectionType68977 @LimitGeometry.cone := @LimitGeometry.cone
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux1Part1 : fieldProjectionType68977 @LimitGeometry.act := @LimitGeometry.act
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux1Part2 : fieldProjectionType68977 @LimitGeometry.mBImpl := @LimitGeometry.mBImpl
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux1Part3 : fieldProjectionType68977 @LimitGeometry.cBImpl := @LimitGeometry.cBImpl
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux1Part4 : fieldProjectionType68977 @LimitGeometry.botGt := @LimitGeometry.botGt
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux1Part5 : fieldProjectionType68977 @LimitGeometry.iMemRules := @LimitGeometry.iMemRules
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 给出 ζ 的逐点定义。 -/ def ζ (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
/-- 以 R.n * W.κ 定义此量。 -/ def z2A : ℝ := R.n * W.κ
/-- 以 W.limTop 𝔭 z (W.ν 𝔭 x) - matA x z 定义此量。 -/ def contEqFderiv (𝔭 : valSr) (z x : W.X) : ℝ := W.limTop 𝔭 z (W.ν 𝔭 x) - matA x z
/-- 要求 W.contEqFderiv 𝔭 z x = 0。 -/ def RampProfiles (𝔭 : valSr) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.contEqFderiv 𝔭 z x = 0
/-- 要求满足 W.RampProfiles 𝔭 (Set.range (W.K Z))。 -/ def RangeValSubringCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) → W.RampProfiles 𝔭 (Set.range (W.K Z))
/-- 要求左端表达式等于 W.ν 𝔭 (W.K Z a)。 -/ def MatIsSymmCases (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) a, α ≠ γ → R.LocMeasureCond_2 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.finInf • Z γ)) a) = W.ν 𝔭 (W.K Z a)
/-- 规定指数函数所需满足的全称条件。 -/ def DepLamCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLogCond (z α)) ∧ ∀ α < r, W.MatIsSymmCases 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
/-- 要求 W.RangeValSubringCond (.fin P) 𝔖 等条件。 -/ def ValH (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.RangeValSubringCond (.fin P) 𝔖 ∧ (∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) → W.RampProfiles (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧ ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.MatIsSymmCases (.fin P) 𝔖 w w'
/-- 将 m、u 等组织成一组数据。 -/ structure CharZeroInj where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (valSr.fin (u a)).SrLam R
  disjointSpan : Pairwise fun a a' => (valSr.fin (u a)).LinearIndependentCond_2 R (.fin (u a'))
  squarefreePull : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hValBd : ∀ a, (valSr.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
/-- 用和式定义 mvP4。 -/ noncomputable def CharZeroInj.mvP4 {W : LimitGeometry R} (τ : W.CharZeroInj) (x : W.X) : ℝ :=
  ∑ a, (valSr.fin (τ.u a)).depth R * W.limTop _ x (τ.pt a)
/-- 以 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞 定义此量。 -/
noncomputable def CharZeroInj.bound {W : LimitGeometry R} (τ : W.CharZeroInj) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end LimitGeometry
/-- 将 distGt、good 等组织成一组数据。 -/ structure DistGtValSubringFilterDepth (R : UFTopUnif) (a b c : ℕ → ℕ) extends LimitGeometry R where
  distGt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R → SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) → ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (K Z w) ^ 2 - (eNNRealLeMetric R.n κ (fun j => w (α, j)) - eNNRealLeMetric R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toLimitGeometry.limTop 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → toLimitGeometry.ValH 𝔖 P
  hMvPolyLeBound : ∀ (τ : toLimitGeometry.CharZeroInj) x, -D x + τ.mvP4 x ≤ τ.bound * idealEqLog x
  S : X → X → X → ℝ
  distBd116 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  tendstoGtMvPoly : (ℕ → ℕ) → X → X → ℝ
  infLog : X → X → ℝ
  valuationSubringEq_4 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (valSr.fin u).SrLam R →
    (valSr.fin v').depth R = 0 → R.FilterExp2 (coeffEqSupp v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    tendstoGtMvPoly v y z = (valSr.fin u).depth R * toLimitGeometry.limTop _ y (ν (.fin u) ((r : ℝ≥0) • z))
  valueEqZero_252 : ∀ v y z, (valSr.fin v).depth R = 0 → R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z = 0
  valuationSubringEq_3 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (valSr.inf u).SrLam R → R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R →
    infLog y z = (valSr.inf u).depth R * toLimitGeometry.limTop _ y (ν (.inf u) (ξ • z))
  subLeValSubring : ∀ v y z y' z', R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z - tendstoGtMvPoly v y' z' ≤
    (valSr.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z')
  UnifBd : ∀ (τ : toLimitGeometry.CharZeroInj) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → existsEqNegOfNatSmul ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.mvP4 y + tendstoGtMvPoly a y z₀ + tendstoGtMvPoly b y z₁ + tendstoGtMvPoly c y existsEqNegOfNatSmul + infLog y z₀ ≤
      (valSr.fin c).depth R * (idealEqLog y * (S z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.mvP4 z₀) + (D z₁ - τ.mvP4 z₁) + (D existsEqNegOfNatSmul - τ.mvP4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  filterLeLog : ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, 0 < R.logLeRk2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) → (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toLimitGeometry.ζ 1 (Z 0)) (toLimitGeometry.ζ 1 (Z 0 + Z 1)) (toLimitGeometry.ζ 1 (Z 1)) ^ 2))
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
/-- 将 σ、ι 等组织成一组数据。 -/ structure Datum (R : UFTopUnif) where
  σ : Type
  [finiteIndexAux_40 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [hHasFDerivAtEq_2 : DecidableEq ι]
  detCol : σ → ι
  Z : σ → smVarieties
  z : σ → ℕ → ℝ
  t : ι → ℝ
  valPos5 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => detCol α = k).card ≤ 2
  hElimGt : ∀ k, R.LocMeasureCond_2 (fun α : {α // detCol α = k} => Z α) fun α => z α
  valuePos_32 : ∀ α, 0 < R.logLeRk2 (z α)
  valE2 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.FilterExp2 (coeffEqSupp (Q k)) ∧ (valSr.fin (Q k)).depth R < t k) →
    R.MeasureUniformOnCond_3 Z fun α => Q (detCol α)
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux2Part0 : fieldProjectionType68977 @Datum.finiteIndexAux_40 := @Datum.finiteIndexAux_40
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux2Part1 : fieldProjectionType68977 @Datum.fι := @Datum.fι
/-- 为类型推断提供 fieldProjectionType68977 实例。 -/ instance fieldProjection68977Aux2Part2 : fieldProjectionType68977 @Datum.hHasFDerivAtEq_2 := @Datum.hHasFDerivAtEq_2
/-- 给出 smFunc 的逐点定义。 -/ noncomputable def smFunc (d : Datum R) (x : W.X) : ℝ :=
  ∑ k, d.t k * matA x (W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2)
end DistGtValSubringFilterDepth
/-- 以 √(32 * n / r + 64 * n ^ 2 / r ^ 2) 定义此量。 -/ noncomputable def inlEqOne (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
/-- 用平方根定义 depthAux_6。 -/ noncomputable def depthAux_6 (n r : ℕ) : ℝ := 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)
end APF.Ultralimits
end

section -- P.M64188
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
/-- 证明 𝔭.depth R 非负。 -/
private theorem depthNonneg_3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) : 0 ≤ 𝔭.depth R := hWeightedHomogComponent.2.1.filterGtLog.2
/-- 改写后证明 W.contEqFderiv 𝔭 z x 非负。 -/ theorem valueNonneg_101 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (z x : W.X) : 0 ≤ W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, MetricCone.matE]
  exact sub_nonneg.2 (W.matrixBound_9 𝔭 z x hWeightedHomogComponent)
/-- 求出 W.contEqFderiv 𝔭 (g • z) (g • x) 的等价表达式。 -/
theorem subgroupEquivMatrixEqEq {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (g : ProjVarsAux) (z x : W.X) : W.contEqFderiv 𝔭 (g • z) (g • x) = W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.subgroupEquiv_5 𝔭 g x hWeightedHomogComponent, W.subgroupEquiv_6 𝔭 g z _ hWeightedHomogComponent, W.mat11]
/-- 改写后证明 W.limTop 𝔭 0 p = 0。 -/ private theorem valueEqZero_242 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (p) : W.limTop 𝔭 0 p = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul 𝔭 0 0 p hWeightedHomogComponent, NNReal.coe_zero, zero_mul]
/-- 给出 W.limTop 𝔭 x p - W.limTop 𝔭 x q 的上界。 -/
theorem lamLeDist {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x : W.X) (p q) : W.limTop 𝔭 x p - W.limTop 𝔭 x q ≤ idealEqLog x * dist p q := by
  simpa only [W.valueEqZero_242 hWeightedHomogComponent, sub_zero] using W.subLeDist_3 𝔭 x 0 p q hWeightedHomogComponent
/-- 给出 W.limTop 𝔭 x p - W.limTop 𝔭 y p 的上界。 -/ theorem subLeDist_12 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x y : W.X) (p) :
    W.limTop 𝔭 x p - W.limTop 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.valueEqZero_54 𝔭 _ hWeightedHomogComponent, sub_zero] using W.subLeDist_3 𝔭 x y p (W.ν 𝔭 0) hWeightedHomogComponent
/-- 用线性估计证明Continuous的等式。 -/ theorem contGt3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) : Continuous fun q : W.X × W.B 𝔭 => W.limTop 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + idealEqLog p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.subLeDist_12 hWeightedHomogComponent q.1 p.1 q.2
    have h₂ := W.subLeDist_12 hWeightedHomogComponent p.1 q.1 q.2
    have h₃ := W.lamLeDist hWeightedHomogComponent p.1 q.2 p.2
    have h₄ := W.lamLeDist hWeightedHomogComponent p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + idealEqLog p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
/-- 给出 W.limTop 𝔭 x (W.ν 𝔭 z) 的上界。 -/
private theorem mulBoundAux_256 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x z : W.X) : W.limTop 𝔭 x (W.ν 𝔭 z) ≤ idealEqLog x * idealEqLog z := by
  simpa only [W.valueEqZero_54 𝔭 x hWeightedHomogComponent, sub_zero, W.hDistEq_3 𝔭 z hWeightedHomogComponent] using W.lamLeDist hWeightedHomogComponent x (W.ν 𝔭 z) (W.ν 𝔭 0)
/-- 求出 W.limTop 𝔭 x (W.ν 𝔭 (t • x)) 的等价表达式。 -/
theorem powEq_77 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (t : ℝ≥0) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 (t • x)) = t * idealEqLog x ^ 2 := by
  refine le_antisymm ((W.mulBoundAux_256 hWeightedHomogComponent x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogComponent))
  · rw [MetricCone.val3]
    ring
  · rw [MetricCone.matrixEq_90, MetricCone.powEqRk]
/-- 由双向不等式得到 W.ν 𝔭 x = W.ν 𝔭 z。 -/ theorem distLeAntisymmEq {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {x z : W.X} (hn : idealEqLog x = idealEqLog z)
    (h : idealEqLog z ^ 2 ≤ W.limTop 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.hDistBound_4 𝔭 x (W.ν 𝔭 z) hWeightedHomogComponent
  rw [W.hDistEq_3 𝔭 z hWeightedHomogComponent, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
/-- 用多项式估计证明乘方的比较关系。 -/ private theorem distLeMul8 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.contEqFderiv 𝔭 z (t • x) - ς ^ 2 * (t * idealEqLog z ^ 2 / 2) ≤ W.limTop 𝔭 x (W.ν 𝔭 (t • x)) +
      W.limTop 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.limTop 𝔭 (APF.Ultralimits.MetricCone.box x (ς • z)) (W.ν 𝔭 (t • x)) := by
  have upper := W.mulBoundAux_256 hWeightedHomogComponent (APF.Ultralimits.MetricCone.box x (ς • z)) (t • x)
  have box : idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) ^ 2 = idealEqLog x ^ 2 + ς ^ 2 * idealEqLog z ^ 2 + 2 * (ς * matA x z) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90, mul_pow]
  have mean : idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) * idealEqLog x ≤ idealEqLog x ^ 2 + ς * matA x z + ς ^ 2 * idealEqLog z ^ 2 / 2 := by
    nlinarith [sq_nonneg (idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) - idealEqLog x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricCone.val3] at upper
  rw [W.powEq_77 hWeightedHomogComponent, W.natAbsEqMul 𝔭 ς z _ hWeightedHomogComponent, contEqFderiv, MetricCone.mat9]
  linarith
/-- 以 d 为上界。 -/ theorem depthLeD {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (hWeightedHomogComponent : ∀ a, (𝔭 a).SrLam R)
    (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCond_2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (APF.Ultralimits.MetricCone.box x (ς • z)) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.contEqFderiv (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * idealEqLog z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς renaming10 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWeightedHomogComponent hd
  have powNeZero := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.distLeMul8 (hWeightedHomogComponent a) x z (t a) ς) (depthNonneg_3 (hWeightedHomogComponent a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.contEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * (t a * idealEqLog z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.contEqFderiv (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at powNeZero
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at powNeZero
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
/-- 由双向不等式得到 dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y。 -/
theorem distEq_95 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.RampProfiles 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.subLeDist_3 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWeightedHomogComponent
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have hyyAux := h y hy y hy
  unfold contEqFderiv at hxx hxy hyx hyyAux
  have hd := MetricCone.distEqSm x y
  have hc := MetricCone.matE x y
  refine le_antisymm (W.hDistBound 𝔭 x y hWeightedHomogComponent) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
/-- 用线性估计证明左端表达式等于 CAT0.mid (W.ν 𝔭 x) (W.ν 𝔭 y)。 -/
theorem midEq_14 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.RampProfiles 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box x y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box x y)) = CAT0.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := MetricCone.distBd5 x x y
  have right := MetricCone.distBd5 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine CAT0.pId (by norm_num) ?_ ?_
  · rw [W.distEq_95 hWeightedHomogComponent h hx hm, W.distEq_95 hWeightedHomogComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.distEq_95 hWeightedHomogComponent h hm hy, W.distEq_95 hWeightedHomogComponent h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
/-- 由双向不等式得到 W.RampProfiles 𝔭 S。 -/ theorem boundSubsingleton {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (APF.Ultralimits.MetricCone.box x (t • z)) = W.D x + W.D (t • z)) : W.RampProfiles 𝔭 S := by
  intro x hx z hz
  have bound := W.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogComponent) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.valueNonneg_101 hWeightedHomogComponent z x)
/-- 改写后证明商的比较关系。 -/ private theorem combEqMid {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.RampProfiles 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = CAT0.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box (c.comb a) (c.comb b)) := by
    rw [c.spanEq, c.add7]
  rw [eq]
  exact W.midEq_14 hWeightedHomogComponent h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
/-- 逐步推得 dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e。 -/ theorem distLeE_3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.RampProfiles 𝔭 S ∧ W.RampProfiles 𝔭 S' ∧
      (∀ l, idealEqLog (y l) ≤ N) ∧ Pairwise (fun l l' => matA (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ) (c' : CombAddEqMatrixCombData W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧ c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x (y l))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x' (y l))) ≤ e) : dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, suppE, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have opTgt := SumRangeAddCombTheory.distLePow_18 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using suppE)
  have valuationIff_2 := SumRangeAddCombTheory.distLePow_18 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using suppE)
  have meanA := SumRangeAddCombTheory.distLeE_4 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.combEqMid hWeightedHomogComponent hS c hc) (W.combEqMid hWeightedHomogComponent hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.add7, c'.add7, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans opTgt) meanA) ?_)
  rw [dist_comm]
  exact (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans valuationIff_2
/-- 逐步推得距离的比较关系。 -/ theorem distBound_112 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x' x'' ω : W.X) (h : matA x' ω ≤ matA x'' ω) :
    dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x' ω)) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x'' ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * idealEqLog ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.contEqFderiv 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (APF.Ultralimits.MetricCone.box x' ω) with hq'
  set q'' := W.ν 𝔭 (APF.Ultralimits.MetricCone.box x'' ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have valuationIff_2 : dist p q' ≤ idealEqLog ω + δ := by
    linarith [W.hDistBound 𝔭 x' (APF.Ultralimits.MetricCone.box x' ω) hWeightedHomogComponent, MetricCone.distBound_71 x' ω]
  have hDistEqBy_20 : dist p q'' ≤ idealEqLog ω + δ := by
    linarith [W.hDistBound 𝔭 x'' (APF.Ultralimits.MetricCone.box x'' ω) hWeightedHomogComponent, MetricCone.distBound_71 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, matA x ω + idealEqLog ω ^ 2 ≤ W.limTop 𝔭 ω (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x ω)) := fun x => by
    rw [MetricCone.powEqRk, MetricCone.matE]
    exact (MetricCone.hMatrixBound_8 ω x ω).trans (W.matrixBound_9 𝔭 ω _ hWeightedHomogComponent)
  have hMatrixEqBy_45 : matA x' ω + idealEqLog ω ^ 2 ≤ W.limTop 𝔭 ω (CAT0.mid q' q'') := by
    refine le_trans ?_ (W.distZero 𝔭 ω hWeightedHomogComponent q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have signE : idealEqLog ω ^ 2 - dist p (CAT0.mid q' q'') ^ 2 ≤ 2 * W.contEqFderiv 𝔭 ω x' := by
    have evalBd := W.lamLeDist hWeightedHomogComponent ω (CAT0.mid q' q'') p
    rw [dist_comm _ p] at evalBd
    rw [contEqFderiv, ← hp]
    nlinarith [sq_nonneg (idealEqLog ω - dist p (CAT0.mid q' q''))]
  have cn := CAT0.distBd20 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg valuationIff_2 2
  have hPowLePowLeftEq_4 := pow_le_pow_left₀ dist_nonneg hDistEqBy_20 2
  linarith
end LimitGeometry
end APF.Ultralimits
end

section -- P.M98904
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 逐步推得 R.J i ^ 9 / 100 ≤ (R.subA i).card。 -/ theorem powLeCard_13 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.subA i).card := by
  filter_upwards [R.hJA.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJA : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ hJA
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : ResGeo.UFRep.iocFilter ⌊R.J i ^ 10⌋₊ ⊆ R.subA i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.subA i).card := (ResGeo.UFRep.powLeFilter hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) hJA]
/-- 证明 1 ≤ R.J i 等条件。 -/ private theorem oneLeCard_5 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.subA i).card :=
  (tendstoFilter.eventually_ge_atTop 1).and (R.powLeCard_13.filter_mono R.hU)
/-- 用线性估计证明 (0 : ℝ) < (R.subA i).card。 -/ private theorem cardStrictBound_8 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.subA i).card := by
  filter_upwards [R.oneLeCard_5] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]
/-- 由 Finset.mem_filter.1 推出 P.Prime。 -/ private theorem primeAux_17 {i P : ℕ} (h : P ∈ R.subA i) : P.Prime := (Finset.mem_filter.1 h).2
/-- 证明极限的等价条件。 -/ private theorem tendstoIff_5 {A : Set (ℕ × ℕ)} : A ∈ R.algMapGt ↔ Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl
open Classical in
/-- 给出 filterAux_10 的逐点定义。 -/ private noncomputable def filterAux_10 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.subA i).filter fun P => (i, P) ∉ A
/-- 化简后得到 P ∈ R.filterAux_10 A i ↔ P ∈ R.subA i 等条件。 -/
private theorem filterIff_17 {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.filterAux_10 A i ↔ P ∈ R.subA i ∧ (i, P) ∉ A := by
  simp [filterAux_10]
/-- 求出 R.ncardCard A i 的等价表达式。 -/
private theorem ncardCardEqFilter (A : Set (ℕ × ℕ)) (i : ℕ) : R.ncardCard A i = ((R.filterAux_10 A i).card : ℝ) / (R.subA i).card := by
  rw [ncardCard, ← Set.ncard_coe_finset (R.filterAux_10 A i)]
  simp only [← R.filterIff_17, Finset.setOfPred_mem]
/-- 证明 R.ncardCard A i 非负。 -/ private theorem powNonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.ncardCard A i := by
  unfold ncardCard
  positivity
/-- 化简后得到 A ∈ R.algMapGt。 -/ private theorem aMembership_36 {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.subA i, (i, P) ∈ A) :
    A ∈ R.algMapGt := by
  refine R.tendstoIff_5.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have hmiss : R.filterAux_10 A i = ∅ := Finset.eq_empty_of_forall_notMem fun P hP => (R.filterIff_17.1 hP).2 (hi P (R.filterIff_17.1 hP).1)
  simp [ncardCardEqFilter, hmiss]
/-- 为类型推断提供 R.algMapGt.NeBot 实例。 -/ instance : R.algMapGt.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendstoIff_5.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.cardStrictBound_8.mono fun i hi => ?_)
    have hmiss : R.filterAux_10 ∅ i = R.subA i := Finset.ext fun P => by simp [filterIff_17]
    rw [ncardCardEqFilter, hmiss, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)
/-- 为类型推断提供 R.filterPrimes.NeBot 实例。 -/ instance : R.filterPrimes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.algMapGt := R.aMembership_36 (Eventually.of_forall fun _ _ hP => R.primeAux_17 hP)
  obtain ⟨p, hCoeffMemComap, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hCoeffMemComap⟩
/-- 证明 Prod.fst R.algMapGt (R.U : Filter ℕ) 的沿滤子的收敛性。 -/ theorem tendstoFilter_4 : Tendsto Prod.fst R.algMapGt (R.U : Filter ℕ) := fun _ hS =>
  R.aMembership_36 (mem_of_superset hS fun _ hi _ _ => hi)
/-- 证明 Prod.fst R.filterPrimes (R.U : Filter ℕ) 的沿滤子的收敛性。 -/
theorem tendstoFilterPrimes : Tendsto Prod.fst R.filterPrimes (R.U : Filter ℕ) := R.tendstoFilter_4.comp tendsto_comap
/-- 证明 p.2 ∈ R.subA p.1。 -/ theorem aMembershipEventuallyMem : ∀ᶠ p in R.algMapGt, p.2 ∈ R.subA p.1 := R.aMembership_36 (Eventually.of_forall fun _ _ hP => hP)
/-- 逐步推得 P.Prime 等条件。 -/ theorem prLePow {i P : ℕ} (h : P ∈ R.subA i) (hJA : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have hupAux : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.primeAux_17 h, Nat.ceil_le.1 h1, hupAux, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := hupAux.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this
/-- 给出 (∀ᶠ p in R.filterPrimes, q p) 的充要条件。 -/ theorem filterPrimesIffPrime {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.filterPrimes, q p) ↔ ∀ᶠ p in R.algMapGt, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [filterPrimes, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2
/-- 改写后证明 p.2 ∉ suppLeLog p.1。 -/ theorem tendstoIffSqueezeZeroNotMem (suppLeLog : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((suppLeLog i).card : ℝ) ≤ δ i * (R.subA i).card) : ∀ᶠ p in R.algMapGt, p.2 ∉ suppLeLog p.1 := by
  refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_ hδ)
  filter_upwards [h, R.cardStrictBound_8] with i hi hpos
  rw [ncardCardEqFilter, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.filterIff_17.1 hP).2
/-- 清除分母后证明 p.2 ∉ suppLeLog p.1。 -/ private theorem tendstoConstNhdsDivAtTopNotMem (suppLeLog : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((suppLeLog i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.algMapGt, p.2 ∉ suppLeLog p.1 := by
  refine R.tendstoIffSqueezeZeroNotMem suppLeLog (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendstoFilter) ?_
  filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
  have hJA : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
  calc ((suppLeLog i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.subA i).card := mul_le_mul_of_nonneg_left hIcoInclusion.2 (by positivity)
/-- 利用外延性证明 Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) 等条件。 -/ theorem filterMembership_3 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.algMapGt) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.algMapGt := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, hSmoothHypersurfacesEqIdx⟩ := tendstoBd2 R.U R.hU (fun n i => R.ncardCard (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.tendstoIff_5.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.subA i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.tendstoIff_5.2 (squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [hSmoothHypersurfacesEqIdx] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [ncardCardEqFilter, ncardCardEqFilter]
    congr 3
    ext P
    simp +contextual [filterIff_17]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi
/-- 清除分母后证明 f p.1 p.2 ≤ 1 / R.J p.1 ^ 2。 -/ theorem powBoundAux_579 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subA i, f i P * Real.log P ≤ R.J i ^ 4) : ∀ᶠ p in R.algMapGt, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have valuationCond_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (R.subA i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.oneLeCard_5] with i hi hIcoInclusion
    have hJA : 0 < R.J i := zero_lt_one.trans_le hIcoInclusion.1
    refine (PrimesCard2.filterLeMul_3 _ (fun _ => R.primeAux_17) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [hIcoInclusion.1, by norm_num])
  filter_upwards [valuationCond_94, R.aMembershipEventuallyMem] with p hp hIcoInclusion
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hIcoInclusion, hlt⟩)
/-- 逐步推得关于p的断言。 -/ theorem logLeSubm2 (u : unifOnA) (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.algMapGt, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have valuationCond_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.oneLeCard_5] with i hi hNeA hIcoInclusion
    refine (PrimesCard2.prBd hNeA hi).trans ?_
    have hJA : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hIcoInclusion.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) hJA (zero_le_one.trans hIcoInclusion.1) (abs_nonneg C)])
  filter_upwards [valuationCond_94, R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually h0] with p hp hIcoInclusion hNeA hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.primeAux_17 hIcoInclusion, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hNeA⟩)
/-- 分情况证明 f p.1 p.2 ≤ 1 / R.J p.1 ^ 2。 -/ theorem powBoundAux_58 (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) : ∀ᶠ p in R.filterPrimes, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subA i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i hi0Aux hi
    refine le_trans (le_of_eq ?_) (hi ((R.subA i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.primeAux_17]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (hi0Aux P)]
  refine R.filterPrimesIffPrime.2 ((R.powBoundAux_579 g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _
/-- 证明关于p的断言。 -/ theorem filterPrimes_2 (u : unifOnA) (hu : R.FilterExp2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 := R.filterPrimesIffPrime.2 ((R.logLeSubm2 u hu h0).mono fun _ hp _ => hp)
/-- 逐步推得 R.J i ^ 9 / 200 ≤ (S i).card。 -/ private theorem powLeCard_10 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algMapGt) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.tendstoIff_5.1 hS).eventually_le_const one_half_pos, R.cardStrictBound_8, R.oneLeCard_5]
    with i hi hpos hIcoInclusion
  rw [ncardCardEqFilter, div_le_iff₀ hpos] at hi
  set T := R.filterAux_10 {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.subA i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.filterIff_17.2 ⟨hP, hn⟩)
  have hcard : ((R.subA i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [hIcoInclusion.2]
/-- 改写后证明对数的等式。 -/ private theorem tendstoGtLog_24 : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diffExp : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendstoFilter
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop tendstoFilter
  refine Tendsto.congr' ?_ (by simpa using hconst.add (diffExp.const_mul 10))
  filter_upwards [tendstoFilter.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring
/-- 给出 m * (2 * (w * R.J i) + 1) 的上界。 -/ private theorem addLePow_98 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1, tendstoFilter.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num
/-- 分情况证明 Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) 等条件。 -/
theorem pairwiseGtDisjoint_2 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.subA i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt)
    (N : ℕ → ℕ) (hN : R.FilterExp2 (coeffEqSupp N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algMapGt := by
    filter_upwards [hm, R.logLeSubm2 (coeffEqSupp N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have honeA : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have hIcoInclusion : ∀ P ∈ S i, P ∈ R.subA i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have diffExp : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.primeAux_17 (hIcoInclusion P hP)).pos) (R.prLePow (hIcoInclusion P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, hENNRealGt⟩ := PrimesCard2.pairwiseLeLog (S i) (fun P hP => R.primeAux_17 (hIcoInclusion P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL diffExp m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => hENNRealGt⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj hENNRealGt using honeA
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj, fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have htRank : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.oneLeCard_5, R.addLePow_98 m w, R.powLeCard_10 S hS] with i hJA hAddLeFoldl hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le hJA.1
    obtain ⟨h1, h2⟩ := hENNRealGt i hJA.1 (hAddLeFoldl.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.tendstoGtLog_24.const_sub w)
    tendsto_const_nhds (htRank.mono fun _ h => h.1) (htRank.mono fun _ h => h.2)
end UFTopUnif
end APF.Ultralimits
end

section -- P.M01521
open Filter Topology
namespace APF.Ultralimits
namespace UFTopUnif
variable {R : UFTopUnif} {Q Q' : (ℕ → ℕ) → Prop}
/-- 用存在条件刻画与Q有关的性质。 -/ def FilterH (R : UFTopUnif) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.algMapGt, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P
namespace FilterH
/-- 证明 R.FilterH Q'。 -/ theorem mono (h : R.FilterH Q) (imp : ∀ P, Q P → Q' P) : R.FilterH Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩
/-- 证明 R.FilterH fun P => Q P 等条件。 -/ theorem depGt (h : R.FilterH Q) (h' : R.FilterH Q') : R.FilterH fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩
/-- 证明 R.FilterH Q。 -/ theorem filterH (h : ∀ P, Q P) : R.FilterH Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩
/-- 在给定条件下推出 Q P。 -/ theorem instMaxAux {p : Prop} (h : p → R.FilterH Q) : R.FilterH fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact filterH fun _ hp' => absurd hp' hp
/-- 证明 R.FilterH fun P => ∀ t, Q t P。 -/ theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.FilterH (Q t)) :
    R.FilterH fun P => ∀ t, Q t P := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact filterH fun _ => isEmptyElim
  obtain ⟨item, gEqInl⟩ := exists_surjective_nat ι
  choose A hA hQ using h
  obtain ⟨𝒢, -, algMapGt, sub⟩ := R.filterMembership_3 (fun m => A (item m)) fun m => hA _
  refine ⟨_, algMapGt, fun P hP t => ?_⟩
  obtain ⟨m, rfl⟩ := gEqInl t
  refine hQ _ P ?_
  filter_upwards [hP, sub m] with i hi hm using hm _ hi
/-- 证明 R.FilterH fun P => ∀ t ∈ s, Q t P。 -/ theorem tailGt {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.FilterH (Q t)) :
    R.FilterH fun P => ∀ t ∈ s, Q t P := have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩
/-- 证明 Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) 等条件。 -/ theorem jLeRk (h : R.FilterH Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, subA, algMapGt, sub⟩ := R.filterMembership_3 (fun _ => A) fun _ => hA
  refine ⟨𝒢, subA, algMapGt, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end FilterH
/-- 利用外延性证明与素数有关的存在性结论。 -/ theorem primesEq {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) : R.FilterH fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.filterPrimesIffPrime.1 h).and R.aMembershipEventuallyMem, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  have prime : (P i).Prime := (R.prLePow hi.2 hJA).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩
/-- 证明R.FilterH的归属条件。 -/ theorem filterCondGtFilter : R.FilterH fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i := ⟨_, R.aMembershipEventuallyMem, fun _ h => h⟩
/-- 利用单调性证明 (valSr.fin P).SrLam R。 -/ theorem finAux_4 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : (valSr.fin P).SrLam R := by
  have hJA := tendstoFilter (R := R).eventually_ge_atTop 1
  refine ⟨?_, ⟨11, ?_⟩, fun _ e => by cases e⟩
  · filter_upwards [h, hJA] with i hi hJA using (R.prLePow hi hJA).1.two_le
  · filter_upwards [h, hJA] with i hi hJA
    have e : R.J i + 1 ≤ Real.exp (R.J i) := Real.add_one_le_exp _
    simp only [valSr.u, coeffEqSupp, Int.cast_natCast, Nat.abs_cast]
    calc (P i : ℝ) ≤ 2 * R.J i ^ 10 := (R.prLePow hi hJA).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr <;> linarith
      _ = Real.exp (11 * R.J i) := by
        rw [← pow_succ', ← Real.exp_nat_mul]
        norm_num
/-- 证明 R.FilterH fun P => (valSr.fin P).SrLam R。 -/
theorem filterCondGtFin : R.FilterH fun P => (valSr.fin P).SrLam R := filterCondGtFilter.mono fun _ => finAux_4
end UFTopUnif
end APF.Ultralimits
end

section -- P.M22128
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
/-- 将 t、lam 等组织成一组数据。 -/ structure toAffPt2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
/-- 在给定条件下推出 toAffPt2 s。 -/ theorem subIff6 : ∀ᶠ s : Sc in subIff2, toAffPt2 s := by
  filter_upwards [evalEqDep 100, evalE9 100 2, lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
/-- 用线性估计证明 s.t 为正。 -/ theorem valPos5 : 0 < s.t := by linarith [h.t]
/-- 用多项式估计证明 100 * s.t ≤ s.t ^ 2。 -/ theorem mulLePow10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
/-- 用多项式估计证明 100 ≤ s.lam。 -/ theorem facBd : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow10]
/-- 用线性估计证明 1 ≤ s.lam。 -/ theorem logBd2 : 1 ≤ s.lam := by linarith [h.facBd]
/-- 用线性估计证明 s.lam 为正。 -/ theorem lamStrictBd : 0 < s.lam := by linarith [h.facBd]
/-- 证明 s.erA a 为正。 -/ theorem valPos4 (a : ℕ) : 0 < s.erA a := pow_pos (inv_pos.2 h.valPos5) a
/-- 证明 s.tiA c 为正。 -/ theorem valuePos_21 (c : ℕ) : 0 < s.tiA c := pow_pos (inv_pos.2 h.lamStrictBd) c
/-- 用线性估计证明 s.erA b ≤ s.erA a。 -/ theorem powLeLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.erA b ≤ s.erA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valPos5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
/-- 证明 s.tiA b ≤ s.tiA a。 -/ theorem powLeLeOneInvPosLe2 {a b : ℕ} (hab : a ≤ b) : s.tiA b ≤ s.tiA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBd).le (inv_le_one_of_one_le₀ h.logBd2) hab
/-- 证明 s.tiA c ≤ 1。 -/ theorem oneBd14 (c : ℕ) : s.tiA c ≤ 1 := h.powLeLeOneInvPosLe2 (Nat.zero_le c)
/-- 改写后证明 s.lam * s.tiA 1 = 1。 -/ theorem lamEqOne : s.lam * s.tiA 1 = 1 := by rw [Sc.tiA, pow_one, mul_inv_cancel₀ h.lamStrictBd.ne']
/-- 改写后证明 s.t ^ r * s.erA (a + r) = s.erA a。 -/ theorem pow20 (r a : ℕ) : s.t ^ r * s.erA (a + r) = s.erA a := by
  rw [Sc.erA, Sc.erA, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valPos5.ne', one_pow, mul_one]
/-- 改写后证明 100 * s.erA (a + 1) ≤ s.erA a。 -/ theorem addBd26 (a : ℕ) : 100 * s.erA (a + 1) ≤ s.erA a := by
  rw [← h.pow20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valPos4 _).le
/-- 证明 100 * s.erA b ≤ s.erA a。 -/ theorem mulBd8 {a b : ℕ} (hab : a < b) : 100 * s.erA b ≤ s.erA a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLeLeOneInvPosLe hab) (by norm_num)) (h.addBd26 a)
/-- 证明 100 * s.erA a ≤ 1。 -/ theorem mulLeOne2 {a : ℕ} (ha : 0 < a) : 100 * s.erA a ≤ 1 := h.mulBd8 ha
/-- 证明 s.lam ^ a ≤ s.lam ^ b。 -/ theorem derivle {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBd2 hab
/-- 逐步推得 100 * s.lam ^ a ≤ s.lam ^ b。 -/ theorem lamBd7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.facBd (pow_pos h.lamStrictBd a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivle hab
/-- 证明 1 ≤ s.lam ^ a。 -/ theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBd2
/-- 用线性估计证明 s.lam ^ a + s.lam ^ b ≤ s.lam ^ m。 -/ theorem lamBd8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBd7 ha, h.lamBd7 hb, h.oneLeLam m]
/-- 用多项式估计证明 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2。 -/ theorem lamBd10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBd]
/-- 逐步推得 s.J ≤ s.J ^ 3。 -/ theorem powBd52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBd2.trans h.J) three_ne_zero
/-- 用多项式估计证明 s.J ≤ 2 * s.J ^ 2。 -/ theorem powBoundAux_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBd2]
end toAffPt2
/-- 以 s.t ^ 2 为上界。 -/ theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow2 n h, evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))), evalEqDep 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
/-- 用线性估计证明 1 ≤ s.algMap n C₀。 -/ theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, evalEqDep 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
/-- 选取 f 使 α p, EvalGtNcard ε fun p => Q p (f p)。 -/
theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : sm12 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : EvalGtNcard ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcard ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩
/-- 证明 Loc (lieLeNorm X)。 -/ theorem locAux_13 {q : ℕ} {X : MSS → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
/-- 改写后证明 |(lieLeNorm X ω : ℝ)| ≤ q。 -/ theorem qBd {q : ℕ} [NeZero q] (X : MSS → ZMod q) (ω : MSS) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [lieLeNorm, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
/-- 逐点验证 moveVar g⁻¹ (moveVar g Z) = Z。 -/ theorem eIdL {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
/-- 逐点验证 moveVar g (moveVar g⁻¹ Z) = Z。 -/ theorem zE4 {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
/-- 选取 l 使 m ≠ coordIdx q l。 -/ theorem mDistinct (q : ℕ) (m : MAI) : ∃ l, m ≠ coordIdx q l :=
  (iNotMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)
/-- 选取 i 使 St i y。 -/ theorem existsValCond {Y : Type*} {St : ℕ → Y → Prop} {ValH : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValH y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) : ∃ i < M, ∃ y, St i y ∧ ValH y := by
  by_contra none
  have sFinA : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, indepAux_45⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := sFinA M le_rfl
  linarith [hN y]
end APF.ResGeo.MvPCases
end
end

section -- P.M88537
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
section
variable {s : Sc} (h : Arithmetic.Reg.toAffPt2 s)
include h
/-- 用多项式估计证明 s.J ≤ 2 * s.J ^ 2。 -/ theorem Arithmetic.Reg.toAffPt2.powBoundAux_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBd2]
end
/-- 以 (Arithmetic.Reg.sumEv s) ^ 2 为上界。 -/ theorem Arithmetic.Reg.logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [Arithmetic.Reg.Bd (n : ℝ)] [Arithmetic.Reg.Bd (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.Reg.subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ (Arithmetic.Reg.sumEv s) ^ 2 := by
  filter_upwards [Arithmetic.Reg.mulLePow2 n h, Arithmetic.Reg.evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (Arithmetic.Reg.addLeSubring_8 n C₀ hm),
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (Arithmetic.Reg.sumEv s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (Arithmetic.Reg.sumEv s) := by ring
    _ ≤ (Arithmetic.Reg.sumEv s) ^ 2 := by rw [sq]; gcongr
end
end
end

section -- P.M94695
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
/-- 在给定条件下推出 toAffPt2 s。 -/ theorem Arithmetic.AbsCast.subIff6 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, toAffPt2 s := by
  filter_upwards [Arithmetic.AbsCast.evalEqDep 100 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.evalE9 100 2 (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
section
variable {s : Sc} (h : toAffPt2 s)
include h
end
/-- 以 s.t ^ 2 为上界。 -/ theorem Arithmetic.AbsCast.logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n h,
    Arithmetic.AbsCast.evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (Arithmetic.AbsCast.addLeSubring_8 n C₀ hm),
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
/-- 用线性估计证明 1 ≤ s.algMap n C₀。 -/ theorem Arithmetic.AbsCast.oneBd31 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n h, Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end
end
end

section -- P.M36779
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo
variable [Arithmetic.AbsCast.srA]
open RMA
variable {Γ Δ : Type}
/-- 利用单调性证明 s.J ^ 20 ≤ s.algMap n C₀ 等条件。 -/ private theorem Arithmetic.AbsCast.powLeSm2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, s.J ^ 20 ≤ s.algMap n C₀ ∧
    ∀ p : sm12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [Arithmetic.AbsCast.mulLePow2 n h, Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hJA
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJA]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
/-- 利用单调性证明 a ≤ q 等条件。 -/ private theorem absoluteALePow2 {J a q : ℝ} (hJA : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Aux : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
/-- 利用单调性证明 ZMod ((p.1 : ℕ) ^ n), LocU E 等条件。 -/ private theorem Arithmetic.AbsCast.zLePow5 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q)
    (c : ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic.AbsCast.powLeSm2 n h, Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hJA q _ X c hq hX p
  have hq' : (s.algMap n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have dep131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := absoluteALePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueSymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
/-- 在给定条件下推出 MatPosBits s n C₀ (lieLeNorm X)。 -/ theorem Arithmetic.AbsCast.arSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [Arithmetic.AbsCast.zLePow5 n h, Arithmetic.AbsCast.cBd 0 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
/-- 清除分母后证明与模整数环有关的存在性结论。 -/
theorem Arithmetic.AbsCast.arSubIff6 : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {n C₀ : ℕ} {V : MSS → ℤ}, MatPosBits s n C₀ V → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E V := by
  filter_upwards [Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
/-- 给出 s.lam ^ c * √(Real.binEntropy τ + τ * N) 的上界。 -/ theorem Arithmetic.AbsCast.nLeLam (c : ℕ)
    (hAddLeAr : 4 * c + 1 ≤ Arithmetic.AbsCast.srA.be) : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiA c := by
  filter_upwards [Arithmetic.AbsCast.lamBd 3 (4 * c) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.cBd 1 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.cLeLam 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hc hJA hl τ N h0 hτ hN
  clear hAddLeAr
  have hJ0Aux : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ := (AbsLeEqCard.binLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgMapMemE : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Aux (by positivity), one_mul, show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiA c := by rw [Sc.tiA, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
/-- 借助整数运算证明 MesUnif J z L ↔ Loc L 等条件。 -/
private theorem absoluteLocIff_2P1483 {J z : ℝ} {L : MSS → ℤ} : MesUnif J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MAI}, DependsOn L (I : Set MAI) → ∀ A : Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
/-- 借助整数运算证明 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1。 -/ private theorem absoluteSizeBound_4P2377 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
/-- 利用外延性证明指数函数的归属条件。 -/ private theorem absoluteIccIdentityP1483 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (absoluteSizeBound_4P2377 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
/-- 证明 Loc (sm60 z l)。 -/ private theorem absoluteLoc9 (z : ℝ) (l : ℕ) : Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
/-- 在给定条件下推出 MatPosBits s n C₀ L。 -/ theorem Arithmetic.AbsCast.arSubIff7 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (z : ℝ) (L : MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [Arithmetic.AbsCast.zLePow5 n h, Arithmetic.AbsCast.mulLePow2 n h,
    Arithmetic.AbsCast.evalEqDep 1 (Arithmetic.AbsCast.xLeSr (by norm_num))] with s hs hD ht z L hz hL
  have hz0Aux : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algMap n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algMap n C₀ ≤ ⌊Real.exp z⌋₊ := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsLeEqCard.coord2 (absoluteSizeBound_4P2377 hz0Aux) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum (absoluteLoc9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [absoluteIccIdentityP1483 hz0Aux]
    exact (abs_sub_le_iff.1 ((absoluteLocIff_2P1483.1 hL).2 A)).2
  replace hτ := (locE2 g (AbsLeEqCard.locGt hE.1 (absoluteLoc9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locA g, le_trans (AbsLeEqCard.addBd5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [sm2, ← not_not.1 h₂]
  exact h₁
/-- 在给定条件下推出 let X。 -/ theorem Arithmetic.AbsCast.addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    exp36 (z / 2 + s.logSubIff n C₀) l ≠ exp36 (z - Real.log (expSubIff z)) l' → let X := sm60 (z / 2 + s.logSubIff n C₀) l
    let Y := sm60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MesUnif s.J z L ∧ (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : MixRen, eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧ Indep E L ∧ eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [Arithmetic.AbsCast.powLeSm2 n h, Arithmetic.AbsCast.cBd 2 (Arithmetic.AbsCast.xLeSr (by norm_num)),
    Arithmetic.AbsCast.lamBd2] with s hs hJA hpos z l l' hz ne X Y L
  set D : ℝ := (s.algMap n C₀ : ℝ)
  have dep131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCM4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJA.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsLeEqCard.addBd70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsLeEqCard.coord2 (l := l) (by omega), AbsLeEqCard.coord2 (l := l') (by omega), AbsLeEqCard.indepCoord ne⟩
  have small := (absoluteALePow2 hJA zero_le_one (dep131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨absoluteLocIff_2P1483.2 ⟨AbsLeEqCard.locGt (absoluteLoc9 _ l) (absoluteLoc9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsLeEqCard.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvAux => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsLeEqCard.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (absoluteALePow2 hJA (abs_nonneg (v : ℝ)) (dep131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 5)
    obtain ⟨hm₁, hm₂⟩ := absoluteALePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsLeEqCard.zLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Aux : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end
end
end

section -- P.M46990
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section PlaceSumIdentityCondition
variable {K : Type} [Field K] {M : FMS.{0} K} {k : ℕ}
/-- 用K定义 onePt2。 -/ def onePt2 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
/-- 用x.discretize定义 mat12。 -/ def mat12 (ρ : ℕ) (x : M.F) : M.F := (x.discretize 1 0 one_pos).truncate ρ
end PlaceSumIdentityCondition
variable {p : ℕ} [Fact p.Prime] [NeZero p]
end APF.Ultralimits
end
end

section -- P.M63347
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
section srAux7
variable {A : AGG} (d : ArakDeg A) (R : UFTopUnif) (lam : ℕ → ℕ)
/-- 将 fin、range 等组织成一组数据。 -/ structure IntLog (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.IsFinGenerated (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, BinFm.IntStep (y i) (ρ i)) ∧ (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
/-- 给出 filterAux_6 的逐点定义。 -/ abbrev filterAux_6 (A : AGG) := separationQuotientUltrafilter R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
/-- 要求 IntLog d R lam y 等条件。 -/ def InlH (y : ℕ → A.M.F) (x : filterAux_6 R lam A) : Prop := IntLog d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
/-- 用积定义 lam5。 -/ def lam5 (a : ℝ≥0) : Set (filterAux_6 R lam A) :=
  {x | ∃ y, InlH d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), BinFm.IntStep (y i) ⌈(a : ℝ) * lam i⌉₊}
/-- 用x定义 lamA。 -/ def lamA : Set (filterAux_6 R lam A) := {x | ∃ y, InlH d R lam y x} ∩ closure (⋃ a, lam5 d R lam a)
/-- 给出 sInfInlCond 的逐点定义。 -/ noncomputable def sInfInlCond (x : filterAux_6 R lam A) : ℝ :=
  sInf {r | ∃ y, InlH d R lam y x ∧ r = ultralimit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
/-- 要求存在 y 使 InlH d R lam y x。 -/ def InlCondLamCond (x : filterAux_6 R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, InlH d R lam y x ∧ (fun p => dist (A.reduceFil p.2 (y p.1)) (w p)) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end srAux7
/-- 将 A、d 等组织成一组数据。 -/ structure IndepH (R : UFTopUnif) where
  A : AGG
  d : ArakDeg A
  c₀ : ℝ
  hA : d.NumMap c₀
  lam : ℕ → ℕ
  tendstoGtLam_2 : Tendsto lam atTop atTop
  powBd15 : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  lamLeExp : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  hValuePos_7 : 0 < κ
  mvPolynomialIff : ℕ → ℝ
  naturalAux_20 : ℕ → ℝ
  hTendstoGtLam : Tendsto (fun i => mvPolynomialIff i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  hTendstoGtLam_2 : Tendsto (fun i => naturalAux_20 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (A.res p.2) R.n
  lam3 : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (lam p.1)
  rangeAux_3 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε → ∀ᶠ p in R.filterPrimes, Ar5 (ζ p) (mvPolynomialIff p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.FilterLogCond z → ∀ j : Fin R.n, ∃ (L : smVarieties) (y : ℕ → A.M.F) (E : _), R.MesUnif L z ∧ IntLog d R lam y ∧
    ultralimit R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.logLeRk2 z ∧ R.FilterPrimesPrimes (fun _ : Unit => L) E ∧
    (fun p => dist (A.reduceFil p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.filterPrimes] fun p => (lam p.1 : ℝ)
end APF.Ultralimits
end
end

section -- P.M11041
open Filter Topology Asymptotics
noncomputable section
namespace APF.Ultralimits.TransIsLtOne
variable {R : UFTopUnif} (S : IndepH R) {f : ℕ → ℝ}
/-- 证明极限的等式。 -/ theorem tendstoGtLam_2 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)
/-- 证明 (1 : ℝ) ≤ S.lam i。 -/ theorem lamBound_3 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := (tendstoGtLam_2 S).eventually_ge_atTop 1
/-- 证明 1 ≤ R.J i。 -/ theorem oneBound_6 (R : UFTopUnif) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  (R.hJA.mono_left R.hU).eventually_ge_atTop 1
/-- 证明 (S.lam i : ℝ) ^ 2 * R.J i 为正。 -/ theorem lamPos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) ^ 2 * R.J i := by
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h h'
  positivity
/-- 证明f的等式。 -/ theorem fEqFilter (h : Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    f =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := isLittleO_of_tendsto' ((lamBound_3 S).mono fun _ h₁ h₀ => absurd (h₀ ▸ h₁) (by norm_num)) h
/-- 改写后证明极限的等式。 -/ theorem tendstoGtLam_5 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ c) :
    Tendsto (fun i => f i / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := c).div_atTop (tendstoGtLam_2 S))
  filter_upwards [h] with i hi
  rw [norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right hi (Nat.cast_nonneg _)
/-- 逐步推得乘方的等式。 -/ theorem filterEq_5 (R : UFTopUnif) (c : ℝ) :
    (fun _ => c) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound |c| ?_
  filter_upwards [oneBound_6 R] with i hi
  exact le_mul_of_one_le_right (abs_nonneg c) ((Real.one_le_rpow hi (by norm_num)).trans (le_abs_self _))
/-- 逐步推得乘方的等式。 -/ theorem lamEqFilter : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJA
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_rpow_of_exponent_le hJA (by norm_num)).trans (le_abs_self _))
/-- 逐步推得乘方的等式。 -/ theorem addEqFilter (h₀ : ∀ i, 0 ≤ f i) (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) (c : ℕ) :
    (fun i => ((⌈f i⌉₊ + c : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (h.add (filterEq_5 R (1 + c)))
  rw [Real.norm_natCast, Nat.cast_add]
  exact le_trans (by linarith [Nat.ceil_lt_add_one (h₀ i)]) (le_abs_self _)
/-- 用线性估计证明乘方的等式。 -/ theorem powEqFilter (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    (fun i => f i ^ 2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have power : (fun i => (R.J i ^ (1 / 10 : ℝ)) ^ 2) =o[(R.U : Filter ℕ)] R.J := by
    have base : (fun x : ℝ => x ^ (1 / 5 : ℝ)) =o[atTop] fun x => x ^ (1 : ℝ) := by
      refine isLittleO_of_tendsto' ((eventually_gt_atTop 0).mono fun x hx h => absurd h (by positivity)) ?_
      refine (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
      norm_num
    refine (base.comp_tendsto (R.hJA.mono_left R.hU)).congr' ?_ (.of_forall fun i => Real.rpow_one _)
    filter_upwards [oneBound_6 R] with i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  refine ((h.pow 2).trans_isLittleO power).trans_isBigO (.of_bound' ?_)
  filter_upwards [lamBound_3 S, oneBound_6 R] with i h₁ h₂
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h₁)
/-- 选取 C 使 |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C。 -/ theorem filterLeC_2 (h : f =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |f i / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC, lamPos S] with i hi pos
  rwa [abs_div, div_le_iff₀ (abs_pos.2 pos.ne')]
/-- 改写后证明 |1 / (S.lam i : ℝ)| * a = a / S.lam i。 -/ theorem lamEq_14 (i : ℕ) (a : ℝ) : |1 / (S.lam i : ℝ)| * a = a / S.lam i := by
  rw [abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
end APF.Ultralimits.TransIsLtOne
end
end

section -- P.M85574
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA TransIsLtOne
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 用filterAux_6定义 filterAux_6。 -/ abbrev filterAux_6 := APF.Ultralimits.filterAux_6 R S.lam S.A
/-- 以 APF.Ultralimits.IntLog S.d R S.lam 定义此量。 -/ abbrev IntLog := APF.Ultralimits.IntLog S.d R S.lam
/-- 以 APF.Ultralimits.InlH S.d R S.lam 定义此量。 -/ abbrev InlH := APF.Ultralimits.InlH S.d R S.lam
/-- 以 APF.Ultralimits.lam5 S.d R S.lam 定义此量。 -/ abbrev lam5 := APF.Ultralimits.lam5 S.d R S.lam
/-- 以 APF.Ultralimits.lamA S.d R S.lam 定义此量。 -/ abbrev lamA := APF.Ultralimits.lamA S.d R S.lam
/-- 用sInfInlCond定义 sInfInlCond。 -/ abbrev sInfInlCond := APF.Ultralimits.sInfInlCond S.d R S.lam
/-- 给出 ht 的逐点定义。 -/ def ht (y : ℕ → S.A.M.F) : ℝ := ultralimit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)
/-- 证明LipschitzWith的等式。 -/ theorem lipschitzWithGt (g : ProjVarsAux) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toGsGeo.isoAux2 (g i)).lipschitzWith
/-- 构造满足距离条件的 C。 -/ theorem exFilter (g : ProjVarsAux) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [GsGeo.arLeftMat, GsGeo.exFilter, dist_self, mul_zero]⟩
/-- 给出 filterAux_13 的逐点定义。 -/
def filterAux_13 (g : ProjVarsAux) : S.filterAux_6 → S.filterAux_6 := (separationQuotientUltrafilter.injEqIsPushout (fun i y => g i • y) 1 (S.lipschitzWithGt g) (S.exFilter g)).choose
/-- 逐步推得积的等式。 -/ theorem lipschitzGtLam (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.truncate (a * S.lam i)).negShift :=
  .of_dist_le_mul fun y z => (L2F.distBd2 (matE7 S.A) _ _).trans ((L2F.lipschitzGtLam _).dist_le_mul y z)
/-- 构造满足距离条件的 C。 -/ theorem existsFilter_2 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate (a * S.lam i)).negShift) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42, dist_self, mul_zero]⟩
/-- 给出 filterAux_12 的逐点定义。 -/ def filterAux_12 (a : ℝ≥0) : S.filterAux_6 → S.filterAux_6 :=
  (separationQuotientUltrafilter.injEqIsPushout (fun i y => (y.truncate (a * S.lam i)).negShift) 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose
/-- 给出 boundedFiltrationFamily 的逐点定义。 -/
private abbrev boundedFiltrationFamily := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
/-- 证明 1 (S.filterAux_13 g) 的利普希茨条件。 -/ private theorem lipschitzWithFilter (g : ProjVarsAux) : LipschitzWith 1 (S.filterAux_13 g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.1
/-- 给出 map 的逐点定义。 -/ private def boundedFiltrationFamily.map {S : IndepH R} (f : ℕ → S.A.M.F → S.A.M.F) (evalBd : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.boundedFiltrationFamily) : S.boundedFiltrationFamily :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (evalBd i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
/-- 给出 valStrictBd 的逐点定义。 -/
private def boundedFiltrationFamily.valStrictBd {S : IndepH R} (g : ProjVarsAux) : S.boundedFiltrationFamily → S.boundedFiltrationFamily :=
  boundedFiltrationFamily.map (fun i y => g i • y) (S.lipschitzWithGt g) fun i => S.A.toGsGeo.exFilter (g i)
/-- 给出 inlLeDist 的逐点定义。 -/ private def boundedFiltrationFamily.inlLeDist {S : IndepH R} (a : ℝ≥0) : S.boundedFiltrationFamily → S.boundedFiltrationFamily :=
  boundedFiltrationFamily.map (fun i y => (y.truncate (a * S.lam i)).negShift) (S.lipschitzGtLam a) fun i => by rw [TransIsLtOne.existsFilter_2, L2F.valEqZero42]
/-- 证明S.filterAux_13的等式。 -/
private theorem filterEq_29 (g : ProjVarsAux) (p : S.boundedFiltrationFamily) : S.filterAux_13 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valStrictBd g) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzWithGt g) (S.exFilter g)).choose_spec.2 p _ fun _ => rfl
/-- 证明S.filterAux_12的等式。 -/
private theorem filterEq_20 (a : ℝ≥0) (p : S.boundedFiltrationFamily) : S.filterAux_12 a (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.inlLeDist a) :=
  (separationQuotientUltrafilter.injEqIsPushout _ 1 (S.lipschitzGtLam a) (S.existsFilter_2 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.filterAux_6} {y y' : ℕ → S.A.M.F}
/-- 证明极限的等式。 -/ private theorem boundedFiltrationFamily.tendstoGtDist (p q : S.boundedFiltrationFamily) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamEq_14 S i _
/-- 逐步推得关于S.InlH的断言。 -/ private theorem boundedFiltrationFamily.rep (p : S.boundedFiltrationFamily) (h : S.IntLog y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlH y (separationQuotientUltrafilter.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientUltrafilter.mk_eq_mkImpl.2 (e.congr fun i => (lamEq_14 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [lamEq_14] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁
/-- 逐步推得i的等式。 -/ private theorem filterEq_32 (h : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : (fun i => (y' i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mom1 - (y' i).mom1) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2F.subLeDist2 (matE7 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (fEqFilter S e))
/-- 证明极限的等式。 -/ private theorem tendstoGtDist_6 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := tendstoGtLam_5 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)
/-- 逐步推得乘方的等式。 -/ private theorem IntLog.filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)
/-- 证明极限的等式。 -/ theorem InlH.tendstoGtDist (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact boundedFiltrationFamily.tendstoGtDist ⟨y, b⟩ ⟨y', b'⟩
/-- 改写后证明极限的等式。 -/ theorem InlH.tendstoGtLim (h : S.InlH y x) (h' : S.InlH y' z) :
    Tendsto (fun i => RMA.cPair (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RMA.cPair x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (separationQuotientUltrafilter.tendstoGtLim ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
/-- 改写后证明极限的等式。 -/ theorem InlH.tendstoGtLam (h : S.InlH y x) :
    Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) ∧
    Tendsto (fun i => RMA.radius (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) ∧
    Tendsto (fun i => dist (y i) (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).negShift / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist7 (matE7 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have fueterPolyaConjectureStatement : Tendsto (fun i => RMA.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RMA.radius x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (separationQuotientUltrafilter.tendstoGtLam ⟨y, b⟩).congr fun i => lamEq_14 S i _
  refine ⟨fueterPolyaConjectureStatement, fueterPolyaConjectureStatement.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
/-- 证明极限的比较关系。 -/ theorem IntLog.tendstoBound_3 (h : S.IntLog y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := filterLeC_2 S h.height
  have lim := tendstoTendstoGt R.U hC
  exact ⟨lim, ge_of_tendsto lim ((lamPos S).mono fun i hi => div_nonneg (S.d.valNonneg4 (h.fin i)) hi.le)⟩
/-- 选取 x 使 S.InlH y x。 -/ theorem IntLog.idealBd2 (h : S.IntLog y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), RMA.radius (y i) ≤ C * S.lam i) :
    ∃ x, S.InlH y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, lamBound_3 S] with i hi h₁
  rwa [lamEq_14, div_le_iff₀ (by linarith)]
/-- 证明 S.InlH y' x。 -/ theorem InlH.rootFilter (h : S.InlH y x) (h' : S.IntLog y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlH y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact boundedFiltrationFamily.rep ⟨y, b⟩ h' e
/-- 选取 y' 使 S.IntLog y'。 -/ theorem supportMonomEq (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IntLog y' ∧ (∀ i, BinFm.IntStep (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.IsFinGenerated (y i) ∧ BinFm.IntStep (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.IsFinGenerated (y' i) ∧ BinFm.IntStep (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.aevalIff, BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩]
  have statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩, hm.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, statement_eq_proof_type⟩
/-- 化简后得到 S.ht y' ≤ t * S.ht y。 -/ private theorem IntLog.heightLogHeight (h : S.IntLog y) (h' : S.IntLog y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := le_of_tendsto_of_tendsto h'.tendstoBound_3.1 (h.tendstoBound_3.1.const_mul t) ((lamPos S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)
/-- 化简后得到 S.InlH (fun _ => 0) 0。 -/ theorem repEqZero_2 : S.InlH (fun _ => 0) 0 :=
  ⟨⟨fun _ => .aevalIff, ⟨fun _ => 0, fun _ => .aevalIff, filterEq_5 R _⟩, by simpa only [L2F.valEqZero6] using isLittleO_zero _ _,
    by simpa only [S.d.depEqOne] using isBigO_zero _ _⟩, _, separationQuotientUltrafilter.const2⟩
/-- 逐步推得和的比较关系。 -/ private theorem IntLog.box (h : S.IntLog y) (h' : S.IntLog y') :
    S.IntLog (fun i => (APF.RMA.box (y i) (y' i))) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBd4⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hLamBd4).add (filterEq_5 R _)
  have powLeAdd := (powEqFilter S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (APF.RMA.box (y i) (y' i)) ≤ S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    logBd70 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((lab i).lam2 (by omega))
      ((lab' i).lam2 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.IntLog fun i => (APF.RMA.box (y i) (y' i)) := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (lab i).castBox (lab' i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add hLamBd4
    · simpa only [L2F.addE] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add powLeAdd.isBigO)
      exact (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendstoBound_3.1.add h'.tendstoBound_3.1).add powLeAdd.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendstoBound_3.1 lim ((lamPos S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
/-- 逐点验证和的比较关系。 -/ theorem InlH.box (h : S.InlH y x) (h' : S.InlH y' z) :
    S.InlH (fun i => (APF.RMA.box (y i) (y' i))) (APF.RMA.box x z) ∧ S.ht (fun i => (APF.RMA.box (y i) (y' i))) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨hMulVecLinEq, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox (⟨y, b⟩ : S.boundedFiltrationFamily) ⟨y', b'⟩
  obtain rfl : w = fun i => (APF.RMA.box (y i) (y' i)) := funext e
  exact ⟨⟨(IntLog.box adm hMulVecLinEq).1, hw, sum⟩, (IntLog.box adm hMulVecLinEq).2⟩
/-- 选取 y' 使 S.InlH y' (t • x)。 -/ theorem InlH.smul (h : S.InlH y x) (t : ℝ≥0) : ∃ y', S.InlH y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧ ∀ i ρ, BinFm.IntStep (y i) ρ → BinFm.IntStep (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD opTgt lab using fun i => exAlgRange S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (opTgt i))
  have hMulVecLinEq : S.IntLog y' := ⟨fin, ⟨_, fun i => lab i _ (hy i), addEqFilter (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      filterEq_32 (by simpa only [L2F.mul2] using adm.mean.const_mul_left t) e, IntLog.filterEq_10 adm fin hD⟩
  exact ⟨y', boundedFiltrationFamily.rep (separationQuotientUltrafilter.distTendstoNhdsUnique t ⟨y, b⟩) hMulVecLinEq e, IntLog.heightLogHeight adm hMulVecLinEq hD, opTgt, lab⟩
/-- 化简后得到S.InlH的等式。 -/ theorem InlH.valStrictBd (h : S.InlH y x) (g : ProjVarsAux) :
    S.InlH (fun i => g i • y i) (S.filterAux_13 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.actAbsEq (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).valStrictBd _, ⟨ρ, fun i => mapTopBot (hy i) _, hρ⟩, ?_, ?_⟩, _, S.filterEq_29 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [GsGeo.arLeftMat, GsGeo.sgMatEq] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
/-- 选取 y' 使 S.InlH y' (S.filterAux_12 a x)。 -/ theorem InlH.inlLeDist (h : S.InlH y x) (a : ℝ≥0) : ∃ y', S.InlH y' (S.filterAux_12 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate (a * S.lam i)).negShift) ≤ 3) ∧ ∀ i, BinFm.IntStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD opTgt lab using fun i => distBd29 S.d (adm.fin i) (hy i) (a * S.lam i)
  have lab' : ∀ i, BinFm.IntStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using lab i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).truncate (a * S.lam i)).negShift (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (opTgt i))
  have hMulVecLinEq : S.IntLog y' := ⟨fin, ⟨_, lab', addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0⟩,
      filterEq_32 (by simpa only [L2F.valEqZero13 (matE7 S.A)] using isLittleO_zero _ _) e, IntLog.filterEq_10 adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ IntLog.heightLogHeight adm hMulVecLinEq hD', fun i => (opTgt i).trans (by norm_num), lab'⟩
  rw [S.filterEq_20 a ⟨y, b⟩]
  exact boundedFiltrationFamily.rep _ hMulVecLinEq e
/-- 证明 x ∈ S.lamA。 -/ theorem lam5.powDvdIdeal {a} (h : x ∈ S.lam5 a) : x ∈ S.lamA :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
/-- 利用单调性证明 x ∈ S.lam5 a'。 -/ theorem lam5.mono {a a'} (h : x ∈ S.lam5 a) (ha : a ≤ a') : x ∈ S.lam5 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.lam2 (Nat.ceil_mono (by gcongr))⟩
/-- 逐步推得 t • x ∈ S.lam5 (t * a)。 -/ theorem lam5.smul {a} (h : x ∈ S.lam5 a) (t : ℝ≥0) : t • x ∈ S.lam5 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, -, -, lab⟩ := InlH.smul rep t
  obtain ⟨ρ, hy', -⟩ := coeffEqAeval.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendstoGtDist_6 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := distLeSub (matE7 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [lamE2 (lab i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (coeffEqAeval.1.fin i).inlLeDist (n i)
  have lab' := fun i => lowCeilLe (hy' i) (n i)
  refine ⟨fun i => (y' i).truncate (n i), coeffEqAeval.rootFilter ⟨fin, ⟨n, lab', ?_⟩, filterEq_32 coeffEqAeval.1.mean e, ?_⟩ e, .of_forall lab'⟩
  · exact addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0
  · exact IntLog.filterEq_10 coeffEqAeval.1 fin fun i => (S.d.negLeNegMonoLe (coeffEqAeval.1.fin i) _).trans_eq (one_mul _).symm
/-- 用线性估计证明 (APF.RMA.box x z) ∈ S.lam5 (a + a' + 2)。 -/
private theorem lam5.box {a a'} (h : x ∈ S.lam5 a) (h' : z ∈ S.lam5 a') : (APF.RMA.box x z) ∈ S.lam5 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, hy'⟩ := h'
  refine ⟨_, (InlH.box rep coeffEqAeval).1, ?_⟩
  filter_upwards [hy, hy', lamBound_3 S] with i hi hi' h₁
  refine (hi.castBox hi').lam2 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
/-- 证明 S.filterAux_13 g x ∈ S.lam5 a。 -/ private theorem lam5.valStrictBd {a} (h : x ∈ S.lam5 a) (g : ProjVarsAux) : S.filterAux_13 g x ∈ S.lam5 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (InlH.valStrictBd rep g).1, hy.mono fun i hi => mapTopBot hi (g i)⟩
/-- 证明 S.filterAux_12 a x ∈ S.lam5 (2 * a)。 -/ private theorem InlH.filterMemLam (h : S.InlH y x) (a : ℝ≥0) : S.filterAux_12 a x ∈ S.lam5 (2 * a) := by
  obtain ⟨y', rep, -, -, lab⟩ := h.inlLeDist a
  exact ⟨y', rep, .of_forall lab⟩
/-- 逐步推得 x ∈ S.lamA。 -/ theorem InlH.powDvdIdeal (h : S.InlH y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).truncate (a * S.lam i)) ≤ ε * S.lam i) : x ∈ S.lamA := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.filterAux_12 a x, Set.mem_iUnion.2 ⟨_, h.filterMemLam a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendstoGtLam.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.filterEq_20 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (boundedFiltrationFamily.tendstoGtDist _ _) bound ?_
  filter_upwards [ha, lamBound_3 S] with i hi h₁
  have triA := dist_triangle (y i) (y i).negShift ((y i).truncate (a * S.lam i)).negShift
  have short := L2F.distBd2 (matE7 S.A) (y i) ((y i).truncate (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (triA.trans (by linarith)) (Nat.cast_nonneg _)
/-- 证明 f x ∈ S.lamA。 -/
private theorem coeffMapToIntAlgHom {f : S.filterAux_6 → S.filterAux_6} (hf : Continuous f) (rep : ∀ y x, S.InlH y x → ∃ y', S.InlH y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.lam5 a, ∃ a', f x ∈ S.lam5 a') : ∀ x ∈ S.lamA, f x ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
/-- 证明 (0 : S.filterAux_6) ∈ S.lamA。 -/ theorem filterMemLam_2 : (0 : S.filterAux_6) ∈ S.lamA :=
  lam5.powDvdIdeal (a := 0) ⟨_, repEqZero_2, .of_forall fun _ => BinFm.IntStep.aevalIff.lam2 (Nat.zero_le _)⟩
/-- 证明 t • x ∈ S.lamA。 -/ theorem lamMembership_2 (t : ℝ≥0) : ∀ x ∈ S.lamA, t • x ∈ S.lamA :=
  coeffMapToIntAlgHom (LipschitzWith.of_dist_le_mul fun x z => (RMA.distE t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, lam5.smul h t⟩
/-- 证明 (APF.RMA.box x z) ∈ S.lamA。 -/ theorem lamGtRange : ∀ x ∈ S.lamA, ∀ z ∈ S.lamA, (APF.RMA.box x z) ∈ S.lamA := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (InlH.box hy hy').1⟩, map_mem_closure₂ contGt hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, lam5.box ha ha'⟩
/-- 证明 S.filterAux_13 g x ∈ S.lamA。 -/ theorem filterMemLam_3 (g : ProjVarsAux) : ∀ x ∈ S.lamA, S.filterAux_13 g x ∈ S.lamA :=
  coeffMapToIntAlgHom (S.lipschitzWithFilter g).continuous (fun _ _ h => ⟨_, (h.valStrictBd g).1⟩) fun a _ h => ⟨a, lam5.valStrictBd h g⟩
/-- 证明 S.filterAux_12 a x ∈ S.lam5 (2 * a)。 -/ theorem filterMemLam (a : ℝ≥0) : ∀ x ∈ S.lamA, S.filterAux_12 a x ∈ S.lam5 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => InlH.filterMemLam hy a
/-- 逐步推得 S.filterAux_13 1 x = x。 -/ theorem filterEqX (x : S.filterAux_6) : S.filterAux_13 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  exact (S.filterEq_29 1 p).trans (separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i)))
/-- 求出 S.filterAux_13 (g * h) x 的等价表达式。 -/
theorem filterEq_13 (g h : ProjVarsAux) (x : S.filterAux_6) : S.filterAux_13 (g * h) x = S.filterAux_13 g (S.filterAux_13 h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [S.filterEq_29, S.filterEq_29, S.filterEq_29]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
/-- 求出 S.filterAux_13 g (APF.RMA.box x z) 的等价表达式。 -/
theorem filterEq_18 (g : ProjVarsAux) (x z : S.filterAux_6) : S.filterAux_13 g (APF.RMA.box x z) = (APF.RMA.box (S.filterAux_13 g x) (S.filterAux_13 g z)) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  obtain ⟨w, hw, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox p q
  obtain ⟨w', hw', sum'⟩ := separationQuotientUltrafilter.existsDistBoundBox (boundedFiltrationFamily.valStrictBd g p) (boundedFiltrationFamily.valStrictBd g q)
  rw [sum, S.filterEq_29, S.filterEq_29, S.filterEq_29, sum']
  refine separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toGsGeo.sgAbsEq2 (g i) _ _)
/-- 求出 S.filterAux_13 g (t • x) 的等价表达式。 -/
theorem filterEq_7 (g : ProjVarsAux) (t : ℝ≥0) (x : S.filterAux_6) : S.filterAux_13 g (t • x) = t • S.filterAux_13 g x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  rw [separationQuotientUltrafilter.subfieldEqEq, S.filterEq_29, S.filterEq_29, separationQuotientUltrafilter.subfieldEqEq]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => S.A.toGsGeo.sgAbsEq (g i) t (p.val i))
/-- 改写后证明左端表达式等于 RMA.cPair x z。 -/
theorem matrixEq_389 (g : ProjVarsAux) (x z : S.filterAux_6) : RMA.cPair (S.filterAux_13 g x) (S.filterAux_13 g z) = RMA.cPair x z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveAux_2 z
  rw [S.filterEq_29, S.filterEq_29]
  refine tendsto_nhds_unique (separationQuotientUltrafilter.tendstoGtLim _ _) ((separationQuotientUltrafilter.tendstoGtLim p q).congr fun i => ?_)
  exact congrArg _ (S.A.toGsGeo.mat34 (g i) (p.val i) (q.val i)).symm
end IndepH
end APF.Ultralimits
end
end

section -- P.M84051
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ} (hM : M.mass = 1)
/-- 化简后得到积的不等关系。 -/ private theorem pairwiseNeFin {a b : OnePoint K} (h : a ≠ b) :
    BinFm.toZeroMat a 0 0 * BinFm.toZeroMat b 0 1 ≠ BinFm.toZeroMat a 0 1 * BinFm.toZeroMat b 0 0 := by
  cases a <;> cases b <;> simp_all [BinFm.toZeroMat, eq_comm]
/-- 用行列式定义 dAux。 -/ private def dAux {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : BinFm.Data M k where
  g v := BinFm.toZeroMat (N v)
  det v := by rw [BinFm.matEqOne2]; exact one_ne_zero
  pairwise_point_ne _ _ h := pairwiseNeFin (hN.ne h)
  z := z
  R := ρ
  int := hz
/-- 选取 D 使 (∀ v, D.g v = BinFm.toZeroMat (N v))。 -/ theorem equivFinE {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) : ∃ D : BinFm.Data M k, (∀ v, D.g v = BinFm.toZeroMat (N v)) ∧ D.z = z ∧ D.R = ρ := ⟨dAux hN hz, fun _ => rfl, rfl, rfl⟩
/-- 求出 suppMonomialD3 hM N z s 的等价表达式。 -/ private theorem dId3 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F} {ρ : Fin k → ℕ}
    (hz : ∀ v, BinFm.IntStep (z v) (ρ v)) {s : K × K} (hs : s ≠ 0) : suppMonomialD3 hM N z s = (dAux hN hz).saturatedFil.fiber s :=
  suppMonomialEq hM (dAux hN hz) N (fun _ => ⟨1, (one_smul _ _).symm⟩) hs
/-- 化简后得到 D.saturatedFil.fiber s = 0。 -/
private theorem valueEqZero_123 (D : BinFm.Data M k) (hz : ∀ v, D.z v = 0) {s : K × K} (hs : s ≠ 0) : D.saturatedFil.fiber s = 0 := by
  let D₀ : BinFm.Data M 0 := ⟨Fin.elim0, (·.elim0), (·.elim0), Fin.elim0, Fin.elim0, (·.elim0)⟩
  have drop := BinFm.natAbs4 D₀ D Function.Embedding.ofIsEmpty 0 (·.elim0) (·.elim0) (fun v _ => hz v) s 1 one_ne_zero
  simpa [BinFm.valEqZero127 D₀ s hs, L2F.natAbsEqX] using drop
/-- 改写后证明半径的比较关系。 -/ theorem distBound_75 {N : Fin k → OnePoint K} (hN : Function.Injective N) {z z' : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) (hz' : ∀ v, ∃ ρ, BinFm.IntStep (z' v) ρ) {s : K × K} (hs : s ≠ 0) :
    dist (suppMonomialD3 hM N z s) (suppMonomialD3 hM N z' s) ≤ ∑ v, dist (z v) (z' v) ∧ RMA.radius (suppMonomialD3 hM N z s) ≤ ∑ v, RMA.radius (z v) := by
  choose ρ hz using hz
  choose ρ' hz' using hz'
  rw [dId3 hM hN hz hs, dId3 hM hN hz' hs]
  refine ⟨BinFm.distBd11 (dAux hN hz) (dAux hN hz') rfl s hs, ?_⟩
  have := BinFm.distBd11 (dAux hN hz) (dAux hN fun _ => BinFm.IntStep.aevalIff) rfl s hs
  rwa [valueEqZero_123 (dAux hN fun _ => BinFm.IntStep.aevalIff) (fun _ => rfl) hs] at this
/-- 求出 RMA.radius (suppMonomialD3 hM N z s) 的等价表达式。 -/ theorem dataEqHsEq {N : Fin k → OnePoint K} (hN : Function.Injective N) {z : Fin k → M.F}
    (hz : ∀ v, ∃ ρ, BinFm.IntStep (z v) ρ) {s s' : K × K} (hs : s ≠ 0) (hs' : s' ≠ 0) :
    RMA.radius (suppMonomialD3 hM N z s) = RMA.radius (suppMonomialD3 hM N z s') := by
  choose ρ hz using hz
  rw [dId3 hM hN hz hs, dId3 hM hN hz hs', ← sq_eq_sq₀ (valNN _) (valNN _), L2F.powEqInt, L2F.powEqInt, BinFm.SaturatedFil.stepHpEq _ hs hs']
/-- 化简后得到 (onePt2 K) 的单射性。 -/ theorem injectiveOnePoint : Function.Injective (onePt2 K) := fun v w h => by
  fin_cases v <;> fin_cases w <;> simp_all [onePt2]
/-- 化简后得到 BinFm.IntStep (mat12 ρ x) ρ。 -/ theorem supportMonomMatrix (ρ : ℕ) (x : M.F) : BinFm.IntStep (mat12 ρ x) ρ := by
  refine .lowLeRfl (fun a => ?_) (L2F.lowEqLeft _ ρ)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -ρ ↔ a ≤ -ρ := by exact_mod_cast Int.ceil_le (z := -ρ)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ ρ ↔ a ≤ ρ := by exact_mod_cast Int.ceil_le (z := ρ)
  simp only [mat12, L2F.stepE, NNReal.coe_natCast, low, high, L2F.inlEqStep, sub_zero, div_one, Int.ceil_intCast]
open Classical in
/-- 利用外延性证明 Finset.univ.image N = {N 0, N 1, N 2}。 -/ private theorem imageFinThree (N : Fin 3 → OnePoint K) : Finset.univ.image N = {N 0, N 1, N 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
include hM
/-- 求出 RMA.radius (evalE7 p N z s) 的等价表达式。 -/ theorem evalEqEq_10 {N : Fin k → OnePoint K} (hN : Function.Injective N) (z : Fin k → M.F) (s s' : OnePoint K) :
    RMA.radius (evalE7 p N z s) = RMA.radius (evalE7 p N z s') := ResGeo.sqEqNonnegEq p _ _ s s'
/-- 改写后证明 let h。 -/ theorem evalEqOnePoint (x y z : M.F) : let h := evalE7 p (onePt2 K) ![x, y, z] (0 : K)
    RMA.radius h ^ 2 ≤ RMA.cPair x h + RMA.cPair (APF.RMA.box y z) h := by
  have inj := injectiveOnePoint (K := K)
  have main := powLeMat8 p hM (onePt2 K 0) (onePt2 K 1) (onePt2 K 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (Function.extend (onePt2 K) ![x, y, z] 0)
  simp only [inj.extend_apply] at main
  rw [evalE7, imageFinThree]
  exact main
omit hM in
/-- 求出 g • evalE7 p N z s 的等价表达式。 -/ theorem evalEqEq_7 (W : GsGeo K) (g : sgEquiv) {N : Fin k → OnePoint K} (hN : Function.Injective N)
    (z : Fin k → W.M.F) (s : OnePoint K) : g • evalE7 p N z s = evalE7 p N (fun v => g • z v) s := by
  classical
  refine (ResGeo.appRange p _ _ s (W.act.hom g) (W.rank_act g Unit)).symm.trans (ResGeo.rangeOnePtEq p _ _ _ s fun v hvAux => ?_)
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hvAux
  rw [hN.extend_apply, hN.extend_apply]
  rfl
omit hM [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (W : GsGeo K) {Γ Δ : Type}
/-- 求出 RMA.radius (lab W l Z) ^ 2 的等价表达式。 -/ theorem labEqPow (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : RMA.radius (lab W l Z) ^ 2 = l ^ 2 * ResGeo.H Z := by
  rw [← ResGeo.radiusentropy (W := W) h, ← mul_pow, ← val3]
  rfl
/-- 求出 RMA.cPair (lab W l Z) (lab W l' Z') 的等价表达式。 -/ theorem matrixEqMul_26 (l l' : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : ResGeo.DetBy Z' Z) :
    RMA.cPair (lab W l Z) (lab W l' Z') = l * l' * ResGeo.H Z' := by
  rw [← ResGeo.coneDetermined (W := W) h h', ← mat9]
  rfl
/-- 给出 dist (lab W l Z) (lab W l Z') 的上界。 -/ theorem distBd73 (l : ℝ≥0) {Z : MSS → Γ} {Z' : MSS → Δ} (h : Loc Z) (h' : Loc Z') : dist (lab W l Z) (lab W l Z') ≤
    l * (√(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z') + √(ResGeo.H (ResGeo.pairV Z Z') - ResGeo.H Z)) :=
  (RMA.distE l _ _).trans_le (mul_le_mul_of_nonneg_left (ResGeo.distadd h h') l.coe_nonneg)
/-- 逐步推得 g • lab W l Z = lab W l (moveVar g Z)。 -/ theorem labEqZ (g : sgEquiv) (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) : g • lab W l Z = lab W l (moveVar g Z) :=
  (W.sgAbsEq g l _).trans (congrArg (l • ·) (ResGeo.locE g h))
/-- 利用外延性证明平方根的等式。 -/ private theorem labEqGaussianReal (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) :
    (lab W l Z).rankMes = (ProbabilityTheory.gaussianReal 0 1).map fun z => l * √(ResGeo.H Z) * z := by
  have law : (W.F (PathP.F (Setoid.ker Z))).rankMes = _ := ResGeo.rankgs h
  rw [lab, L2F.mul105, law, ProbabilityTheory.gaussianReal_map_const_mul, ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_zero]
  congr 1
  ext
  simp [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), ResGeo.valNonneg20 Z]
/-- 给出 dist (lab W l Z) (mat12 ρ (lab W l Z)) 的上界。 -/ theorem distLePow_11 (l : ℝ≥0) {Z : MSS → Γ} (h : Loc Z) {ρ : ℕ} (hρ : 0 < ρ) :
    dist (lab W l Z) (mat12 ρ (lab W l Z)) ≤ 2 + 2 * (l ^ 2 * ResGeo.H Z) / ρ := by
  have tail := GaussianRealMgfTheory.distBound_41 (labEqGaussianReal W l h) (ρ := ρ) (Nat.cast_pos.2 hρ)
  have round := L2F.distLeMul (θ := 0) one_pos (lab W l Z)
  have clip := (L2F.lipschitzGtLam (ρ : ℝ≥0)).dist_le_mul (lab W l Z) ((lab W l Z).discretize 1 0 one_pos)
  rw [mul_pow, Real.sq_sqrt (ResGeo.valNonneg20 Z), NNReal.coe_natCast] at tail
  rw [show APF.totalRank (W.M.Sub Unit) = 1 from W.mass, Real.sqrt_one] at round
  rw [NNReal.coe_one, one_mul] at clip
  exact (dist_triangle _ ((lab W l Z).truncate ρ) _).trans ((add_le_add tail (clip.trans round)).trans (by linarith))
end APF.Ultralimits
end
end

section -- P.M91281
open scoped NNReal BigOperators
namespace APF.Ultralimits.IsBigAsymptotics
open RMA
/-- 求出 cardEqT σ n κ x y 的等价表达式。 -/ theorem ofApplyEqRange (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    cardEqT σ n κ x y = cardEqT σ n 1 x y * κ := by
  simp only [cardEqT]
  split_ifs <;> simp
/-- 证明 LocU (E ())。 -/ theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : Unit → MSS → Γ} (h : LocU fun ω α => E α ω) : LocU (E ()) :=
  (ResGeo.iffIndep.1 h).1 ()
/-- 给出 dist x (x.truncate A) 的上界。 -/ theorem distBound_109 {L : Type*} [CRL L] (x y : L2F L) (A : ℝ≥0) :
    dist x (x.truncate A) ≤ 2 * dist x y + dist y (y.truncate A) := by
  have short := (L2F.lipschitzGtLam A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.truncate A) (x.truncate A)]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod (p ^ n)}
  (hE : LocU fun ω α => E α ω)
include h hE
/-- 改写后证明 ζ E 0 = 0。 -/ theorem valEqZero87 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, RMA.zero_smul']
/-- 给出 dist (ζ E a) ((ζ E a).truncate (A * t)) 的上界。 -/ theorem distLePow_20 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : RMA.radius (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have hPowLePowLeftEq_3 := pow_le_pow_left₀ (RMA.valNN _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * (c * t) ^ 2 := le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith
end APF.Ultralimits.IsBigAsymptotics
end
