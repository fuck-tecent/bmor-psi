import Conjectures.Goldbach.AlreadFourTerm.Abc.FiltrationIntegrals
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M68977 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
inductive valSr
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def valSr.u : valSr → ℕ → ℕ | .fin u => u | .inf u => u
def valSr.finInf : valSr → unifOnA | .fin u => coeffEqSupp u | .inf _ => 1
def valSr.natDeg : valSr → smVarieties → smVarieties → smVarieties
  | .fin u, X, Y => X + coeffEqSupp u • Y
  | .inf u, X, Y => coeffEqSupp u • X + Y
noncomputable def valSr.depth (R : UFTopUnif) (𝔭 : valSr) : ℝ := R.logLeRk2 fun i => Real.log (𝔭.u i)
def valSr.SrLam (R : UFTopUnif) (𝔭 : valSr) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.FilterExp2 (coeffEqSupp 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def valSr.LinearIndependentCond_2 (R : UFTopUnif) : valSr → valSr → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
structure LimitGeometry (R : UFTopUnif) where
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
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  impSmulGt : ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) (g : ProjVarsAux) a, (∀ α, ∃ z, R.MesUnif (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  impLocEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → smVarieties) a, (∀ α, ∃ z, R.MesUnif (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.RealCond_2 (Z α) (Z' α)) → K Z a = K Z' a
  updateEq_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) (α γ : σ) (β χ : unifOnA) a, α ≠ γ →
    (∀ α, ∃ z, R.MesUnif (Z α) z) → R.MeasureUniformOnCond_2 Z → R.FilterExp2 β → R.FilterExp2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.MesUnif (β • Z α + χ • Z γ) z) → (∀ l, subMemL (fun j => a (α, j)) l ≤ subMemL (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  mulBoundAux_50 : ∀ (Z : smVarieties) z (a : Fin R.n → ℝ≥0), R.MesUnif Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n κ a * R.logLeRk2 z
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
private abbrev fieldProjectionType68977 {T : Sort*} (_ : T) := T
instance fieldProjection68977Aux1Part0 : fieldProjectionType68977 @LimitGeometry.cone := @LimitGeometry.cone
instance fieldProjection68977Aux1Part1 : fieldProjectionType68977 @LimitGeometry.act := @LimitGeometry.act
instance fieldProjection68977Aux1Part2 : fieldProjectionType68977 @LimitGeometry.mBImpl := @LimitGeometry.mBImpl
instance fieldProjection68977Aux1Part3 : fieldProjectionType68977 @LimitGeometry.cBImpl := @LimitGeometry.cBImpl
instance fieldProjection68977Aux1Part4 : fieldProjectionType68977 @LimitGeometry.botGt := @LimitGeometry.botGt
instance fieldProjection68977Aux1Part5 : fieldProjectionType68977 @LimitGeometry.iMemRules := @LimitGeometry.iMemRules
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
def ζ (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def z2A : ℝ := R.n * W.κ
def contEqFderiv (𝔭 : valSr) (z x : W.X) : ℝ := W.limTop 𝔭 z (W.ν 𝔭 x) - matA x z
def RampProfiles (𝔭 : valSr) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.contEqFderiv 𝔭 z x = 0
def RangeValSubringCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) → W.RampProfiles 𝔭 (Set.range (W.K Z))
def MatIsSymmCases (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) a, α ≠ γ → R.LocMeasureCond_2 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.finInf • Z γ)) a) = W.ν 𝔭 (W.K Z a)
def DepLamCond (𝔭 : valSr) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLogCond (z α)) ∧ ∀ α < r, W.MatIsSymmCases 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def ValH (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.RangeValSubringCond (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.RampProfiles (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.MatIsSymmCases (.fin P) 𝔖 w w'
structure CharZeroInj where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (valSr.fin (u a)).SrLam R
  disjointSpan : Pairwise fun a a' => (valSr.fin (u a)).LinearIndependentCond_2 R (.fin (u a'))
  squarefreePull : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hValBd : ∀ a, (valSr.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def CharZeroInj.mvP4 {W : LimitGeometry R} (τ : W.CharZeroInj) (x : W.X) : ℝ :=
  ∑ a, (valSr.fin (τ.u a)).depth R * W.limTop _ x (τ.pt a)
noncomputable def CharZeroInj.bound {W : LimitGeometry R} (τ : W.CharZeroInj) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end LimitGeometry
structure DistGtValSubringFilterDepth (R : UFTopUnif) (a b c : ℕ → ℕ) extends LimitGeometry R where
  distGt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → smVarieties) z (α γ : σ) w (𝔭 : valSr), α ≠ γ →
    R.LocMeasureCond_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SrLam R →
    SubMem (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePt, R.MesUnif (𝔭.natDeg (Z α) (Z γ)) lowOnePt) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.natDeg (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (K Z w) ^ 2 - (eNNRealLeMetric R.n κ (fun j => w (α, j)) - eNNRealLeMetric R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toLimitGeometry.limTop 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toLimitGeometry.ValH 𝔖 P
  hMvPolyLeBound : ∀ (τ : toLimitGeometry.CharZeroInj) x, -D x + τ.mvP4 x ≤ τ.bound * idealEqLog x
  S : X → X → X → ℝ
  distBd116 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  tendstoGtMvPoly : (ℕ → ℕ) → X → X → ℝ
  infLog : X → X → ℝ
  valuationSubringEq_4 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (valSr.fin u).SrLam R →
    (valSr.fin v').depth R = 0 → R.FilterExp2 (coeffEqSupp v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    tendstoGtMvPoly v y z = (valSr.fin u).depth R * toLimitGeometry.limTop _ y (ν (.fin u) ((r : ℝ≥0) • z))
  valueEqZero_252 : ∀ v y z, (valSr.fin v).depth R = 0 → R.FilterExp2 (coeffEqSupp v) → tendstoGtMvPoly v y z = 0
  valuationSubringEq_3 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (valSr.inf u).SrLam R →
    R.logLeRk2 (fun i => Real.log (c i / a i)) = ξ * (valSr.inf u).depth R →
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
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toLimitGeometry.ζ 1 (Z 0)) (toLimitGeometry.ζ 1 (Z 0 + Z 1)) (toLimitGeometry.ζ 1 (Z 1)) ^ 2))
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
structure Datum (R : UFTopUnif) where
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
instance fieldProjection68977Aux2Part0 : fieldProjectionType68977 @Datum.finiteIndexAux_40 := @Datum.finiteIndexAux_40
instance fieldProjection68977Aux2Part1 : fieldProjectionType68977 @Datum.fι := @Datum.fι
instance fieldProjection68977Aux2Part2 : fieldProjectionType68977 @Datum.hHasFDerivAtEq_2 := @Datum.hHasFDerivAtEq_2
noncomputable def smFunc (d : Datum R) (x : W.X) : ℝ :=
  ∑ k, d.t k * matA x (W.K (fun α : {α // d.detCol α = k} => d.Z α) fun p => top R.n 1 p.2)
end DistGtValSubringFilterDepth
noncomputable def inlEqOne (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def depthAux_6 (n r : ℕ) : ℝ := 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)
end APF.Ultralimits
end
/- P.M63356 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
theorem topEqMul_2 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem topEqMul {n : ℕ} (κ : ℝ) (t : ℝ≥0) : eNNRealLeMetric n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [eNNRealLeMetric]
  | succ m => simpa [eNNRealLeMetric, mul_assoc] using topEqMul_2 m.succ_pos t fun j => (j + 1) * κ
theorem subMemEqZero2 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : subMemL a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem subMembershipLeT (n : ℕ) (t : ℝ≥0) (l : ℕ) : subMemL (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [subMemL]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using topEqMul_2 hn t fun _ => 1
theorem addEqTop (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem subMembershipAddLeAdd (n i : ℕ) : SubMem (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, subMemL (wt n (i + 1)) l ≤ subMemL (wt n i) l + 1 := fun l => by
    rw [addEqTop, subMemE]
    exact add_le_add le_rfl (subMembershipLeT n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [addEqTop, subMemE]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := subMemE3 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [subMemEqZero2 _ h]
      exact zero_le
theorem sumEqMin {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * cardEqT σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, cardEqT, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem rangeEqAdd_8 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem topLePow_2 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := rangeEqAdd_8 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
def FamA {σ : Type} [Fintype σ] (R : UFTopUnif) (Z : σ → smVarieties) : Prop := (∀ α, ∃ z, R.MesUnif (Z α) z) ∧ R.MeasureUniformOnCond_2 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → smVarieties}
theorem FamA.famAux_2 {z} (h : R.LocMeasureCond_2 Z z) : FamA R Z := ⟨fun α => ⟨_, h.addGtLog α⟩, h.cardCompTendsto⟩
theorem FamA.detLog (h : FamA R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem FamA.comp (h : FamA R Z) (e : τ ↪ σ) : FamA R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.detLog e⟩
theorem FamA.mvPDvdEval [DecidableEq σ] (h : FamA R Z) {α γ : σ} (hNeA : α ≠ γ) {β χ : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.MesUnif (β • Z α + χ • Z γ) z) :
    FamA R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.mvPDvdEval h.detLog hNeA hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem valEqZero4 (g : ProjVarsAux) : g • (0 : W.X) = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.projectiveVarieties_8, MetricCone.zero_smul', MetricCone.zero_smul']
theorem distEq_85 (g : ProjVarsAux) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.distEqSm, MetricCone.distEqSm, W.mat11, W.mat11, W.mat11]
theorem valueEqZero_197 (h : FamA R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.combEqZero]
theorem addEq_24 (h : FamA R Z) (a b) : W.K Z (a + b) = (APF.Ultralimits.MetricCone.box (W.K Z a) (W.K Z b)) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.add7]
theorem combEqFamEq (h : FamA R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.spanEq]
theorem matrixEqMin (h : FamA R Z) (a b) : matA (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.matE95, sumEqMin]
theorem distEqMin (h : FamA R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  rw [← hc, c.distEqSum, sumEqMin]
theorem continuousAux_12 (h : FamA R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  exact hc ▸ c.continuousComb
theorem toEmbeddingAbsurdGt (h : FamA R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.locLamGt Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem embeddingSubtypeEq {Z' : σ → smVarieties} (h : FamA R Z) (h' : FamA R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra hNeA
    exact hp ⟨⟨p.1, p.2, hNeA⟩, rfl⟩
  rw [W.locLamGt Z i a h.1 h.2 off, W.locLamGt Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem iteEqRightIteEqLeftGt [DecidableEq σ] (h : FamA R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.locLamGt Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem finCasesConvLhsGt {X Y : smVarieties} (h : FamA R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    (APF.Ultralimits.MetricCone.box (W.K (fun _ : Unit => X) (fun p => a (0, p.2))) (W.K (fun _ : Unit => Y) fun p => a (1, p.2))) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.addEq_24 h, W.iteEqRightIteEqLeftGt h 0 fun j => a (0, j), W.iteEqRightIteEqLeftGt h 1 fun j => a (1, j)]
  rfl
theorem famFamEq {X z} (h : R.MesUnif X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.combEqFamEq (FamA.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem matrixEq_218 (h : FamA R Z) (a) (α : σ) : matA (W.K Z a) (W.ζ 1 (Z α)) = eNNRealLeMetric R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.iteEqRightIteEqLeftGt h α (top R.n 1), W.matrixEqMin h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := topEqMul_2 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem mulEq_122 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : idealEqLog (W.ζ t X) = t * √W.z2A := by
  have one : idealEqLog (W.ζ 1 X) ^ 2 = W.z2A := by
    rw [MetricCone.powEqRk]
    exact (W.matrixEq_218 (FamA.famAux_2 h) _ ()).trans ((topEqMul _ _).trans (one_mul _))
  rw [W.famFamEq h, MetricCone.val3, ← one, Real.sqrt_sq dist_nonneg]
theorem addBound_47 (x y : W.X) : W.D (APF.Ultralimits.MetricCone.box x y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem depEqOne : W.D 0 = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul2, NNReal.coe_zero, zero_mul]
theorem sumBound_48 {z : σ → ℕ → ℝ} (h : ∀ α, R.MesUnif (Z α) (z α)) (hi : R.MeasureUniformOnCond_2 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := by
  classical
  have hZImpl : FamA R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, eNNRealLeMetric R.n W.κ (fun j => a (α, j)) * R.logLeRk2 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.valueEqZero_197 hZImpl)).trans W.depEqOne).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.addEq_24 hZImpl, W.iteEqRightIteEqLeftGt hZImpl α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.addBound_47 _ _).trans (add_le_add (W.mulBoundAux_50 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem fderivE {Z' : σ → smVarieties} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.SameLaw Z Z') :
    ∃ g : ProjVarsAux, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.MesUnif (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := UFTopUnif.existsProjectiveVarietiesReal l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.impSmulGt _ g a hf]
  exact W.impLocEq _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (ResGeo.Loc.prodSubms fun α => l' α i).comp (f γ i)) fun γ => UFTopUnif.RealCond_2.comp hg (f γ)
end LimitGeometry
end APF.Ultralimits
end
/- P.M64188 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R)
private theorem depthNonneg_3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) : 0 ≤ 𝔭.depth R := hWeightedHomogComponent.2.1.filterGtLog.2
theorem valueNonneg_101 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (z x : W.X) : 0 ≤ W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, MetricCone.matE]
  exact sub_nonneg.2 (W.matrixBound_9 𝔭 z x hWeightedHomogComponent)
theorem subgroupEquivMatrixEqEq {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (g : ProjVarsAux) (z x : W.X) : W.contEqFderiv 𝔭 (g • z) (g • x) = W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.subgroupEquiv_5 𝔭 g x hWeightedHomogComponent, W.subgroupEquiv_6 𝔭 g z _ hWeightedHomogComponent, W.mat11]
private theorem valueEqZero_242 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (p) : W.limTop 𝔭 0 p = 0 := by
  rw [← MetricCone.zero_smul' (0 : W.X), W.natAbsEqMul 𝔭 0 0 p hWeightedHomogComponent, NNReal.coe_zero, zero_mul]
theorem lamLeDist {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x : W.X) (p q) : W.limTop 𝔭 x p - W.limTop 𝔭 x q ≤ idealEqLog x * dist p q := by
  simpa only [W.valueEqZero_242 hWeightedHomogComponent, sub_zero] using W.subLeDist_3 𝔭 x 0 p q hWeightedHomogComponent
theorem subLeDist_12 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x y : W.X) (p) :
    W.limTop 𝔭 x p - W.limTop 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.valueEqZero_54 𝔭 _ hWeightedHomogComponent, sub_zero] using W.subLeDist_3 𝔭 x y p (W.ν 𝔭 0) hWeightedHomogComponent
theorem contGt3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) : Continuous fun q : W.X × W.B 𝔭 => W.limTop 𝔭 q.1 q.2 := by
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
private theorem mulBoundAux_256 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x z : W.X) : W.limTop 𝔭 x (W.ν 𝔭 z) ≤ idealEqLog x * idealEqLog z := by
  simpa only [W.valueEqZero_54 𝔭 x hWeightedHomogComponent, sub_zero, W.hDistEq_3 𝔭 z hWeightedHomogComponent] using W.lamLeDist hWeightedHomogComponent x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem powEq_77 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (t : ℝ≥0) (x : W.X) : W.limTop 𝔭 x (W.ν 𝔭 (t • x)) = t * idealEqLog x ^ 2 := by
  refine le_antisymm ((W.mulBoundAux_256 hWeightedHomogComponent x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.matrixBound_9 𝔭 x _ hWeightedHomogComponent))
  · rw [MetricCone.val3]
    ring
  · rw [MetricCone.matrixEq_90, MetricCone.powEqRk]
theorem distLeAntisymmEq {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {x z : W.X} (hn : idealEqLog x = idealEqLog z)
    (h : idealEqLog z ^ 2 ≤ W.limTop 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.hDistBound_4 𝔭 x (W.ν 𝔭 z) hWeightedHomogComponent
  rw [W.hDistEq_3 𝔭 z hWeightedHomogComponent, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem distLeMul8 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.contEqFderiv 𝔭 z (t • x) - ς ^ 2 * (t * idealEqLog z ^ 2 / 2) ≤ W.limTop 𝔭 x (W.ν 𝔭 (t • x)) +
      W.limTop 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.limTop 𝔭 (APF.Ultralimits.MetricCone.box x (ς • z)) (W.ν 𝔭 (t • x)) := by
  have upper := W.mulBoundAux_256 hWeightedHomogComponent (APF.Ultralimits.MetricCone.box x (ς • z)) (t • x)
  have box : idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) ^ 2 = idealEqLog x ^ 2 + ς ^ 2 * idealEqLog z ^ 2 + 2 * (ς * matA x z) := by
    rw [MetricCone.powEqRk, MetricCone.hMatrixEq, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90,
      mul_pow]
  have mean : idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) * idealEqLog x ≤ idealEqLog x ^ 2 + ς * matA x z + ς ^ 2 * idealEqLog z ^ 2 / 2 := by
    nlinarith [sq_nonneg (idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) - idealEqLog x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [MetricCone.val3] at upper
  rw [W.powEq_77 hWeightedHomogComponent, W.natAbsEqMul 𝔭 ς z _ hWeightedHomogComponent, contEqFderiv, MetricCone.mat9]
  linarith
theorem depthLeD {ι : Type} [Fintype ι] (𝔭 : ι → valSr) (hWeightedHomogComponent : ∀ a, (𝔭 a).SrLam R)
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
theorem boundSubsingleton {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (APF.Ultralimits.MetricCone.box x (t • z)) = W.D x + W.D (t • z)) : W.RampProfiles 𝔭 S := by
  intro x hx z hz
  have bound := W.depthLeD (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogComponent) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.valueNonneg_101 hWeightedHomogComponent z x)
private theorem combEqMid {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {S : Set W.X} (h : W.RampProfiles 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : CombAddEqMatrixCombData W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = CAT0.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (APF.Ultralimits.MetricCone.box (c.comb a) (c.comb b)) := by
    rw [c.spanEq, c.add7]
  rw [eq]
  exact W.midEq_14 hWeightedHomogComponent h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem distLeE_3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.RampProfiles 𝔭 S ∧ W.RampProfiles 𝔭 S' ∧
      (∀ l, idealEqLog (y l) ≤ N) ∧ Pairwise (fun l l' => matA (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ) (c' : CombAddEqMatrixCombData W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x (y l))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x' (y l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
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
theorem distBound_112 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x' x'' ω : W.X) (h : matA x' ω ≤ matA x'' ω) :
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
/- P.M21092 -/
section
open Filter Topology
open scoped NNReal BigOperators
namespace APF.Ultralimits
theorem UFTopUnif.LocMeasureCond_2.monoOfForall {R : UFTopUnif} {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {α γ : σ}
    (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.MesUnif (Z α + u • Z γ) (z α) := by
  refine (UFTopUnif.addGt_9 (h.addGtLog α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.measureGtMono α _ fun _ => hNeA.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine UFTopUnif.FilterRealCond.mono' (h.addGtLog γ).finEqRk (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' hJA, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi
namespace LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R) {𝔭 : valSr} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → smVarieties}
def HZCond (𝔭 : valSr) (x z : W.X) : Prop := ∀ p, W.limTop 𝔭 x p + W.limTop 𝔭 z p ≤ W.limTop 𝔭 (APF.Ultralimits.MetricCone.box x z) p
theorem powBoundAux_572 (hWeightedHomogComponent : 𝔭.SrLam R) {x z : W.X} {ς : ℝ≥0} (renaming10 : 0 < ς) (h : W.HZCond 𝔭 x (ς • z)) :
    W.contEqFderiv 𝔭 z x ≤ ς * (idealEqLog z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.powEq_77 hWeightedHomogComponent 1 x
  have evalBd := W.lamLeDist hWeightedHomogComponent (APF.Ultralimits.MetricCone.box x (ς • z)) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := MetricCone.hMatrixEq x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.valueEqZero_54 _ _ hWeightedHomogComponent, W.hDistEq_3 _ _ hWeightedHomogComponent] at evalBd
  rw [← MetricCone.powEqRk, ← MetricCone.powEqRk, ← MetricCone.powEqRk, MetricCone.val3, MetricCone.matrixEq_90] at norm
  rw [W.natAbsEqMul _ _ _ _ hWeightedHomogComponent, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 renaming10)
  rw [contEqFderiv]
  nlinarith [sq_nonneg (idealEqLog (APF.Ultralimits.MetricCone.box x (ς • z)) - idealEqLog x)]
theorem continuousContinuousId (hWeightedHomogComponent : 𝔭.SrLam R) (hZImpl : FamA R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.HZCond 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.HZCond 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have limTop : Continuous fun x => W.limTop 𝔭 x p := (W.contGt3 hWeightedHomogComponent).comp (continuous_id.prodMk continuous_const)
  have fst := (W.continuousAux_12 hZImpl).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.continuousAux_12 hZImpl).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (s := T ×ˢ T) (fun ⦃c⦄ hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((limTop.comp fst).add (limTop.comp snd)) (limTop.comp (MetricCone.contGt.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))
theorem rangeAux_36 (hWeightedHomogComponent : 𝔭.SrLam R) (hZImpl : FamA R Z) (h : ∀ a b, W.HZCond 𝔭 (W.K Z a) (W.K Z b)) :
    W.RampProfiles 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.valueNonneg_101 hWeightedHomogComponent _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (idealEqLog (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς renaming10 => W.powBoundAux_572 hWeightedHomogComponent renaming10 ?_)
  rw [← W.combEqFamEq hZImpl]
  exact h _ _
theorem rangeAux_61 (hWeightedHomogComponent : 𝔭.SrLam R) {g : ProjVarsAux} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.RampProfiles 𝔭 (Set.range (W.K Z))) : W.RampProfiles 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.subgroupEquivMatrixEqEq hWeightedHomogComponent]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
theorem rangeAux_37 (hZImpl : FamA R Z) (e : τ ≃ σ) (h : W.RampProfiles 𝔭 (Set.range (W.K Z))) :
    W.RampProfiles 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.toEmbeddingAbsurdGt hZImpl e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)
theorem rangeAux_48 (hWeightedHomogComponent : 𝔭.SrLam R) {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z)
    (h : W.RampProfiles 𝔭 (Set.range (W.K Z))) : W.RampProfiles 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  exact W.rangeAux_61 hWeightedHomogComponent (hg (fun α _ v => v α) fun α => ⟨_, hZImpl.addGtLog α⟩) h
theorem famAux_22 {Z : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : FamA R ![Z 0 + Z 1, Z 0] := by
  have size : R.MesUnif (Z 0 + (1 : unifOnA) • Z 1) (z 0) := hZImpl.monoOfForall zero_ne_one (by simpa using hz)
  have mvPDvdEval := (FamA.famAux_2 hZImpl).mvPDvdEval (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (UFTopUnif.cGt 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert mvPDvdEval.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]
theorem rangeAux_46 (hWeightedHomogComponent : 𝔭.SrLam R) {Z Z' : Fin 2 → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.RampProfiles 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.RampProfiles 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  have form : ∀ Y : Fin 2 → smVarieties, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (famAux_22 hZImpl hz).1)
  rw [form, form] at move
  exact W.rangeAux_61 hWeightedHomogComponent move h
section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : unifOnA}
def UpdateCond_3 (𝔭 : valSr) (u : unifOnA) (Z : σ → smVarieties) (α γ : σ) : Prop :=
  ∀ a, SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)
theorem FamA.famUpdate (hZImpl : FamA R Z) (hNeA : α ≠ γ) (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y) :
    FamA R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using hZImpl.mvPDvdEval hNeA (β := 1) (χ := u) (UFTopUnif.cGt 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)
omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamA R Z) (hZ' : FamA R Z') (a) : idealEqLog (W.K Z' a) = idealEqLog (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricCone.powEqRk, MetricCone.powEqRk, W.matrixEqMin hZImpl, W.matrixEqMin hZ']
theorem updateCond_3 (hWeightedHomogComponent : 𝔭.SrLam R) (hZImpl : FamA R Z) (hNeA : α ≠ γ) (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | SubMem (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.UpdateCond_3 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.hDistBound 𝔭 x y hWeightedHomogComponent).continuous
  exact closure_minimal (s := T) (fun ⦃a⦄ ha => h a ha)
    (isClosed_eq (ν.comp (W.continuousAux_12 (hZImpl.famUpdate hNeA hs))) (ν.comp (W.continuousAux_12 hZImpl))) (hT ha)
theorem updateCond (hZImpl : FamA R Z) (e : τ ≃ σ) {α γ : τ} (hNeA : α ≠ γ)
    (hs : ∃ y, R.MesUnif (Z (e α) + u • Z (e γ)) y) (h : W.UpdateCond_3 𝔭 u Z (e α) (e γ)) :
    W.UpdateCond_3 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.toEmbeddingAbsurdGt hZImpl e, ← W.toEmbeddingAbsurdGt (hZImpl.famUpdate (e.injective.ne hNeA) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step
theorem updateCond_2 (hWeightedHomogComponent : 𝔭.SrLam R) {z} (hZImpl : R.LocMeasureCond_2 Z z) (hZ' : R.LocMeasureCond_2 Z' z) (hNeA : α ≠ γ)
    (hs : ∃ y, R.MesUnif (Z α + u • Z γ) y) (h : W.UpdateCond_3 𝔭 u Z α γ) : W.UpdateCond_3 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.fderivE hZImpl.1 hZ'.1 (hZImpl.monoNonneg hZ')
  have form : ∀ Y : σ → smVarieties, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((FamA.famAux_2 hZImpl).famUpdate hNeA hs).1) a
  have statement_eq_proof_type : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, hZImpl.addGtLog δ⟩) a
  rw [form, form] at move
  rw [← move, ← statement_eq_proof_type, W.subgroupEquiv_5 _ _ _ hWeightedHomogComponent, W.subgroupEquiv_5 _ _ _ hWeightedHomogComponent, h a ha]
end Step
theorem powBoundAux_276 (hWeightedHomogComponent : 𝔭.SrLam R) {z₀ logDetEqMax x₀ xs c : W.X} {e : ℝ} (hn : idealEqLog logDetEqMax = idealEqLog z₀) (hx : idealEqLog x₀ ≤ idealEqLog z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs logDetEqMax ≤ e) (hc : dist z₀ c ≤ e) (hcnAux : idealEqLog c ≤ idealEqLog z₀)
    (h : idealEqLog x₀ ^ 2 - dist c x₀ * idealEqLog x₀ ≤ W.limTop 𝔭 xs (W.ν 𝔭 c)) :
    idealEqLog z₀ ^ 2 - 6 * e * idealEqLog z₀ ≤ W.limTop 𝔭 logDetEqMax (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ idealEqLog z₀ := dist_nonneg
  have low : idealEqLog z₀ - e ≤ idealEqLog x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have opTgt : dist c x₀ * idealEqLog x₀ ≤ 2 * e * idealEqLog z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have hHZ_2 := W.subLeDist_12 hWeightedHomogComponent xs logDetEqMax (W.ν 𝔭 c)
  have point := W.lamLeDist hWeightedHomogComponent logDetEqMax (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.hDistEq_3 _ _ hWeightedHomogComponent] at hHZ_2
  rw [hn] at point
  have e₁ : dist xs logDetEqMax * idealEqLog c ≤ e * idealEqLog z₀ := mul_le_mul hs hcnAux dist_nonneg he
  have e₂ : idealEqLog z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ idealEqLog z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.hDistBound 𝔭 c z₀ hWeightedHomogComponent).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (idealEqLog x₀ - idealEqLog z₀), mul_le_mul_of_nonneg_left low hz]
end LimitGeometry
end APF.Ultralimits
end
/- P.M01521 -/
section
open Filter Topology
namespace APF.Ultralimits
namespace UFTopUnif
variable {R : UFTopUnif} {Q Q' : (ℕ → ℕ) → Prop}
def FilterH (R : UFTopUnif) (Q : (ℕ → ℕ) → Prop) : Prop :=
  ∃ A ∈ R.algMapGt, ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), (i, P i) ∈ A) → Q P
namespace FilterH
theorem mono (h : R.FilterH Q) (imp : ∀ P, Q P → Q' P) : R.FilterH Q' :=
  h.imp fun _ hA => ⟨hA.1, fun P hP => imp P (hA.2 P hP)⟩
theorem depGt (h : R.FilterH Q) (h' : R.FilterH Q') : R.FilterH fun P => Q P ∧ Q' P := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨A', hA', h'⟩ := h'
  exact ⟨A ∩ A', inter_mem hA hA', fun P hP => ⟨h P (hP.mono fun _ => And.left), h' P (hP.mono fun _ => And.right)⟩⟩
theorem filterH (h : ∀ P, Q P) : R.FilterH Q := ⟨Set.univ, univ_mem, fun P _ => h P⟩
theorem instMaxAux {p : Prop} (h : p → R.FilterH Q) : R.FilterH fun P => p → Q P := by
  by_cases hp : p
  · exact (h hp).mono fun _ hQ _ => hQ
  · exact filterH fun _ hp' => absurd hp' hp
theorem all {ι : Type*} [Countable ι] {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t, R.FilterH (Q t)) :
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
theorem tailGt {ι : Type*} {s : Set ι} (hs : s.Countable) {Q : ι → (ℕ → ℕ) → Prop} (h : ∀ t ∈ s, R.FilterH (Q t)) :
    R.FilterH fun P => ∀ t ∈ s, Q t P :=
  have := hs.to_subtype
  (all fun t : s => h t t.2).mono fun _ hP t ht => hP ⟨t, ht⟩
theorem jLeRk (h : R.FilterH Q) : ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) → Q P := by
  obtain ⟨A, hA, hQ⟩ := h
  obtain ⟨𝒢, subA, algMapGt, sub⟩ := R.filterMembership_3 (fun _ => A) fun _ => hA
  refine ⟨𝒢, subA, algMapGt, fun P hP => hQ P ?_⟩
  filter_upwards [hP, sub 0] with i hi hm using hm _ hi
end FilterH
theorem primesEq {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) : R.FilterH fun P =>
    ∃ ℓ : ℕ → Nat.Primes, ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i ∧ q (i, ℓ i) := by
  refine ⟨_, (R.filterPrimesIffPrime.1 h).and R.aMembershipEventuallyMem, fun P hP => ?_⟩
  have pick : ∀ i, ∃ ℓ : Nat.Primes, (P i).Prime → P i = ℓ := fun i =>
    if hp : (P i).Prime then ⟨⟨P i, hp⟩, fun _ => rfl⟩ else ⟨⟨2, Nat.prime_two⟩, fun h => absurd h hp⟩
  choose ℓ hℓ using pick
  refine ⟨ℓ, ?_⟩
  filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  have prime : (P i).Prime := (R.prLePow hi.2 hJA).1
  exact ⟨hℓ i prime, (Subtype.ext (hℓ i prime) : ⟨P i, prime⟩ = ℓ i) ▸ hi.1 prime⟩
theorem filterCondGtFilter : R.FilterH fun P => ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i := ⟨_, R.aMembershipEventuallyMem, fun _ h => h⟩
theorem finAux_4 {P : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : (valSr.fin P).SrLam R := by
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
theorem filterCondGtFin : R.FilterH fun P => (valSr.fin P).SrLam R := filterCondGtFilter.mono fun _ => finAux_4
end UFTopUnif
end APF.Ultralimits
end
/- P.M29879 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
open UFTopUnif Function
variable {R : UFTopUnif} {σ : Type}
theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) (u : unifOnA)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, mul127, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)
def mvPDvdEval [DecidableEq σ] (α γ : σ) (u : unifOnA) (Z : σ → smVarieties) : σ → smVarieties := update Z α (Z α + u • Z γ)
section ValFilter
variable [DecidableEq σ] {α β γ : σ}
theorem zEq_43 (hNeA : α ≠ γ) (u : unifOnA) (Z : σ → smVarieties) : mvPDvdEval α γ u (mvPDvdEval α γ (-u) Z) = Z := by
  simp [mvPDvdEval, hNeA.symm]
theorem mulEq_710 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) (u v : unifOnA) (Z : σ → smVarieties) :
    mvPDvdEval α β (-u) (mvPDvdEval β γ (-v) (mvPDvdEval α β u (mvPDvdEval β γ v Z))) = mvPDvdEval α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, mvPDvdEval, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, mvPDvdEval, update_self, update_of_ne hαβ.symm, update_of_ne hNeAux_8.symm, update_of_ne hαγ.symm]
      module
    · simp only [mvPDvdEval, update_of_ne hα, update_of_ne hβ]
variable [Fintype σ]
theorem updateAux {Z : σ → smVarieties} {s} (h : R.LocMeasureCond_2 Z s) (hNeA : α ≠ γ) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s := by
  refine (updateGt_3 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hNeA.symm)) ⟨1, ?_⟩).1
  refine belowAux_2 (h.addGtLog γ).finEqRk u ?_
  filter_upwards [hu, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  linarith
variable (W : LimitGeometry R) (𝔭 : valSr) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)
def DifferentiableIcc (α γ : σ) (u : unifOnA) : Prop := ∀ Z : σ → smVarieties, R.LocMeasureCond_2 Z s →
  R.LocMeasureCond_2 (mvPDvdEval α γ u Z) s ∧ W.ν 𝔭 (W.K (mvPDvdEval α γ u Z) a) = W.ν 𝔭 (W.K Z a)
variable {W 𝔭 s a}
theorem DifferentiableIcc.dualAux_20 (hαβ : α ≠ β) (hNeAux_8 : β ≠ γ) (hαγ : α ≠ γ) {u v : unifOnA} (hu : DifferentiableIcc W 𝔭 s a α β u)
    (hu' : DifferentiableIcc W 𝔭 s a α β (-u)) (hvAux : DifferentiableIcc W 𝔭 s a β γ v) (hv' : DifferentiableIcc W 𝔭 s a β γ (-v)) :
    DifferentiableIcc W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hvAux Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← mulEq_710 hαβ hNeAux_8 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩
theorem finInf_3 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNeA : α ≠ γ) (hE : W.MatIsSymmCases 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : SubMem (fun j => a (α, j)) fun j => a (γ, j)) :
    DifferentiableIcc W 𝔭 s a α γ 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a α γ (-𝔭.finInf) := by
  have habs : ∀ i, |(𝔭.finInf i : ℝ)| = 𝔭.finInf i := fun i => abs_of_nonneg (by exact_mod_cast finInfNonneg 𝔭 i)
  have step : ∀ Z, R.LocMeasureCond_2 Z s → W.ν 𝔭 (W.K (mvPDvdEval α γ 𝔭.finInf Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hNeA h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨updateAux h hNeA (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.LocMeasureCond_2 (mvPDvdEval α γ (-𝔭.finInf) Z) s :=
    updateAux h hNeA (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', zEq_43 hNeA]⟩
theorem finInf_2 {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ DifferentiableIcc W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ DifferentiableIcc W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact subMembershipAddLeAdd _ _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualAux_20 h₁ h₂ h₃ p' q q', p'.dualAux_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
end ValFilter
theorem finInfLeExp {W : LimitGeometry R} {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendstoFilter.eventually_ge_atTop 1] with i h₁ h₂ hJA
    have h0 : (0 : ℝ) ≤ 𝔭.finInf i := by exact_mod_cast finInfNonneg 𝔭 i
    have h₃ : 𝔭.finInf i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJA
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁
end APF.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
end
/- P.M07581 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace LimitGeometry
open UFTopUnif MeasureRealNonnegMeasureRealMonoTheory L2
variable {R : UFTopUnif} (W : LimitGeometry R)
private theorem exetaleChart {σ : Type} [Fintype σ] {Z : σ → smVarieties} (h : FamA R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddEqMatrixCombData W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.combEq_2 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.combEq fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩
theorem distLeE_2 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → smVarieties) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), FamA R Z ∧ FamA R Z' ∧ W.RampProfiles 𝔭 (Set.range (W.K Z)) ∧
      W.RampProfiles 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, idealEqLog (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => matA (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.distLeE_3 hWeightedHomogComponent x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hZImpl, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exetaleChart hZImpl a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exetaleChart hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.addEq_24 hZImpl, W.addEq_24 hZ', ← hb] at this
private def ofDiscreteAux (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2
private theorem distLeMul_34 {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteAux R.n r)) (W.ζ r X) ≤ R.n * √W.z2A := by
  have hF := FamA.famAux_2 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2A; positivity)]
  simp only [ofDiscreteAux, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => topLePow_2 R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, z2A]
  linarith
private def finiteLevelIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1
private def elimAux_66 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0
private def elimAux_56 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux n r (α, p.2)) 0
private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2
private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1
private theorem sqrtBoundElim {𝔭 : valSr} {𝔖 r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    DifferentiableIcc W 𝔭 (sqrtBd z r m) (elimAux_56 R.n r m + elimAux_66 R.n r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 (a := elimAux_56 R.n r m + elimAux_66 R.n r l) hl (W.sqrtBoundMembership hl m) (finiteLevelIndex r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [finiteLevelIndex, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold finiteLevelIndex
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold finiteLevelIndex
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold finiteLevelIndex
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]
private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) (l l' : Fin m) :
    matA (W.K Z (elimAux_66 R.n r l)) (W.K Z (elimAux_66 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]
private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : FamA R Z) :
    W.K Z (elimAux_56 R.n r m) = W.K (Z ∘ .inl) (ofDiscreteAux R.n r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])
private theorem finInfEq {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteAux R.n r)) := by
  have exMatDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → smVarieties, R.LocMeasureCond_2 (Sum.elim ![Z, Y] V) (sqrtBd z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNum2 : ∀ {m : ℕ} (V : Fin m × Fin r → smVarieties),
      mvPDvdEval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := exMatDiagonal 1
    exact dualNum2 V ▸ (W.sqrtBoundElim hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (W.sqrtBoundElim hr hl 0 _ hV).1
  have hF := FamA.famAux_2 hV
  have hF' := FamA.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 R.n r (m + 1), elimAux_56 R.n r (m + 1), fun l => elimAux_66 R.n r l.succ,
    fun l => elimAux_66 R.n r l.succ, hF, hF', hc _ _ hV (W.sqrtBoundMembership hl _), hc _ _ hV' (W.sqrtBoundMembership hl _),
    W.elimEqInl_2 hF, by rw [W.elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, W.elimEqMin_2 hF, ite_eq_left rfl]
  · exact (W.elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(W.sqrtBoundElim hr hl l.succ _ hV).2, dist_self]
theorem distLeMul_54 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z)
    {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * R.n * √W.z2A := by
  obtain ⟨h', e⟩ := W.finInfEq hWeightedHomogComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogComponent).trans (W.distLeMul_34 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux R.n r)))]
private theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msA (hY i))] at this
private theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
theorem distLeMul_29 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValSubringCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties}
    (hZImpl : R.MesUnif Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * R.n * √W.z2A := by
  have small : R.BelowA ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine belowAux_2 hb _ ?_
    filter_upwards [finInfLeExp hl r le_rfl, IdxDiscrete.valuePos_18] with i h hJA
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJA.le
  have hZ' : R.MesUnif (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.famFamEq hZImpl, W.famFamEq hZ', Nat.cast_zero, MetricCone.zero_smul', MetricCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardAux_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCond_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardAux_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_54 hWeightedHomogComponent hc hr hl c₁
  have d₂ := W.distLeMul_54 hWeightedHomogComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
end LimitGeometry
end APF.Ultralimits
end
/- P.M61727 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UFTopUnif
variable {R : UFTopUnif} {τ : Type} [Fintype τ]
theorem belowAux_2 {Y : smVarieties} {N N' : ℕ → ℝ} (h : R.BelowA Y N) {u : unifOnA}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowA (u • Y) N' := by
  refine FilterRealCond.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)
theorem expGt_4 {Z : smVarieties} {V : τ → smVarieties} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.ProdRealCond Z V)
    (β : τ) : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, V β i ω)) ((prodMes.map (Z i)).prod (prodMes.map (V β i))) := by
  refine FilterRealCond.mono h (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, fun α => V α i ω)) ((prodMes.map (Z i)).prod (prodMes.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((msA (l i)).prodMk (msGt2 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msGt2 (l' · i))] at this
theorem addGtOneMul {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCond Z V) (u : unifOnA) (β : τ) (hb : R.BelowA (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.MesUnif (Z + u • V β) z ∧ R.ProdRealCond (Z + u • V β) V :=
  addGt_9 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩
theorem measureRealNonneg_2 {Z Z' : smVarieties} {z} (h : R.MesUnif Z z) (l : ∀ i, Loc (Z' i)) (e : R.RealCond_2 Z Z') :
    R.MesUnif Z' z :=
  LocMeasureCond_2.monoValueNonneg_2 h (fun _ => l) (monoValueNonneg_3 h.1 (fun _ => l) fun _ => e)
theorem realCond_2 (V : smVarieties) {Z Z' : smVarieties} (e : R.RealCond_2 Z Z') : R.RealCond_2 (V + Z) (V + Z') :=
  FilterRealCond.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)
theorem finCasesAux {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) : R.LocMeasureCond_2 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
theorem measureRealNonneg {Z : smVarieties} {z} {V : τ → smVarieties} (h : R.MesUnif Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ProdRealCond Z V) (β : τ) {v} (hvAux : R.MesUnif (V β) v) : R.LocMeasureCond_2 ![Z, V β] ![z, v] :=
  IdxDiscrete.optionFinCases_2 h hvAux (hi.comp (h.1 ()) l fun _ _ x => x β)
theorem finInfLeExp {u : unifOnA} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendstoFilter.eventually_ge_atTop 1]
      with i h₁ h₂ hJA
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJA
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁
theorem finInfNonneg (𝔭 : valSr) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valSr.finInf]
noncomputable abbrev zModGtSub (R : UFTopUnif) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)
theorem oneLePowLeCeilLe {i : ℕ} (hJA : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
theorem oneLePow_5 {i : ℕ} (hJA : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (oneLePowLeCeilLe hJA)
theorem expEqPow_3 {i : ℕ} (hJA : 1 ≤ R.J i) : Real.exp (zModGtSub R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (oneLePow_5 hJA))
theorem tendstoGtFilter_2 : Tendsto (fun i => zModGtSub R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diffExp : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendstoFilter (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ diffExp
  · filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
    exact div_nonneg (Real.log_nonneg (oneLePow_5 hJA)) (zero_le_one.trans hJA)
  · filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have hJ1 : 1 ≤ R.J i := one_le_two.trans hJA
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (oneLePow_5 hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num
theorem addGt_19 {z : ℕ → ℝ} (h : R.FilterLogCond z) (k : ℕ) : R.FilterLogCond fun i => z i + k * zModGtSub R i := by
  refine (tEq_2 ?_ h.valueNonneg_55.2 ?_).1
  · filter_upwards [h.1, tendstoFilter.eventually_ge_atTop 1] with i hi hJA
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (oneLePow_5 hJA))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendstoGtTop5.add (tendstoGtFilter_2.const_mul (k : ℝ))
variable {P : ℕ → ℕ}
theorem finAux_4 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : (valSr.fin P).SrLam R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 1] with i hi hJA using (R.prLePow hi hJA).1.two_le
  · filter_upwards [hP, tendstoFilter.eventually_ge_atTop 2] with i hi hJA
    have hexpAux : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((coeffEqSupp (valSr.fin P).u i : ℤ) : ℝ)| = P i := by simp [valSr.u]
      _ ≤ 2 * R.J i ^ 10 := (R.prLePow hi (one_le_two.trans     hJA)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact hJA.trans hexpAux
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num
theorem oneLeExp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) {z : ℕ → ℝ} (hz : R.FilterLogCond z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendstoFilter.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendstoFilter).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz hJA diffExp
  obtain ⟨hprime, -, hupAux, -⟩ := R.prLePow hi (one_le_two.trans hJA)
  have hpos : 0 < R.J i := two_pos.trans_le hJA
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact hupAux.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right diffExp (Real.log_nonneg (one_le_two.trans hJA)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz
def adjIdeal (Q : ℕ → ℕ) (X X₂ : smVarieties) : smVarieties := fun i ω => (X₂ i ω - X i ω) / Q i
theorem locAux_20 (Q : ℕ → ℕ) {X X₂ : smVarieties} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (adjIdeal Q X X₂ i) :=
  ((l i).evalEqZero (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)
theorem realCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealCond_2 X₂ (X + coeffEqSupp Q • adjIdeal Q X X₂) := by
  refine FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]
theorem belowAux_6 (Q : ℕ → ℕ) {X X₂ : smVarieties} {z} (h : R.MesUnif X z) (h₂ : R.MesUnif X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.BelowA (adjIdeal Q X X₂) N := by
  refine FilterRealCond.mono' (FilterRealCond.add h.finEqRk h₂.finEqRk) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(adjIdeal Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(adjIdeal Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]
end APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
end
/- P.M79394 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
open UFTopUnif LimitGeometry
variable {R : UFTopUnif} (W : LimitGeometry R) {σ : Type} [Fintype σ]
def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0
theorem topEq [DecidableEq σ] {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.iteEqRightIteEqLeftGt h α (top R.n t)
theorem rangeMembership_6 {Z : σ → smVarieties} (h : FamA R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, topEq W h t α⟩
theorem matrixEqZero_50 {Z : σ → smVarieties} (h : FamA R Z) {α γ : σ} (hNeA : α ≠ γ) (s t : ℝ≥0) :
    matA (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← topEq W h, ← topEq W h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, hNeA]
  · simp [only, hδ]
theorem topEq_23 {X Y : smVarieties} (h : FamA R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t Y)) := W.finCasesConvLhsGt h _
theorem updateEqAdd (X V : smVarieties) (β : unifOnA) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : unifOnA) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp
theorem famAux_17 {X V : smVarieties} (h : FamA R ![X, V]) {β : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MesUnif (V + β • X) z) : FamA R ![V + β • X, V] := by
  rw [← updateEqAdd]
  exact h.mvPDvdEval zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩
theorem addEq_574 {X V : smVarieties} (h : FamA R ![X, V]) {β : unifOnA} (hβ : R.FilterExp2 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.MesUnif (V + β • X) z) (t : ℝ≥0) :
    ((APF.Ultralimits.MetricCone.box (W.ζ t (V + β • X)) (W.ζ t V)) : W.X) = (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t V)) := by
  rw [← topEq_23 W h, ← topEq_23 W (famAux_17 h hβ h0 hs), ← updateEqAdd]
  exact W.updateEq_2 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (cGt 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl
theorem mulEq_847 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) (t : ℝ≥0) (z x : W.X) : W.contEqFderiv 𝔭 (t • z) x = t * W.contEqFderiv 𝔭 z x := by
  rw [contEqFderiv, contEqFderiv, W.natAbsEqMul _ _ _ _ hWeightedHomogComponent, MetricCone.matrixEq_90, mul_sub]
theorem distLePow_3 {𝔭 : valSr} (hWeightedHomogComponent : 𝔭.SrLam R) {x' x'' ω : W.X} (h : matA x' ω ≤ matA x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x' ω)) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box x'' ω)) ^ 2 ≤ 8 * δ * idealEqLog ω + 4 * δ ^ 2 + 8 * W.contEqFderiv 𝔭 ω x' := by
  refine (W.distBound_112 hWeightedHomogComponent x' x'' ω h).trans ?_
  gcongr
structure ValSubringLocLocXData (R : UFTopUnif) (𝔭 : valSr) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : smVarieties) (realAux_2 lowOnePt : ℕ → ℝ) (β : unifOnA) : Prop where
  realAux_15 : R.MesUnif X realAux_2
  xAux_7 : R.MesUnif L lowOnePt
  locA4 : ∀ i, Loc (Y i)
  exp : R.FilterExp2 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.RealCond_2 L (β • X + (𝔭.finInf ^ r) • Y)
  below : R.BelowA Y fun i => Real.exp (z r i) / R.J i
  facBd : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (realAux_2 i) ≤ Real.exp (z 0 i)
variable {𝔭 : valSr} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : smVarieties} {realAux_2 lowOnePt : ℕ → ℝ} {β : unifOnA}
theorem ValSubringLocLocXData.detLog (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.realAux_15.1 () i, d.xAux_7.1 () i, d.locA4 i]
theorem ValSubringLocLocXData.detLogBelow (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hV : R.MesUnif V (z 0))
    (hi : R.ProdRealCond V ![X, L, Y]) : R.MesUnif (V + β • X) (z 0) ∧ R.ProdRealCond (V + β • X) ![X, L, Y] := by
  refine addGtOneMul hV d.detLog hi β 0 (belowAux_2 d.realAux_15.finEqRk ?_)
  filter_upwards [d.facBd, IdxDiscrete.valuePos_18] with i hi hJA
  rw [le_div_iff₀ hJA]
  push_cast at hi
  linarith
theorem ValSubringLocLocXData.realCondFinInf (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (V : smVarieties) :
    R.RealCond_2 (V + L) (V + β • X + (𝔭.finInf ^ r) • Y) := by
  rw [add_assoc]
  exact realCond_2 V d.form
theorem ValSubringLocLocXData.sizeBound_5 (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0))
    (hi : R.ProdRealCond V ![X, L, Y]) : R.MesUnif (V + β • X + (𝔭.finInf ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  refine (addGtOneMul hW d.detLog hi' _ 2 (belowAux_2 d.below ?_)).1
  filter_upwards [finInfLeExp (finInfNonneg 𝔭) fun α hα => (hl.2 α hα).2, IdxDiscrete.valuePos_18] with i hi hJA
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi hJA.le
theorem ValSubringLocLocXData.polyE2 (d : ValSubringLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt β) (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖)
    (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0)) (hi : R.ProdRealCond V ![X, L, Y]) :
    dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ r X) (W.ζ r V))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ r L) (W.ζ r V))) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A + 8 * r * W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xAux_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MesUnif (V + (1 : unifOnA) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realCondFinInf V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have xMembership_2 : FamA R ![X, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 0 d.realAux_15))
  have fL : FamA R ![L, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 1 d.xAux_7))
  have h5 := W.distLeMul_29 hWeightedHomogComponent hc hl hW d.locA4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.finInf ^ r) • Y) = W.ζ r (V + (1 : unifOnA) • L) := by
    rw [one_smul]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realCondFinInf V).symm
  rw [e] at h5
  have p₁ : matA (W.ζ r (V + β • X)) (W.ζ r V) = 0 := matrixEqZero_50 W (famAux_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : matA (W.ζ r (V + (1 : unifOnA) • L)) (W.ζ r V) = 0 :=
    matrixEqZero_50 W (famAux_17 fL (cGt 1) h1 hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogComponent (p₁.trans p₂.symm).le h5
  rw [addEq_574 W xMembership_2 d.exp d.ne hW, addEq_574 W fL (β := 1) (cGt 1) h1 hVMemL, W.mulEq_122 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.hValuePos_7.le)
  rw [W.famFamEq hV r, mulEq_847 W hWeightedHomogComponent, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz
theorem addEq_218 (hWeightedHomogComponent : 𝔭.SrLam R) {V' : smVarieties} {v} (h : R.LocMeasureCond_2 ![V, X] ![v, realAux_2]) (h' : R.LocMeasureCond_2 ![V', X] ![v, realAux_2])
    (hs : R.MesUnif (V + β • X) v) (t : ℝ≥0) :
    W.contEqFderiv 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.contEqFderiv 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.fderivE h.1 h'.1 (h.monoNonneg h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.addGtLog 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.subgroupEquivMatrixEqEq hWeightedHomogComponent]
theorem distLeE_5 (hWeightedHomogComponent : 𝔭.SrLam R) (hc : W.RangeValSubringCond 𝔭 𝔖) (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt)
    (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvAux : R.FilterLogCond v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MesUnif V v → R.ProdRealCond V ![X, L, Y] →
      dist (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ t X) (W.ζ t V))) (W.ν 𝔭 (APF.Ultralimits.MetricCone.box (W.ζ t L) (W.ζ t V))) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogComponent _ _ e (t * √W.z2A) fun m => ?_
  obtain ⟨V, hV, hi, elimAux_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvAux
  have mvPBd4 : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => X) V) _ := elimAux_171 (fun _ _ x => x 0) _ hX
  have algMapA : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => L) V) _ := elimAux_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := FamA.famAux_2 mvPBd4
  have fL := FamA.famAux_2 algMapA
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), xMembership_2, fL,
    hc _ _ mvPBd4 (by rintro (_ | _) <;> assumption), hc _ _ algMapA (by rintro (_ | _) <;> assumption),
    topEq W xMembership_2 t _, topEq W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [topEq W xMembership_2, topEq W fL]
    rfl
  · rw [topEq W xMembership_2]
    exact (W.mulEq_122 (hV.addGtLog k) t).le
  · simp only [topEq W xMembership_2]
    exact matrixEqZero_50 W xMembership_2 (Sum.inr_injective.ne hk) t t
  · rw [W.addEq_24 xMembership_2, W.addEq_24 fL, topEq W xMembership_2, topEq W xMembership_2, topEq W fL, topEq W fL]
    exact h (V k) (hV.addGtLog k) (zeroGtCongr (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)
end APF.Ultralimits.ProbabilityTheoryMeasurableIdTheory
end
/- P.M51599 -/
section
open scoped BigOperators
namespace APF.ResGeo.ExpectConst
open Finset
variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
theorem updateEqEq (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  rw [← update4 (fun σ => g (σ v)) v]
  simp
variable {K : Type} {ν : ι → K} {π : ℝ}
open Classical in
theorem posCardLe_2 (hν : UnivFilterH ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ pos]
  exact hν c
theorem cardBdNonneg (hν : UnivFilterH ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by positivity).trans (posCardLe_2 hν (ν (Classical.arbitrary ι)))
open Classical in
theorem updateEqExpectLeLe (hν : UnivFilterH ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← update4 _ v]
  refine expect_le univ_nonempty fun σ _ => ?_
  simpa [Function.update_of_ne h] using posCardLe_2 hν (ν (σ w))
open Classical in
theorem injectiveLePow (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have point : ∀ σ : Fin k → ι, (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      (∑ p ∈ (univ : Finset (Fin k)).offDiag, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) / 2 := fun σ => by
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun _ _ => by positivity) zero_le_two
    · obtain ⟨v, w, hvw, ne⟩ := Function.not_injective_iff.1 h
      have sub : ({(v, w), (w, v)} : Finset (Fin k × Fin k)) ⊆ univ.offDiag := by
        simp [insert_subset_iff, ne, ne.symm]
      have := sum_le_sum_of_subset_of_nonneg (f := fun p => if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) sub
        fun _ _ _ => by positivity
      rw [sum_pair (by simp [ne]), ite_eq_left (by exact hvw), ite_eq_left (by exact hvw.symm)] at this
      linarith
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [← expect_div, expect_sum_comm]
  have mvPLeCard := sum_le_card_nsmul (univ : Finset (Fin k)).offDiag
    (fun p => 𝔼 σ : Fin k → ι, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) π
    fun p hp => updateEqExpectLeLe hν (mem_offDiag.1 hp).2.2.symm
  have card : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ k ^ 2 := by
    rw [offDiag_card, card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  rw [nsmul_eq_mul] at mvPLeCard
  have := mul_le_mul_of_nonneg_right card (cardBdNonneg hν)
  linarith
end APF.ResGeo.ExpectConst
end
/- P.M46824 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
namespace SubmodZModCond_19
variable {σ : Type} [Fintype σ] [DecidableEq σ]
def updateAux_8 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def zMod_72 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def zMod41 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def zMod_9 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (zMod41 α (0, c.2)), c.2)
theorem zModEqX_7 (α : σ) (x : σ → ℤ) : zMod41 α (zMod_72 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [zMod41, zMod_72]
  · simp [zMod41, zMod_72, hβ]
theorem updateEqZMod (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    zMod_72 α (updateAux_8 α f x) = zMod_9 α f (zMod_72 α x) := by
  refine Prod.ext ?_ ?_
  · show updateAux_8 α f x α = x α + f (zMod41 α (0, fun b => x b))
    rw [updateAux_8, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [zMod41, hi']
  · funext b
    show updateAux_8 α f x b = x b
    rw [updateAux_8, Function.update_of_ne b.2]
theorem haveIIsProbabilityMeasureLe (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    fderivEqAdd μ ν ≤ fderivEqAdd (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) := by
  haveI : IsProbabilityMeasure (μ.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (zMod_72 α)) :=
      isProbabilityMeasureAux_2 Measurable.of_discrete
  have h := ciSupLeApplyLe (μ.map (zMod_72 α)) (ν.map (zMod_72 α)) (zMod41 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : zMod41 α ∘ zMod_72 α = id := funext fun x => zModEqX_7 α x
  rwa [e, Measure.map_id, Measure.map_id] at h
theorem measureEq_38 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => mes4 (z β)).map (zMod_72 α) =
      (mes4 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)) := by
  have h := ArHeights6.mes18 (fun β => mes4 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => mes4 (z β)).map (fun x => x α) = mes4 (z α) :=
    (measurePreserving_eval (fun β => mes4 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => mes4 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => mes4 (z b) :=
    ArHeights6.mes11 (fun β => mes4 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h
theorem measureEqZero_3 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => mes4 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => mes4 (w b)) (ArHeights6.mesEqZero2 (w b))]
  simp
end SubmodZModCond_19
open SubmodZModCond_19
theorem inlInrAbsNonneg : SubmodDependsOnCond_2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := msGt2 h.1
  have inlInr : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (ResGeo.Loc.prodSubms h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hPowEqMatrix : castGtNeSec (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (castGtNeSec Z).map (updateAux_8 α f) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [updateAux_8]
    · simp [updateAux_8, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 hl
  haveI : IsProbabilityMeasure ((castGtNeSec Z).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) :=
    isProbabilityMeasureAux_2 Measurable.of_discrete
  rw [hPowEqMatrix]
  have h1 : fderivEqAdd ((castGtNeSec Z).map (updateAux_8 α f)) ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)) ≤ π :=
    (ciSupLeApplyLe _ _ _).trans h.2
  have h2 : fderivEqAdd ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f))
      (Measure.pi fun β => mes4 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (haveIIsProbabilityMeasureLe α _ _).trans ?_
    have e : ((Measure.pi fun β => mes4 (z β)).map (updateAux_8 α f)).map (zMod_72 α) =
        ((Measure.pi fun β => mes4 (z β)).map (zMod_72 α)).map (zMod_9 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (updateEqZMod α f hf)
    rw [e, measureEq_38]
    have hb : (Measure.pi fun b : {b // b ≠ α} => mes4 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measureEqZero_3 _
    have hs := prodLeReal (mes4 (z α)) (mes4 (z α))
        (Measure.pi fun b : {b // b ≠ α} => mes4 (z b))
      (fun w x => x + f (zMod41 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (zMod41 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [zMod41, (Real.exp_pos _).le]
          · simpa [zMod41, hβ] using hw' ⟨β, hβ⟩
        refine (mesLeExp2 (z α) (f (zMod41 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (addBd17 _ _ _).trans (add_le_add h1 h2)
end Arithmetic.E.inrE
end
end
/- P.M48256 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits
theorem addBound_33 (A B : MSS → Prop) : eventProb (fun ω => A ω ∨ B ω) ≤ eventProb A + eventProb B := by
  show prodMes.real {ω | A ω ∨ B ω} ≤ prodMes.real {ω | A ω} + prodMes.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)
theorem zModAddBound : NeZeroSubmodCond_4 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, ?_⟩
  refine (IdxDiscrete.mesSmLe (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩
theorem locZMod_2 : NeZeroSubmodCond_7 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.evalEqZero (ResGeo.Loc.prodSubms hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.locA g, (ResGeo.locE2 g hA).le.trans h.2⟩
theorem zModCongrF : NeZeroSubmodCond_8 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResGeo.cardEqSubtype Φ hs), ?_⟩
  refine (IdxDiscrete.mesSmLe fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hNeA => hcon ⟨α, hNeA⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZImpl ω)) β)
theorem polynomialZMod_2 : NeZeroSubmodCond_5 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeA hu
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (sm42 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42]
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  have H := zModCongrF q Z E p (sm42 Z α γ β χ) _ h (IdxDiscrete.surjPoly hNeA hu _) hZImpl
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => IdxDiscrete.poly8 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8]
    · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
  rw [hE]
  exact H
theorem hbExistsRightInv_2 : NeZeroSubmodCond_10 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeA hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZImpl : ∀ ω, IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (sm42 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IdxDiscrete.poly8, sm42, Function.update_apply, hNeA.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [IdxDiscrete.poly8, sm42, Function.update_apply, hδ]
  refine ⟨fun δ ω => IdxDiscrete.poly8 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    zModCongrF q (sm42 Z α γ β χ) E' p Z _ h (IdxDiscrete.surjPoly hNeA hIsUnitEqIsUnitIffExistsInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [IdxDiscrete.poly8, Function.update_apply, hNeA.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [IdxDiscrete.poly8, Function.update_apply, hδ]
theorem zModAddMonoidHom_3 : NeZeroSubmodCond_11 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zModCongrF q Z E p (Z ∘ e) Φ h hs fun ω => rfl
end Arithmetic.E.inrE
end
end
/- P.M22894 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
theorem submodCond_36 : SubmodCond_55 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩
theorem keyMemComplSingletonIff_2 (haddAux : SubmodDependsOnCond_2) : SubmodExpCond_3 := by
  intro σ _ _ Z z π h α γ hNeA χ
  have key := haddAux Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hNeA.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hvAux => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvAux γ) (abs_nonneg _))
  have e1 : sm42 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [sm42]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key
theorem arithmeticAux_260 : SubgroupEquivSubmodCond_2 := by
  intro σ g g' Z
  rfl
theorem arithmeticSubmodCond (h1 : SubmodCond_46) (h2 : SubmodSizedCond_3) (h3 : SubmodSubgroupEquivCond_9) (h4 : SubmodLocCond_6) (h5 : SubmodCond_30)
    (h6Aux : SubmodSizedCond_2)
    (h7 : SubmodDependsOnCond_2) (h8Aux : SubmodDisjointCond) (h9Aux : SubmodDisjointCond_2) (h10Aux : SubmodSubgroupEquivCond_8) (h11Aux : SubmodDependsOnCond_4)
    (h12 : SubmodLocCond_5)
    (h13 : SubmodSizedCond) (depCond_6 : SubmodExpCond) (dep131 : NeZeroSubmodCond_6) (exp148 : NeZeroSubmodCond_12) (dep132 : NeZeroSubmodCond_4)
    (memComplSingletonIff_4 : NeZeroSubmodCond_7)
    (memComplSingletonIff_6 : NeZeroSubmodCond_8) (memComplSingletonIff : NeZeroSubmodCond_5) (h21 : NeZeroSubmodCond_10) (memComplSingletonIff_2 : NeZeroSubmodCond_9) (h23 : SubmodCond_29) (zModCastHom_3 : ZSubmodCond)
    (memComplSingletonIff_5 : NeZeroSubmodCond_2)
    (memComplSingletonIff_7 : NeZeroSubmodCond_11) (memComplSingletonIff_3 : SubmodSubgroupEquivCond_5) : SubmodCondZSubmod :=
  ⟨h1, h2, h3, h4, h5, h6Aux, h7, h8Aux, h9Aux, h10Aux, arithmeticAux_260, h11Aux, h12, h13, depCond_6, dep131, exp148, dep132, memComplSingletonIff_4,
      memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2, h23, zModCastHom_3,
    memComplSingletonIff_5, memComplSingletonIff_7, submodCond_36, keyMemComplSingletonIff_2 h7, memComplSingletonIff_3⟩
end Arithmetic.E
end
end
/- P.M27668 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete Arithmetic.E
theorem arithmeticElimInr_3 : NeZeroSubmodCond_6 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := APF.Ultralimits.IdxDiscrete.zLeMes (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩
theorem zModDependsOn : NeZeroSubmodCond_12 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, dist12, hJA⟩ := APF.ResGeo.finsuppE (σ → ZMod q) (I ∪ K)
  have hDependsOnEq_3 : DependsOn E₀ ((I ∪ J : Finset MAI) : Set MAI) :=
    (APF.ResGeo.ExpDep.dependsOn2 hJA).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MAI) : Set MAI) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, hZImpl α⟩
  have mulMemToSubmodule : Loc fun ω α => Z α ω % (q : ℤ) := (APF.ResGeo.Loc.prodSubms l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := dist12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := APF.ResGeo.renamingBd hDependsOnEq_3 hZc
    (ε := fderivEqAdd (prodMes.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => mesAux6 q)) fun A => by
      rw [← mes16 dist12, absMesEq]
      have h := (abs_sub_le_iff.1 (realBd (prodMes.map fun ω α => ((E₀ ω α).val : ℤ))
        (prodMes.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (msA lv) MeasurableSet.of_discrete,
        map_measureReal_apply (msA mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProb] using h
  have hvAux := APF.ResGeo.ExpDep.dependsOn5 hg hDependsOnEq_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvAux fun i hi => e i (by simpa using hi)) α,
    dist12.locA g, (mesSmLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩
end Arithmetic.E.inrE
end
end
/- P.M48325 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
theorem unfoldLeTrans : SubmodCond_30 := by
  intro σ τ _ Z Z' π h f
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push Not at hc
  exact hβ (congrArg (f β) (funext hc))
theorem keyMeasure : SubmodSizedCond_2 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := realBd (prodMes.map X) (mes4 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (msA hl) MeasurableSet.of_discrete,
      measureReal_def (mes4 _),
    ArHeights6.mesEqZero2, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht
theorem unfoldLeTrans_2 : SubmodCond_29 := by
  intro σ _ Z Z' π h
  unfold saMvP at h ⊢
  refine le_trans (IdxDiscrete.mesSmLe fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩
theorem zUnfold : ZSubmodCond := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold saMvP at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (IdxDiscrete.mesSmLe
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := prodMes) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}
theorem arithmeticElimInr_2 : NeZeroSubmodCond_2 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩
end Arithmetic.E.inrE
end
end
/- P.M67283 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
theorem hELoc : NeZeroSubmodCond_9 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have h1 : ResGeo.Loc (E α) := ResGeo.Loc.comp hE.1.1 (fun v => v α)
  have h2 : ResGeo.Loc (E' α) := ResGeo.Loc.comp hEImpl.1.1 (fun v => v α)
  have hloc : ResGeo.Loc (fun ω => E α ω - E' α ω) := (h1.evalEqZero h2).comp (fun x => x.1 - x.2)
  have binBd := ResGeo.binBd2 hloc 0
  rw [ZMod.card] at binBd
  set r := ResGeo.eventProb (fun ω => E α ω - E' α ω ≠ 0) with aevalCoeff_6
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    have hsub : {ω | E α ω - E' α ω ≠ 0} ⊆
        {ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪ {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)} := by
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
      exact hω (by rw [hn.1 α, hn.2 α, sub_self])
    calc r ≤ ResGeo.prodMes.real ({ω | ∃ β, E β ω ≠ (Z β ω : ZMod q)} ∪
          {ω | ∃ β, E' β ω ≠ (Z β ω : ZMod q)}) :=
          measureReal_mono hsub
      _ ≤ ResGeo.eventProb (fun ω => ∃ β, E β ω ≠ (Z β ω : ZMod q)) +
          ResGeo.eventProb (fun ω => ∃ β, E' β ω ≠ (Z β ω : ZMod q)) := measureReal_union_le _ _
      _ ≤ p + p' := add_le_add hE.2 hEImpl.2
  have submodDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩
      ⟨hr0.trans hr, by linarith [show (2:ℝ)⁻¹ = 1 / 2 by norm_num]⟩ hr
  have diffExp : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hmul : r * Real.log q ≤ (p + p') * Real.log q := mul_le_mul_of_nonneg_right hr diffExp
  linarith
end Arithmetic.E.inrE
end
end
/- P.M85853 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
def submodAux_313 (g : sgEquiv) : MSS ≃ᵐ MSS where
  toEquiv := g.1.symm
  measurable_toFun := msSm g⁻¹
  measurable_invFun := msSm g
theorem submodReal : SubmodSubgroupEquivCond_8 := by
  intro σ _ Z Z' π g _ _ h
  have hP : prodMes.map (submodAux_313 g) = prodMes := mesEqInfPiEq g⁻¹
  have hs : {ω | ∃ α, submodAux_21 g Z α ω ≠ submodAux_21 g Z' α ω} =
      (submodAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω} := rfl
  have he : prodMes.real ((submodAux_313 g) ⁻¹' {ω | ∃ α, Z α ω ≠ Z' α ω}) =
      prodMes.real {ω | ∃ α, Z α ω ≠ Z' α ω} := by
    simp only [Measure.real]
    rw [← (submodAux_313 g).map_apply, hP]
  unfold saMvP eventProb at h ⊢
  rw [hs, he]
  exact h
end Arithmetic.E.inrE
end
end
/- P.M77414 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
theorem unfoldHQ : SubmodExpCond := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold MesEquiv
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (IdxDiscrete.mesBd2 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => mes4 (z α))).trans ?_
  refine add_le_add ht ((measBd z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, mes14, valEqZero39, le_refl]
  · exact mesLeExp (z α) (hQ α)
end Arithmetic.E.inrE
end
end
/- P.M44795 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {Γ Δ : Type}
theorem mulEqFderiv [Fintype Γ] {E E' : MSS → Γ} (h : LocU E) (h' : LocU E') : ∃ g : MixRen, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem locEqZ {g : MixRen} {Z : MSS → Γ} {E : MSS → Δ} (h : DetBy E Z) (hg : moveVar g Z = Z) : moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)
variable {K : Type} [Field K] {W : GsGeo K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}
theorem sumA3 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (h : LocU (pairV E E'))
    (hd : dist (APF.RMA.box (x (fun ω => E ω + E' ω)) (y E')) (APF.RMA.box (x E) (y E')) ≤ δ) : DistSm δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := mulEqFderiv h hF
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEImpl, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + E' ω := (hi.mvPDvdEval hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hEImpl] at hd
  exact hd
theorem hiHX [Fintype Δ] {x : (MSS → Γ) → W.M.F} {y : (MSS → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : MSS → Γ} {X : MSS → Δ} (h : LocU (pairV E X))
    (hd : dist (APF.RMA.box (x (fun ω => E ω + f (X ω))) (y X)) (APF.RMA.box (x E) (y X)) ≤ δ) (X' : MSS → Δ) (hX' : LocU X') :
    IndepDist δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := mulEqFderiv h (indepIff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indepIff.1 h
  have sum : LocU fun ω => E ω + f (X ω) := (hi.mvPDvdEval hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, isoWithEq, isoWithEq, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd
theorem distBound_70 {g : MixRen} {Z : MSS → Δ} (h : DetBy Z (moveVar g Z)) (h' : DetBy (moveVar g Z) Z) (v : W.M.F) :
    dist (g • stabProj Z v) (stabProj Z v) ≤ dist (g • v) v := by
  rw [loc3, ← projMonoEq h h']
  simpa [stabProj] using (CAT0.lipschitzProj ((smMatCl Z).1.projSmul (smMatCl Z).2)).dist_le_mul (g • v) v
theorem smMat11 (Z : MSS → Δ) (v : W.M.F) : StabFix Z (stabProj Z v) := (projE (smMatCl Z).1 (smMatCl Z).2 v).1
theorem smMat7 {Z : MSS → Δ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
end APF.ResGeo.InjNat
end
end
/- P.M05779 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
open Classical in
theorem measureEq_28 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : MSS → ∀ β, ArHeights6.box (w β)}
    (hE : APF.ResGeo.LocU E) :
    prodMes.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => mes4 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := msA (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ArHeights6.mesEqBox]
  by_cases hx : ∀ β, x β ∈ ArHeights6.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : prodMes.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]
open Classical in
theorem boxMeasureEq : SubmodDisjointCond := by
  intro τ _ I w
  have : Nonempty (∀ β, ArHeights6.box (w β)) := ⟨fun β => ⟨0, ArHeights6.zeroBox _⟩⟩
  obtain ⟨E, J, hd, hE, hDepPos_3⟩ := APF.ResGeo.InjNat.exSmDisjoint (∀ β, ArHeights6.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measureEq_28 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : ArHeights6.box (w β)) : ℤ)) (hDepPos_3 h)
end Arithmetic.E.inrE
end
end
