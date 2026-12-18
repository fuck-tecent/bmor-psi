import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms2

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

/-! 选取共轭绝对值受控的整环生成元，把约化后的估计提升到仿射高度。 对各素数处的像的亏量求和，验证可和性并给出整体上界。 比较素数处约化的像，估计局部误差对整体界的贡献。 -/

/- P.M91498 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH

variable {A : AGG} {d : ArakDeg A} {n : ℕ}

def DisjointRenamingCond (I : Finset MAI) (g : sgEquiv) : Prop := ∃ K : Finset MAI, Disjoint I K ∧ Renaming g.1 K

def SmBd2 (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (w : (A.res P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : sgEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e

def NatDegreeBddDegreeCond_2 (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZMod2 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFil P y) w ≤ e

def LeadInlCarrier (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MAI) (F : σ → sm16)
    (g : sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : σ → MSS → ZMod ((P : ℕ) ^ n), ZMod2 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResGeo.smSz I)

structure SubgroupEquivBoxPminData (S : PrimesPmin d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ (APF.RMA.box y z)
  inv : ∀ (g : sgEquiv) (y : A.M.F), DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.SmH y → Φ y ≤ a * radius y.negShift

end Arithmetic.E.UnivFilterH
end
end

/- P.M89267 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP

def eNNRealId {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16) : τ → sm16 :=
  fun β ω => φ (fun α => Z α ω) β
def topBot {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def SmLiftH {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end Arithmetic.E.UFRep
end
end

/- P.M39727 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)

variable {A : AGG} {d : ArakDeg A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def dep3 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

def DepCond_2 {dep : ι → ℕ} (s t : InrD dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

end Arithmetic.E.UFRep
end
end

/- P.M85672 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH
open APF APF.Ultralimits RMA Arithmetic.E.InlH

def SubmodSubgroupEquivCond_4 : Prop :=
  ∀ {Γ : Type} (E : MSS → Γ) (I K K' : Finset MAI) (g : sgEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset MAI) : Set MAI) → ResGeo.EquivPermH g K K' →
        Indep E (ResGeo.smSz I) →
    Indep (moveVar g E) E ∧ Indep (ResGeo.pairV (moveVar g E) E) (ResGeo.smSz I)

def MetricSpaceMulActionCond : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {Γ : Type} (E : MSS → Γ)
      (w : X) (g g' : sgEquiv),
    (∀ h : sgEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E → Indep (moveVar g' E) E → dist w (g • w) =
        dist w (g' • w)

def SubgroupEquivDisjointCond : Prop :=
  ∀ {A : AGG} (y : A.M.F), A.IsFinGenerated y → ∀ N : Finset MAI, ∃ (g : sgEquiv) (N' : Finset MAI),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * radius y.negShift ^ 2 ∧
    ∀ {Γ : Type} (E : MSS → Γ), DependsOn E (N : Set MAI) → DependsOn (moveVar g E) (N' : Set MAI)

def SubgroupEquivCardCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m : ℝ),
    S.SmH y → SmBd2 S I y e m → 0 ≤ e → m + 2 * S.lamBinEntropy_2 < S.W.card →
    ∃ g : sgEquiv, DisjointRenamingCond I g ∧ radius (APF.RMA.box y (g • y)).negShift ≤ Real.sqrt 2 * radius y.negShift + (4 * e + S.algIndepEqZero) ∧
      SmBd2 S I (APF.RMA.box y (g • y)) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)

def SubgroupEquivCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    SubgroupEquivBoxPminData S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.lamBinEntropy_2 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.IsFinGenerated y → BinFm.IntStep y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.ratFuncSubmodule →
      2 ^ j * (D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition → SmBd2 S I y e m → 0 ≤ e →
          m + 2 * j * S.lamBinEntropy_2 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * radius y.negShift + 4 * j * (a + 2 * a') * (e + S.algIndepEqZero) + μ

def ArithCond_81 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) (I : Finset MAI) (y : A.M.F) (e m e' m' : ℝ),
    SmBd2 S I y e m → e ≤ e' → m ≤ m' → SmBd2 S I y e' m'

def NeZeroSubmodCond_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → sm16) (I I' : Finset MAI)
      (E₀ : σ → MSS → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MAI)) → Disjoint I I' → ZMod2 q V E₀ p →
    ∃ E : σ → MSS → ZMod q, ZMod2 q V E p ∧ Indep (fun ω α => E α ω) (ResGeo.smSz I)

def SubmodSubgroupEquivCond_7 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset MAI) (F : σ → sm16)
    (g : sgEquiv) (y : A.M.F) (e p m m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → LeadInlCarrier S I F g p m' →
        SmBd2 S I (g⁻¹ • y) e (m + m')

def SubmodPrimesCond_5 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → sm16) (Z : τ → sm16) (w : MvPolyIsAlgCond A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModCondDistCond S Z w y e p m → SubApp2 S w →
    S.EvalGtNcard m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NatDegreeBddDegreeCond_2 S F y e p (m + m')

def SubmodCond_42 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y y' : A.M.F)
    (e e' p m m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F y' e' p m' → S.SmH y → S.SmH y' →
    NatDegreeBddDegreeCond_2 S F (APF.RMA.box y y') (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)

def SubmodCond_26 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F (ξ • y) (ξ * e) p m

def SubmodDistCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y y' : A.M.F)
    (e e' p m : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → dist y' y ≤ e' → NatDegreeBddDegreeCond_2 S F y' (e + e') p m

def SubmodCond_24 : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y : A.M.F)
    (e p m e' p' m' : ℝ), NatDegreeBddDegreeCond_2 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → NatDegreeBddDegreeCond_2 S F y e' p' m'

def SubmodLipschitzWithCond : Prop :=
  ∀ {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → sm16) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : APF.L2F.PrimesPmin φ), LipschitzWith 1 φ →
    NatDegreeBddDegreeCond_2 S F y e p m → NatDegreeBddDegreeCond_2 S F (APF.L2F.comp φ hφ y) e p m

def SubmodCondCond_2 : Prop :=
  SubmodSubgroupEquivCond_4 ∧ MetricSpaceMulActionCond ∧ SubgroupEquivDisjointCond ∧ SubgroupEquivCardCond ∧ SubgroupEquivCond ∧ ArithCond_81 ∧
  NeZeroSubmodCond_3 ∧ SubmodSubgroupEquivCond_7 ∧ SubmodPrimesCond_5 ∧ SubmodCond_42 ∧ SubmodCond_26 ∧ SubmodDistCond ∧ SubmodCond_24 ∧
      SubmodLipschitzWithCond

end Arithmetic.E.UnivFilterH
end
end

/- P.M60383 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

namespace SmMask
variable (A : SmMask)
def FamInter (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.IsFinGenerated y ∧ BinFm.IntStep y R ∧ A.D y ≤ D
def BelowA (f : A.PrA → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure MvPBall (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.SuppDeg k
  exIsFac : ∀ v, E.exIsFac v = PrimesMass.exMvIdeal (N v)
  lab : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def MvPBall.rHBd {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl) :
    A.M.F :=
  C.E.rHBd ((s : A.F), 1)
end SmMask

def PrimePadicValNatCond (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def logAux_6 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : SmMask) (c : ℝ)
structure BoxSupportMonomScalarColumnData : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D (APF.RMA.box y z) + c * R * Real.log (2 * R)) ∧
    A.BelowA (fun P => dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2)
        (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.SubBotBotCases U → A.SubBotBotCases U' →
    PrimePadicValNatCond (fun ℓ => A.B.locJoinDefect ℓ U U') (4 - A.idlEqP U - A.idlEqP U') ∧
    A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊔ U') ∧ A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊓ U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.IsFinGenerated y → BinFm.IntStep y R → -A.idlEqP (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFinGenerated y → BinFm.IntStep y R → A.FamInter R (A.d₀.D y) (A.B.derivationAux_8 y)

/-- 将 inv、evalBd 等组织成一组数据。 -/
structure PrimesSubgroupEquivPolyData : Prop where
  inv : ∀ (q : Nat.Primes) (g : sgEquiv) (n : A.X q),
      (∀ T, A.SubBotBotCases T → A.poly2 q (g • n) (A.cardPos2 g T) = A.poly2 q n T) ∧
    ∀ y, A.IsFinGenerated y → A.logAux_2 q (g • n) (g • y) = A.logAux_2 q n y
  evalBd : ∀ (q : Nat.Primes) (n n' : A.X q), (A.natNeEval2 q).intE n = 0 → (A.natNeEval2 q).intE n' = 0 →
    (∀ T, |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natNeEval2 q).intE n = 0 →
    A.logAux_2 q n (x • L2F.ofLatEl T) = -(x * A.poly2 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → 1 ≤ R →
      A.IsFinGenerated y → A.IsFinGenerated z →
    BinFm.IntStep y R → BinFm.IntStep z R → A.logAux_2 q n (APF.RMA.box y z) ≤
        A.logAux_2 q n y + A.logAux_2 q n z + c * R * Real.log (2 * R)
  fromColsBound : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases T → 0 ≤
      A.B.boundCondPrimesLog q S T ∧
    A.poly2 q n S + A.poly2 q n T + A.B.boundCondPrimesLog q S T ≤ A.poly2 q n (S ⊔ T) + A.poly2 q n (S ⊓ T) + 4
  logPos : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natNeEval2 q).intE n = 0 →
      A.IsFinGenerated y → BinFm.IntStep y R →
    0 < L → A.FamInter (R + L) (A.D y) (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
        Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logAux_2 q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - A.logAux_2 q n y ≤ L * A.poly2 q n (y.step l)
  mvPEqLam : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval x) + cPair T.negShift Θ.negShift -
    radius T.negShift * √(2 * A.B.matrixSupportMonom q Θ x) ≤ (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (APF.RMA.box x Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ →
      BinFm.IntStep w R → BinFm.IntStep Θ R →
    0 < N → A.B.matrixSupportMonom q (m • Θ) (m • w) ≤
        m * (A.B.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))

structure PrimesRk : Prop where
  le : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepCondNorm q a U U' ∧ A.B.indepCondNorm q a U U' ≤ logNorm a * RLat.rel U U'
  triA : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepCondNorm q a U hGt_10 ≤ A.B.indepCondNorm q a U U' + A.B.indepCondNorm q a U' hGt_10
  index : ∀ (q : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.indepCondNorm q a (U ⊔ U') V ≤ A.B.indepCondNorm q a U V + A.B.indepCondNorm q a U' V + A.B.boundCondPrimesLog q U U' ∧
    A.B.indepCondNorm q a V (U ⊓ U') ≤ A.B.indepCondNorm q a V U + A.B.indepCondNorm q a V U' + A.B.boundCondPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RLat.rel U U' - A.B.indepCondNorm q a U U' ≤ A.B.boundCondPrimesLog q U U'

/-- 将 cardAux_4、height 等组织成一组数据。 -/
structure CardInjectiveSupportMonomPrimes : Prop where
  cardAux_4 : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R) → Nonempty (A.MvPBall k R H N z)
  height : ∀ {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl), (∀ v, s ≠ N v) → A.FamInter (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * varLocalHeight s + 2 *
        (k * R) * logFinrank_2 A.F + logAux_6 c k R H) (C.rHBd s)
  red : ∀ {k R H N z} (C : A.MvPBall k R H N z), ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 c k R H)) ∧ ∀ (P : A.PrA) (s : A.psIdl),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.reduceFil P (C.rHBd s))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
                 (onePointSubfield_2 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  mvP4 : ∀ {k R H N z} (C : A.MvPBall k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.rHBd u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (radius (C.rHBd u).negShift * (∑ v, radius (z v).negShift - radius (C.rHBd u).negShift)) +
        (k + 1) * log7 c k R H
  step : ∀ {k R H N z} (C : A.MvPBall k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCond g (∑ v, A.D (z v) + logAux_6 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd 0))
          ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.MvPBall k R H N z) (q : Nat.Primes) (s u : A.psIdl) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepCondNorm q (u ^ G) ((C.rHBd 0).step a) ((C.rHBd s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.rHBd 0) + logAux_6 c k R H

structure ColumnAxioms : Prop where
  nonneg : 0 ≤ c
  box : BoxSupportMonomScalarColumnData A c
  twist : PrimesSubgroupEquivPolyData A c
  len : PrimesRk A
  evalEqMap : CardInjectiveSupportMonomPrimes A c

def ModelCondCond_3 : Prop := ∀ A : SmMask, ColumnAxioms A 2000

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M45369 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

structure SubRead (A : SmMask) (n : ℕ) where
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

def natDeg {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def ValFinty {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def TopBotCond {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := ValFinty φ ∧ ∀ α v, natDeg w' α v = natDeg w α (φ v)
def matrixAux_31 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev FilterPrimesPrimes (A : SmMask) (n : ℕ) (P : A.PrA) (𝒜 : Type) : Type := 𝒜 → MSS → ZMod ((P.1 : ℕ) ^ n)
def MatrixCond_2 {A : SmMask} {𝒜 σ : Type} (P : A.PrA) (w : σ → 𝒜 → A.psIdl) : Prop :=
  IsFrame (Matrix.of fun α l => P.2 (w α l))

namespace SubRead
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
def card : ℝ := S.W.card / A.dim
def SmH (y : A.M.F) : Prop := A.FamInter S.ratFuncSubmodule S.TrdegOverCondition y
def lamBinEnt : ℝ := 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2
def lamBinEntropy_2 : ℝ := 12 * (S.TrdegOverCondition + S.lamBinEnt) / S.η
def algIndepEqZero : ℝ := √(8 * S.ratFuncSubmodule * S.η)
def binBd (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.real18))
def EvalGtNcard (m : ℝ) (q : A.PrA → Prop) : Prop :=
  ∃ B : Finset A.PrA, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def mvPEqEval (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (P : A.PrA) (E : FilterPrimesPrimes A n P 𝒜) : (A.rkBd P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def FamA (Z : 𝒜 → sm16) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p
def MatrixCondZModCond (P : A.PrA) (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  MatrixCond_2 P w ∧ ∀ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p →
      dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e
def SmBd (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => S.MatrixCondZModCond P Z w a y e p
def SmBd2 (I : Finset MAI) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ (Γ : Type) (E : MSS → Γ) (x : (A.rkBd P).M.F), Indep E (ResGeo.smSz I) ∧
    (∀ h : sgEquiv, moveVar h E = E → h • x = x) ∧ (∀ g : sgEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.reduceFil P y) x ≤ e
def NatDegreeBddDegreeCond_2 (F : 𝒜 → sm16) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∀ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.rkBd P).M.F, (∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → h • x = x) ∧ dist (A.reduceFil P y) x ≤ e
def LeadInlCarrier (I : Finset MAI) (F : 𝒜 → sm16) (g : sgEquiv) (p m : ℝ) : Prop :=
  S.EvalGtNcard m fun P => ∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => moveVar g (E α) ω) (ResGeo.smSz I)
structure SubgroupEquivBoxPminData (I : Finset MAI) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → sgEquiv) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.SmH y → S.SmH z → Φ y + Φ z - μ ≤ Φ (APF.RMA.box y z)
  inv : ∀ (g : sgEquiv) (y : A.M.F), E.UnivFilterH.DisjointRenamingCond I g → S.SmH y → Φ y - a' * radius y.negShift ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.SmH y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * radius y.negShift + a₁ * ε
end SubRead

variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def singleLe (S : SubRead A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * cardEqT σ n S.κ x y * b y
def valLtOne (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M43251 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

structure MonoAndAllPData {A : SmMask} {n : ℕ} (S : SubRead A n) : Prop where
  mono : ∀ {m m' q q'}, S.EvalGtNcard m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.EvalGtNcard m' q'
  and : ∀ {m m' q q'}, S.EvalGtNcard m q → S.EvalGtNcard m' q' → S.EvalGtNcard (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.PrA → Prop), (∀ i ∈ s, S.EvalGtNcard m (r i)) →
    S.EvalGtNcard (s.card * m) fun P => ∀ i ∈ s, r i P
  cardAux_4 : ∀ {m q}, S.EvalGtNcard m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.EvalGtNcard 0 q
  hMulGt : ∀ {f g} {X ε : ℝ}, A.BelowA f g → PrimePadicValNatCond g X → 0 < ε →
      S.EvalGtNcard (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, PrimePadicValNatCond g X → 0 < ε → S.EvalGtNcard (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.psIdl) (X : ℝ), u ≠ 0 → logNorm u ≤ X → S.EvalGtNcard (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.EvalGtNcard 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.psIdl) (X : ℝ), M ≠ 0 → logNorm M ≤ X → S.EvalGtNcard (2 * X) fun P =>
    ∀ (u : A.psIdl) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - S.real18) ≤
        normFinrankPadicValInt P.1 (u ^ G)
def NumFieldCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n), MonoAndAllPData S
def NumFieldExpCond_2 : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ logNorm x ∧
    logNorm x ≤ varLocalHeight x ∧
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ varLocalHeight x + varLocalHeight y + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧
           (y ≠ 0 → x ∣ y → logNorm x ≤ logNorm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → varLocalHeight (N : 𝓞 F) ≤ X) ∧ 0 ≤ logFinrank_2 F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, varLocalHeight (f i) ≤ X) →
    varLocalHeight (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ varLocalHeight (∏ i, f i) ≤ Fintype.card ι * X
def HtTransferA : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (y y' : A.M.F), S.SmH y → S.SmH y' →
  A.D (APF.RMA.box y y') ≤ A.D y + A.D y' + S.lamBinEnt ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.EvalGtNcard S.lamBinEntropy_2 fun P =>
      A.B.scalarIm P.1 y y' ≤ S.η ∧
    dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ S.algIndepEqZero ∧
    dist y y' ≤ dist (A.reduceFil P y) (A.reduceFil P y') + S.algIndepEqZero ∧ cPair (A.reduceFil P y) (A.reduceFil P y') ≤
        cPair y y' + S.algIndepEqZero ^ 2 / 2
def ArithAllDegreesFormCond_12 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ valLtOne S a 0 ≤
      √(n * S.κ) * ∑ x, (a x : ℝ) ∧ valLtOne S a a = 0
structure MetricDistPData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = valLtOne S a b ∧ radius (S.mvPEqEval w a P E) = valLtOne S a 0 ∧
      (S.mvPEqEval w a P E).mom1 = 0 ∧
    cPair (S.mvPEqEval w a P E) (S.mvPEqEval w b P E) = singleLe S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : sgEquiv), (∀ α, moveVar h (E α) = E α) → h • S.mvPEqEval w a P E = S.mvPEqEval w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f →
      (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → MatrixCond_2 P (w ∘ f) ∧ S.mvPEqEval w a P E = S.mvPEqEval (w ∘ f) b P E
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl), SmLiftH top bot →
      MatrixCond_2 P (matrixAux_31 top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤
        subMemL (fun j => a (bot β, j)) l) →
      S.mvPEqEval (matrixAux_31 top bot c w) a P E = S.mvPEqEval w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.mvPEqEval w a P E).truncate x) (S.mvPEqEval w a P E) ≤ 2 * valLtOne S a 0 ^ 2 / x
def TypCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.psIdl) (E : FilterPrimesPrimes A n P 𝒜), P ∈ S.W → MatrixCond_2 P w → LocU (fun ω α => E α ω) →
      MetricDistPData S P w E
structure SubmodDistSmulPData {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) :
        Prop where
  opTgt : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.MatrixCondZModCond P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.MatrixCondZModCond P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.MatrixCondZModCond P Z w b y' e' p →
      dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ t →
    S.MatrixCondZModCond P Z w (a + b) (APF.RMA.box y y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
      (w' : σ → 𝒜' → A.psIdl) (g : sgEquiv)
    (p' : ℝ), (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z') p' → TopBotCond φ w w' →
        S.MatrixCondZModCond P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) (φ : (𝒜 → ℤ) → 𝒜' → ℤ)
      (w' : σ → 𝒜' → A.psIdl) (g : sgEquiv)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : FilterPrimesPrimes A n P 𝒜, ZMod2 ((P.1 : ℕ) ^ n) Z E p) →
        saMvP (submodAux_21 g (eNNRealId φ Z)) Z' p' →
    TopBotCond φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.MatrixCondZModCond P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.binBd (p + p' + p'')) p''
def SubmodDecCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W →
      S.MatrixCondZModCond P Z w a y e p →
  SubmodDistSmulPData S P Z w a y e p
def SubmodFamCond : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (x : ℝ),
    LocMes Z z 0 →
  (∀ {A : SmMask} {n : ℕ} (S : SubRead A n), (∀ α, x ≤ z α) →
      S.FamA Z (2 * Fintype.card 𝒜 * Real.exp (n * S.real18 - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) →
      (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def SubmodElimCond : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → sm16) (z z₁ : 𝒜 → ℝ)
    (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → LocMes Z (Sum.elim z₁ fun α => z α - Real.log u) 0 →
      (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  LocMes (eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def SubmodFamCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
      S.FamA Z p → S.SmH y → S.SmH y' →
  S.SmBd Z w a y e p m → S.SmBd Z w b y' e' p m' → m + m' + S.lamBinEntropy_2 < S.card →
  |dist y y' - valLtOne S a b| ≤ e + e' + S.algIndepEqZero ∧ |cPair y.negShift y'.negShift - singleLe S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ)| ≤
    e * valLtOne S b 0 + e' * (valLtOne S a 0 + 2 * e) + S.algIndepEqZero ^ 2 / 2 ∧ |radius y.negShift - valLtOne S a 0| ≤
        e ∧ |radius y - valLtOne S a 0| ≤ e ∧ |y.mom1| ≤ e
def SubmodCardCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ)
  (p m : ℝ),
  (∀ i, A.FamInter R (D i) (y i)) → Fintype.card ι * R ≤ S.ratFuncSubmodule → ∑ i, (D i + S.lamBinEnt) ≤ S.TrdegOverCondition →
  S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧ ∀ i, S.MatrixCondZModCond P Z w (a i) (y i) (e i) p) →
  ∃ x, A.FamInter (Fintype.card ι * R) (∑ i, (D i + S.lamBinEnt)) x ∧
    S.SmBd Z w (∑ i, a i) x (∑ i, (e i + S.algIndepEqZero)) p (m + Fintype.card ι * S.lamBinEntropy_2)
def PminInjectiveCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {k R H : ℕ} {N : Fin k → ℤ}
    {z : Fin k → A.M.F} (C : A.MvPBall k R H N z)
  (s : A.psIdl) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + logAux_6 S.c₀ k R H ≤
      X → varLocalHeight s + H + 1 ≤ T →
  S.EvalGtNcard (4 * (k * R) * X / S.η + 2 * k * T) fun P =>
      Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) ∧ dist (A.reduceFil P (C.rHBd s))
      (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 (P.2 s))) ≤
               √(4 * (k * R) * S.η)
def SubmodTopCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ}
  {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.MvPBall k R H N z) (s : A.psIdl) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, SubMem (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (eNNRealLeMetric n S.κ (fun j => a (top β, j)) - eNNRealLeMetric n S.κ fun j => a (bot β, j)) ≤ μ →
      (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + logAux_6 S.c₀ k R H ≤ X → varLocalHeight s + H + 1 ≤ T →
  S.EvalGtNcard m (fun P => MatrixCond_2 P w ∧ ∀ v, S.MatrixCondZModCond P Z (matrixAux_31 top bot (fun _ => N v) w) a (z v) e p) →
  S.SmBd Z (matrixAux_31 top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.rHBd s)
      (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure SubmodRepMonoPData {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → sm16) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.psIdl) a y e p m,
      S.SmBd F w a y e p m → S.NatDegreeBddDegreeCond_2 F y e p m
  mono : ∀ y e p m e' p' m', S.NatDegreeBddDegreeCond_2 F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.NatDegreeBddDegreeCond_2 F y e' p' m'
  box : ∀ y y' e e' p m m', S.NatDegreeBddDegreeCond_2 F y e p m → S.NatDegreeBddDegreeCond_2 F y' e' p m' → S.SmH y → S.SmH y' →
    S.NatDegreeBddDegreeCond_2 F (APF.RMA.box y y') (e + e' + S.algIndepEqZero) p (m + m' + S.lamBinEntropy_2)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : L2F.PrimesPmin φ), LipschitzWith 1 φ → S.NatDegreeBddDegreeCond_2 F y e p m →
      S.NatDegreeBddDegreeCond_2 F (L2F.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : sgEquiv) y e p p' m, (∀ α, Loc (F α)) →
      saMvP (submodAux_21 g F) (eNNRealId φ F) p' → ValFinty ψ →
    (∀ v, ψ (φ v) = v) → S.NatDegreeBddDegreeCond_2 F y e (p + p') m → S.NatDegreeBddDegreeCond_2 F (g⁻¹ • y) e p m
  sym : ∀ I (g : sgEquiv) y e p m m', S.NatDegreeBddDegreeCond_2 F y e p m → S.LeadInlCarrier I F g p m' →
      S.SmBd2 I (g • y) (2 * (radius y.negShift + e)) e (m + m')
def SubmodLocCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    (F : 𝒜 → sm16), SubmodRepMonoPData S F
def SubmodLocCond_4 : Prop := ∀ {K : Type} [Field K] (W : GsGeo K) {Γ : Type} (E : MSS → Γ)
    (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : sgEquiv, moveVar h E = E → h • x = x) → (∀ g : sgEquiv, Indep (moveVar g E) E → dist x (g • x) ≤ δ) →
  (∀ h : sgEquiv, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : sgEquiv, Indep (moveVar g E) E →
    Indep (moveVar g' (ResGeo.pairV (moveVar g E) E)) (ResGeo.pairV (moveVar g E) E) →
        dist (APF.RMA.box x (g • x)) (g' • (APF.RMA.box x (g • x))) ≤ √2 * δ
def SubgroupEquivCardCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I : Finset MAI) (y : A.M.F)
    (δ e m : ℝ), S.SmH y → S.SmBd2 I y δ e m →
  (∃ g : sgEquiv, E.UnivFilterH.DisjointRenamingCond I g ∧ S.SmBd2 I (APF.RMA.box y (g • y)) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)) ∧
  (m + S.lamBinEntropy_2 < S.card → ∀ h : sgEquiv, dist y (h • y) ≤ 2 * δ + 2 * e + S.algIndepEqZero)
def SubgroupEquivCond : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (I : Finset MAI) (Φ : A.M.F → ℝ)
    {j₀ : ℕ} (h : Fin j₀ → sgEquiv) (a₀ a₁ a' μ : ℝ),
  S.SubgroupEquivBoxPminData I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ →
      ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.FamInter ρ D y →
  2 ^ j * ρ ≤ S.ratFuncSubmodule → 2 ^ j * (D + S.lamBinEnt) ≤ S.TrdegOverCondition → S.SmBd2 I y δ e m → 0 ≤ δ → 0 ≤ e →
      m + (j + 1) * S.lamBinEntropy_2 < S.card →
  Φ y ≤ (a₀ + j * a') * radius y.negShift + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.algIndepEqZero)) + μ
def PlaceMatrixCond : Prop := ∀ {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) (x x' T : L2F 𝔏) (c : ℝ),
  v.b x' (v.isUnitIffEval x) - cPair x.negShift x'.negShift ≤ c → v.b x (v.isUnitIffEval x') - cPair x'.negShift x.negShift ≤ c →
  (v.b T (v.isUnitIffEval x) + v.b T (v.isUnitIffEval x')) / 2 - radius T.negShift * √(2 * c + radius x.negShift * √c) ≤
      v.b T (v.isUnitIffEval ((2 : ℝ≥0)⁻¹ • (APF.RMA.box x x')))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M66254 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

structure LiftData (A : SmMask) (n : ℕ) where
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
def ε : ℝ := L.S.lam / (L.U : ℝ) ^ 5
def ρ : ℕ := ⌈(L.U : ℝ) ^ 9 * L.S.lam⌉₊
def h : ℝ := (L.S.lam : ℝ) ^ 2 * L.J / (L.U : ℝ) ^ 3
def κ₁ : ℝ := L.S.κ + (L.S.lam : ℝ) ^ 2 / L.U
def top : ℝ := L.U * (L.S.lam : ℝ) ^ 2 * L.J

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def Lift (z : 𝒜 → ℝ) (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop :=
  ∀ Z, LocMes Z z 0 → ∃ y, A.FamInter L.ρ (D + c * L.h) y ∧
      L.S.SmBd Z w a y (c * L.ε) (100 * L.π) (c * L.μ₁)
structure SrLam (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) : Prop where
  card : Fintype.card 𝒜 ≤ L.N
  facBd : ∀ α, L.x ≤ z α
  sum : ∑ q, (a q : ℝ) ≤ L.U
  ht : 2 * D ≤ L.top
  logLeRk : c ≤ L.U
def Base (z : ℝ) : Prop := ∀ (j : Fin n) (Z : Unit → sm16), LocMes Z (fun _ => z) 0 →
    ∃ (y : A.M.F) (R : ℕ),
  A.FamInter R (L.h / 2) y ∧ L.S.SmBd Z (fun _ _ : Unit => 1) (Pi.single ((), j) 1) y (L.ε / 2)
      (100 * L.π) (L.μ₁ / 2)
def finInf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
def cardMembership (x : ℝ) : ℕ → ℝ → Finset ℝ
  | 0, z => {z}
  | p + 1, z => open Classical in cardMembership x p (z / 2 + 3 * x) ∪ cardMembership x p (z - Real.log (finInf z))
end LiftData

def inlInr_4 {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) : σ ⊕ σ' → 𝒜 ⊕ 𝒜' → R
  | .inl α, .inl l => w α l
  | .inr α, .inr l => w' α l
  | _, _ => 0
def inlInr_5 {σ σ' : Type} {n : ℕ} (a : σ × Fin n → ℝ≥0) (a' : σ' × Fin n → ℝ≥0) :
    (σ ⊕ σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (α, j)
  | (.inr α, j) => a' (α, j)
def cardAux_18 {r : ℕ} (x : ℝ) (I : Finset (Fin r)) : ℝ := 2 * x * ((r : ℝ) - I.card)

def SubmodCond_15 : Prop := ∀ {A : SmMask} {n : ℕ} (S : SubRead A n) (P : A.PrA) {𝒜 σ 𝒜' σ' : Type}
    [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ] [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] [DecidableEq σ']
      (Z : 𝒜 → sm16) (Z' : 𝒜' → sm16)
  (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl) a a' (y y' : A.M.F) (e e' p t : ℝ), P ∈ S.W →
      (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) →
  S.MatrixCondZModCond P Z w a y e p → S.MatrixCondZModCond P Z' w' a' y' e' p →
      dist (A.reduceFil P (APF.RMA.box y y')) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')) ≤ t →
  S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a a') (APF.RMA.box y y') (e + e' + t) p
def MetricSpaceDistCond : Prop := ∀ {X : Type} [MetricSpace X] [RMA X] [CAT0 X] (y z : X) (r e : ℝ),
    radius z = r → dist y z ≤ e →
  0 < r → 2 * e ≤ r → dist ((2 : ℝ≥0)⁻¹ • y) z ≤ r - radius y / 2 + e ^ 2 / r

def CardMembershipCardCond : Prop := ∀ (x : ℝ) (p : ℕ) (z : ℝ), 1 ≤ x → 0 ≤ z →
    (LiftData.cardMembership x p z).card ≤ 2 ^ p ∧
  ∀ z' ∈ LiftData.cardMembership x p z, z / 2 ^ p ≤ z' ∧ z' ≤ z / 2 ^ p + 6 * x

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M79294 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)

structure RealDep (A : SmMask) (n : ℕ) where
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

class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool
def SgSm {X : Type} [MetricSpace X] [MulAction sgEquiv X] {σ : Type} [Fintype σ] (Z : σ → sm16) (pt : X)
    (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId φ Z) p ∧ dist (g • pt) pt ≤ δ
def powNeZero {σ τ C : Type} (φ : (σ → ℤ) → τ → ℤ) (v : σ × C → ℤ) : τ × C → ℤ :=
  fun l => φ (fun α => v (α, l.2)) l.1
def updateTop {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ :=
  Function.update v α (v α + u * v γ)
def topBot_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace RealDep
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def erA (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.psIdl := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.psIdl := ∑ I, (c I : A.psIdl) * K.mon I
def mvPIffEval (σ : Type) [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (l : σ × K.C) : A.psIdl :=
  if l.1 = α then K.row (IntMetricSpaceMulActionDepClass.int α) l.2 else 0
def filterAux_4 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := z l.1 + cardAux_18 K.x l.2
def CardAbs (b : Bool) (z : ℝ) : Prop := if b then z = K.realAux_2 else ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z =
    K.realAux_5 + i * K.L
def SubmodCond_8 (c : ℕ) (y : A.M.F) : Prop := A.FamInter (c * K.ρ) (c * K.D₀) y
def SmSmH2 (y : A.M.F) : Prop := A.FamInter K.ρ₀ K.D₁ y
def SubmodSubmodCondCond (y : A.M.F) : Prop := A.FamInter (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def ssrMvP {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl)
    (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.SubmodCond_8 c y ∧ K.S.SmBd Z w a y e (i * K.π) (c * K.μ)
def affHt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, Ultralimits.eNNRealLeMetric n K.S.κ (fun j => a (α, j)) * z α

/-- 将 hLe_4、nStrictBound 等组织成一组数据。 -/
structure LamLowDepData : Prop where
  hLe_4 : 100 ≤ K.Q
  nStrictBound : 0 < n
  addBd6 : n ≤ K.Q
  hJBound : (K.Q : ℝ) ^ 60 ≤ K.J
  powBd15 : (K.Q : ℝ) ^ 60 ≤ K.lam
  zilberHeights : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.algIndepEqZero ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  lamBinEnt : K.S.lamBinEnt ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.ratFuncSubmodule ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.TrdegOverCondition ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lamBinEntropy_2 : 0 ≤ K.S.lamBinEntropy_2 ∧ (K.Q : ℝ) ^ 20 * K.S.lamBinEntropy_2 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤
      K.S.η * K.μ
  logBd : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  arithmeticOrder : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.real18 - K.realAux_2) ≤ K.π
  logDetEqMax : 1 ≤ K.realAux_2 ∧ 0 ≤ K.S.real18 ∧ K.realAux_2 + K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.realAux_2 + 2 * K.x * K.r ≤ K.realAux_5 ∧ K.realAux_5 ≤
        2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  subA : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤
      Real.exp K.realAux_2 ∧
    logAux_6 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  cardGt2 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧
      6 * √(K.ρ₀ : ℝ) ≤ K.erA 60
  field : logFinrank_2 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, varLocalHeight (K.mon I) ≤ K.J / K.Q
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def SubmodLamCond_3 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → sm16), K.CardAbs b z →
    LocMes V (fun I => z + cardAux_18 K.x I) 0 →
  ∃ y, A.FamInter K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.erA 90 * K.lam * K.J) y ∧
    K.S.SmBd V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.erA 90) (100 * K.π)
        (K.μ / (K.Q : ℝ) ^ 20)
def CardExpCond : Prop := ∀ (Λ : Type) [Fintype Λ] (z : Λ → A.psIdl), Fintype.card Λ ≤ K.Q ^ 2 →
    ∃ (m : A.psIdl) (c : Λ → K.C → ℤ),
  m ≠ 0 ∧ varLocalHeight m ≤ K.J ∧ ∀ l, m * z l = K.val (c l) ∧ (z l = 0 → c l = 0) ∧
    ∀ I, |(c l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + varLocalHeight (z l))
structure Std : Prop where
  num : K.LamLowDepData
  one : K.SubmodLamCond_3
  hCEq : K.CardExpCond
end RealDep

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (mat2 dep) := ⟨Prod.snd⟩
structure DepTauDep (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (InrD dep) ≤ K.Q

section depAux_150
variable (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev DepMatrixCarrier : Type := InrD dep × Fin (K.Q ^ 13 + 1)
abbrev toLexA : Type := DepMatrixCarrier K dep ⊕ mat2 dep
def rangeInc (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def zModGtSub (β : InrD dep) : ℕ → toLexA K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def logLeRk2 : toLexA K dep → ℝ
  | .inl x => K.realAux_5 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realAux_5
  | .inr (_, true) => K.realAux_2
def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1.1) then dep3 (G.InrD.matDep x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def aevalEqCoeff : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
def depAux_5 : toLexA K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => dep3 (G.InrD.matDep β) 0 j
  | (.inr (_, true), _) => 0
def algMap : mat2 dep → toLexA K dep
  | (β, false) => zModGtSub K dep β (rangeInc K τ (G.InrD.submatId β))
  | (β, true) => .inr (β, true)
def polyMvP (ω : ι → ℝ≥0) : mat2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.InrD.submatId β) =
                        τ (G.InrD.submatId β) then dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j else 0
  | ((_, false), _) => 0
def depAux_19 (ω : ι → ℝ≥0) : toLexA K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polyMvP K dep τ ω (x, j)
def depAux_8 (u : ℤ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2),
          u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : IntMetricSpaceMulActionDepClass (DepMatrixCarrier K dep) := ⟨fun _ => false⟩
instance : IntMetricSpaceMulActionDepClass (toLexA K dep) := ⟨Sum.elim (fun _ => false) Prod.snd⟩
def dep11 (z : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => algMap K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.InrD.submatId β)
def depAux_21 (y : ι → K.C → ℤ) : (toLexA K dep × K.C → ℤ) → toLexA K dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => (Sum.inr (β, false) : toLexA K dep)) (fun β => .inr (β, true)) fun β =>
          y (G.InrD.submatId β)
def matrixDep_3 (z : ι → K.C → ℤ) : (mat2 dep × K.C → ℤ) → mat2 dep × K.C → ℤ :=
  topBot_2 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true)) fun β => z (G.InrD.submatId β)
def matrixDep_4 (z : ι → K.C → ℤ) : mat2 dep → mat2 dep × K.C → A.psIdl :=
  G.rkE dep (fun l => K.val (z l)) (K.mvPIffEval (mat2 dep))

/-- 将 I、I' 等组织成一组数据。 -/
structure DepSmDep where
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
  depMatrix : ∀ ω, K.ssrMvP (Z ∘ Prod.map (algMap K dep τ) id) (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (Θ ω)
      (K.erA 60) 100 1
  depAux_16 : ∀ ω, K.ssrMvP Z (K.mvPIffEval _) (depAux_19 K dep τ ω) (Θ ω) (K.erA 60) 100 1
  exMatDiagonal : U 0 = y₀ ∧ (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧ ∀ l ≤ K.j₀, K.SubmodCond_8 (K.Q ^ 43) (U l) ∧
    radius (U l).negShift ≤ √2 ^ l * valLtOne K.S (aevalEqCoeff K dep τ) 0 + 2 ^ l * (2 * K.erA 60)
variable {K dep τ}
def DepSmDep.F (R : DepSmDep K dep τ) : mat2 dep × K.C → sm16 := R.Z ∘ Prod.map (algMap K dep τ) id
def DepSmDep.mvPEqEval (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
def DepSmDep.sub19 (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q :=
  (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (APF.RMA.box R.y₀ (R.Θ ω)))
structure ValH (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realAux_2
  step : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
      SgSm (X := A.X q) R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) (((q : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59)
  merge : ∀ l < K.j₀, A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.scalarIm q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def DepSmDep.RampProfiles (R : DepSmDep K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def DepSmDep.DepLamCond (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SgSm R.Z (R.mvPEqEval q m) (powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4)
      (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depAux_150

section Laws
variable (K : RealDep A n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCond : ι → ℕ) (Λ : A.X q)
  (F : mat2 dep × K.C → sm16)
def ExpLogCond (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
def ExpLogCond_2 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
    (∀ l I, |(y l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ PrimrecConstCond l
def LogDistCond : Prop := Real.log (q : ℕ) * dist Λ L2Pt.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def LamMatrixCond_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmodSubmodCondCond y → 0 ≤ e →
    K.S.NatDegreeBddDegreeCond_2 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logAux_2 q Λ y ≤ K.erA 10 * K.J * radius y.negShift + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erA 40 * K.J
def DepMatrixCond_5 (wittVec4 : mat2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (y : A.M.F), 0 < N →
    (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.erA 50) 10 (K.Q ^ 10) →
  N * (K.affHt wittVec4 (G.wt dep s t) - K.erA 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.natNeEval2 q).b y Λ
def SubgroupEquivLogCond : Prop := ∀ z, ExpLogCond_2 K q PrimrecConstCond z →
  ∃ h : sgEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erA 10 * K.J ∧
      saMvP (submodAux_21 h F) (eNNRealId (matrixDep_3 K dep z) F) K.π
def MatrixDepCond (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.ssrMvP F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) x (K.erA 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.negShift + K.erA 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.natNeEval2 q).b v Λ + K.J * cPair v.negShift x.negShift - K.erA 10 * K.J * radius v.negShift ≤
        Real.log (q : ℕ) * (A.natNeEval2 q).b v p
end Laws

structure DepPrimesMatrixDepData (K : RealDep A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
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

abbrev matrixDep_5 (K : RealDep A n) (dep : ι → ℕ) :=
  ∀ P : A.PrA, FilterPrimesPrimes A n P (mat2 dep × K.C) → (A.rkBd P).M.Sub Unit
def specialisesElim (K : RealDep A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (b : ℝ) : matrixDep_5 K dep :=
  fun P E => (K.S.mvPEqEval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
def SubgroupEquivLocCond {K : RealDep A n} {dep : ι → ℕ} (U : matrixDep_5 K dep) : Prop :=
  ∀ P ∈ K.S.W, ∀ E, LocU (fun ω α => E α ω) →
  ∀ h : sgEquiv, (∀ α, moveVar h (E α) = E α) → ((A.rkBd P).act.hom h).app Unit (U P E) = U P E

namespace DepPrimesMatrixDepData
variable {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
abbrev IntLog (z : ι → K.C → ℤ) : Prop := ExpLogCond K a.q a.PrimrecConstCond 1 z
def IntegralEqLogCond_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.natNeEval2 a.q).intE p = 0 ∧ MatrixDepCond K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntLog z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤
      K.erA 10 * K.J
def SrLam (x : G.DepTight dep (ι → K.C → ℤ)) : Prop := a.IntLog x.y ∧ DepCond_2 x.s x.t
def matDep2 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.poly2 a.q (a.mv z • a.Λ) T
def submodAux_47 (T : A.M.Sub Unit) (U : matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.SubBotBotCases T ∧ -A.idlEqP T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcard (c * K.μ) fun P =>
    ∀ E, ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → RLat.rkDist (A.polyE P T) (U P E) ≤ ϱ
structure DepSubMembershipFinDepData where
  x : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → A.M.F
  subMemL : (InrD dep → ℝ≥0) → (InrD dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFinGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SmSmH2 (x s t) ∧
      K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep s t) (x s t) (K.erA 60) 100 1 ∧
    A.D (x s t) ≤ K.affHt a.wittVec4 (G.wt dep s t) + K.erA 60 * K.lam * K.J ∧ radius (x s t).negShift ≤
        K.Q * K.lam ∧
    A.logAux_2 a.q a.Λ (x s t) ≤ 2 * K.erA 9 * K.lam * K.J
  subA : ∀ s t b, b * K.sig ≤ subMemL s t b ∧ subMemL s t b ≤ b * K.sig + 2 * K.erA 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erA 4 * K.J) ≤
      A.poly2 a.q a.Λ ((x s t).step (subMemL s t b))
variable {a}
def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.cardPos2 (a.mv x.y) ((V.x x.s x.t).step (V.subMemL x.s x.t x.β))
def DepSubMembershipFinDepData.valBd2 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : matrixDep_5 K dep :=
  specialisesElim K x.y x.s x.t (V.subMemL x.s x.t x.β)
end DepPrimesMatrixDepData

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M35317 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.G (InrD mat2)

structure LowMidMonoBotData {A : SmMask} {n : ℕ} (K : RealDep A n) : Prop where
  low : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 200 → K.S.SmH y
  mid : ∀ c y, K.SubmodCond_8 c y → c ≤ K.Q ^ 10 → K.SubmodSubmodCondCond y
  submodCond_6 : ∀ y, K.SubmodSubmodCondCond y → K.S.SmH y
  mono : ∀ c c' y, K.SubmodCond_8 c y → c ≤ c' → K.SubmodCond_8 c' y
  mv : ∀ (g : sgEquiv) y, A.IsFinGenerated y → A.D (g • y) = A.D y ∧ radius (g • y).negShift = radius y.negShift ∧
      (∀ c, K.SubmodCond_8 c y → K.SubmodCond_8 c (g • y)) ∧
    (K.SmSmH2 y → K.SmSmH2 (g • y)) ∧ (K.SubmodSubmodCondCond y → K.SubmodSubmodCondCond (g • y))
  box : ∀ c c' y y', K.SubmodCond_8 c y → K.SubmodCond_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmodCond_8 (c + c' + 1) (APF.RMA.box y y')
  smul : ∀ (N : ℕ) c y, K.SubmodCond_8 c y → K.SubmodCond_8 (N * c) ((N : ℝ≥0) • y)
  cardGt2 : ∀ y, K.SmSmH2 y → K.SubmodCond_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmodCond_8 c y → A.SubBotBotCases (y.step l) ∧ -A.idlEqP (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.SubBotBotCases T → -A.idlEqP T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmodCond_8 1 x →
    K.SubmodSubmodCondCond ((N : ℝ≥0) • L2F.ofLatEl T) ∧ K.SubmodSubmodCondCond (APF.RMA.box x ((N : ℝ≥0) • L2F.ofLatEl T))
  zero : K.SubmodCond_8 0 0
def ArithCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → LowMidMonoBotData K

/-- 将 mono、carry 等组织成一组数据。 -/
structure MonoSubgroupEquivLocBotData {A : SmMask} {n : ℕ} (K : RealDep A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl) : Prop where
  mono : ∀ a y e e' i i' c c', K.ssrMvP Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.ssrMvP Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → sm16) φ (w' : σ → 𝒜' → A.psIdl)
      (g : sgEquiv) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → saMvP (submodAux_21 g Z) (eNNRealId φ Z') (i' * K.π) → TopBotCond φ w w' →
        K.ssrMvP Z w a y e (i + i') c →
    K.ssrMvP Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.psIdl) (g : sgEquiv) a y e i c, (∀ α, Loc (Z α)) →
      saMvP (submodAux_21 g Z) (eNNRealId φ Z) K.π →
    (∀ v, ψ (φ v) = v) → TopBotCond ψ w w' → K.ssrMvP Z w a y e (i + 1) c → K.ssrMvP Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.ssrMvP Z w (a + b) (APF.RMA.box y y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.ssrMvP Z w a y e i c →
      K.ssrMvP Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt2 : ∀ a y e i, K.SmSmH2 y → K.ssrMvP Z w a y e i 1 →
      K.ssrMvP Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, MatrixCond_2 P w) → K.ssrMvP Z w 0 0 0 i 0
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.psIdl) (a : σ × Fin n → ℝ≥0) y e i m,
      SmLiftH top bot →
    (∀ β, c β = 0 ∨ ∀ l, subMemL (fun j => a (top β, j)) l ≤ subMemL (fun j => a (bot β, j)) l) →
    (K.ssrMvP Z (matrixAux_31 top bot c w) a y e i m ↔ K.ssrMvP Z w a y e i m)
  levelAux : ∀ a y e i c, K.ssrMvP Z w a y e i c → K.S.NatDegreeBddDegreeCond_2 Z y e (i * K.π) (c * K.μ)
def ArithCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → sm16) (w : σ → 𝒜 → A.psIdl), MonoSubgroupEquivLocBotData K Z w
structure FrameInjectiveIntBotData {A : SmMask} {n : ℕ} (K : RealDep A n) (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] :
    Prop where
  frame : ∀ P, MatrixCond_2 P (K.mvPIffEval σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ), Function.Injective f →
    (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) →
        TopBotCond (fun v => v ∘ Prod.map f id) (K.mvPIffEval τ) (K.mvPIffEval σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → IntMetricSpaceMulActionDepClass.int α = IntMetricSpaceMulActionDepClass.int γ →
    TopBotCond (powNeZero (updateTop α γ u)) (K.mvPIffEval σ)
        (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.psIdl)) (K.mvPIffEval σ))
  mvPDvdEval : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
    (∀ v, topBot_2 top bot (-c) (topBot_2 top bot c v) = v) ∧ ValFinty (topBot_2 top bot c) ∧
    ((∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) → ∀ e : B → A.psIdl,
      TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ))
          (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)))
def DepMatrixDepCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n),
    (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ], FrameInjectiveIntBotData K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), matrixDep_4 K dep 0 =
      K.mvPIffEval (mat2 dep) ∧
    matrixDep_3 K dep 0 = id ∧ (∀ v, matrixDep_3 K dep (-z) (matrixDep_3 K dep z v) = v) ∧
            TopBotCond (matrixDep_3 K dep z) (matrixDep_4 K dep z') (matrixDep_4 K dep (z' + z)) ∧
    (∀ P, MatrixCond_2 P (matrixDep_4 K dep z)) ∧ matrixDep_4 K dep z =
      matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep)) (fun β => (β, true))
          (fun β => K.val (z (G.InrD.submatId β))) (K.mvPIffEval (mat2 dep))
def SubmodLocCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {τ : Type} [Fintype τ] [DecidableEq τ] [IntMetricSpaceMulActionDepClass τ] (f : τ → σ)
  (Z : σ × K.C → sm16) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ),
      (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, IntMetricSpaceMulActionDepClass.int (f β) = IntMetricSpaceMulActionDepClass.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.ssrMvP (Z ∘ Prod.map f id) (K.mvPIffEval τ) b y e i c →
      K.ssrMvP Z (K.mvPIffEval σ) a y e i c
def DepCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : mat2 dep × K.C → sm16)
  (z z' : ι → K.C → ℤ) (s t : InrD dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.InrD.submatId β) = z' (G.InrD.submatId β)) →
  K.ssrMvP F (matrixDep_4 K dep z) (ξ • G.wt dep s t) y e i m → K.ssrMvP F (matrixDep_4 K dep z') (ξ • G.wt dep s t) y e i m
def SubmodCardCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ) (i : ℕ), LocMes Z z 0 →
    (∀ α, K.realAux_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.FamA Z (i * K.π) ∧
        K.S.FamA Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → sm16) (z : σ → ℝ), LocMes Z (K.filterAux_4 z) 0 →
      Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.realAux_2 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.FamA Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → |(u : ℝ)| * Real.exp (z γ + K.realAux_2) ≤ Real.exp (z α) →
      ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (powNeZero (updateTop α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), SmLiftH top bot →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + 2 * K.x * K.r + K.realAux_2) ≤ Real.exp (z (top β))) →
      ∃ g : sgEquiv, saMvP (submodAux_21 g Z) (eNNRealId (topBot_2 top bot c) Z) (K.π / 4)
def FamDistCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w : σ → 𝒜 → A.psIdl) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ),
      K.S.FamA Z ((10 : ℕ) * K.π) →
  K.ssrMvP Z w a y e i c → K.ssrMvP Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤
      K.Q ^ 59 → |dist y y' - valLtOne K.S a b| ≤ e + e' + 1 ∧
  |cPair y.negShift y'.negShift - singleLe K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
           e * valLtOne K.S b 0 + e' * (valLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.negShift - valLtOne K.S a 0| ≤ e ∧ |y.mom1| ≤ e ∧ valLtOne K.S a a = 0
def PrimesLocCond : Prop := ∀ {X : Type} [MetricSpace X] [MulAction sgEquiv X] [IsIsometricSMul sgEquiv X] {σ : Type}
    [Fintype σ] (Z : σ → sm16)
  (pt : X), (∀ α, Loc (Z α)) → SgSm Z pt id 0 0 ∧
      (∀ φ p δ p' δ', SgSm Z pt φ p δ → p ≤ p' → δ ≤ δ' → SgSm Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SgSm Z pt φ p δ → SgSm Z pt φ' p' δ' → SgSm Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : X), SgSm Z pt φ p δ → SgSm Z pt' φ p (δ + 2 * dist pt pt')
def StdSubmodCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.Std → ∀ {σ : Type} [Fintype σ]
    [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  LocMes Z (K.filterAux_4 z) 0 → (∀ α, K.CardAbs (IntMetricSpaceMulActionDepClass.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x,
      (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.SmSmH2 y ∧ K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 ∧ A.D y ≤ K.affHt z a + K.erA 60 * K.lam * K.J
def SubmodSubgroupEquivCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16)
  (w w' : σ → 𝒜 → A.psIdl) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ)
  (g : Fin K.k → sgEquiv)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ →
      SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.SmSmH2 y → K.ssrMvP Z w a y (K.erA 60) 100 1 →
      (∀ P, MatrixCond_2 P w') →
  (∀ v, saMvP (submodAux_21 (g v) Z) (eNNRealId (φ v) Z) K.π ∧
    TopBotCond (φ v) w (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.psIdl)) w')) →
  ∃ C : A.MvPBall K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.psIdl,
      varLocalHeight s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.ssrMvP Z (matrixAux_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w')
        ((K.k : ℝ≥0) • a) (C.rHBd s)
      (K.k * (2 * K.erA 60)) 99 2
def StdLogCond : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (Z : σ × K.C → sm16) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z (K.filterAux_4 z) 0 → (∀ δ, K.realAux_2 ≤ z δ) → Fintype.card σ ≤
      K.Q ^ 15 → α ≠ γ →
  IntMetricSpaceMulActionDepClass.int α = IntMetricSpaceMulActionDepClass.int γ → z γ + 2 * K.realAux_2 ≤ z α → K.SmSmH2 y →
      K.ssrMvP Z (K.mvPIffEval σ) a y (K.erA 60) 100 1 →
  SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.EvalGtNcard K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.realAux_2 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    SgSm (X := A.X P.1) Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • y)) (powNeZero (updateTop α γ (((P.1 : ℕ) : ℤ) ^ m)))
             (K.π / (K.Q : ℝ) ^ 20)
      (m * K.erA 59)
def SubmodSubgroupEquivCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), LocMes Z z 0 →
      K.ssrMvP Z w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : sgEquiv) (Z' : 𝒜 → sm16), LocMes (Sum.elim Z Z') (Sum.elim z z) 0 ∧
    K.ssrMvP (Sum.elim Z Z') (inlInr_4 w w) (inlInr_5 a a) (APF.RMA.box y (h • y)) (2 * e + 1) i (2 * c + 1) ∧
    valLtOne K.S (inlInr_5 a a) 0 = √2 * valLtOne K.S a 0
def BlockCopies : Prop := ∀ {A : SmMask} {n : ℕ} (K : RealDep A n), K.LamLowDepData → ∀ {𝒜 σ : Type} [Fintype 𝒜]
    [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → sm16) (z : 𝒜 → ℝ)
  (w : σ → 𝒜 → A.psIdl) (a : σ × Fin n → ℝ≥0) (y : A.M.F), LocMes Z z 0 → (∀ α, K.realAux_2 ≤ z α) →
      Fintype.card 𝒜 ≤ K.Q ^ 15 * 2 ^ K.r →
  K.ssrMvP Z w a y (K.erA 60) 100 1 → ∃ (U : ℕ → A.M.F) (h : ℕ → sgEquiv), U 0 = y ∧
      (∀ l, U (l + 1) = (APF.RMA.box (U l) (h l • U l))) ∧
    ∀ l ≤ K.j₀, K.SubmodCond_8 (K.Q ^ 43) (U l) ∧ radius (U l).negShift ≤
        √2 ^ l * valLtOne K.S a 0 + 2 ^ l * (2 * K.erA 60)

def PrimesSubCond_2 : Prop := ∀ {A : SmMask} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), PrimesSubgroupEquivPolyData A C → 1 ≤ R → k ≤ R → A.IsFinGenerated x → BinFm.IntStep x R →
      A.SubBotBotCases T → (A.natNeEval2 q).intE Λ = 0 →
  (A.natNeEval2 q).intE p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.negShift + δ) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b x Λ + J * cPair x.negShift x.negShift - δ * J * radius x.negShift ≤
      Real.log (q : ℕ) * (A.natNeEval2 q).b x p →
  -A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X → A.logAux_2 q Λ x ≤ Y →
  k * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
def PrimesSubgroupEquivCond : Prop := ∀ {A : SmMask} (C J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : sgEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), PrimesSubgroupEquivPolyData A C → A.SubBotBotCases S → A.SubBotBotCases K → (A.natNeEval2 q).intE p =
      0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.poly2 q p T ≤ J * cPair (L2F.ofLatEl T).negShift x.negShift + toFunFinsupp) →
  (∀ T, A.poly2 q Λ T + J * cPair (L2F.ofLatEl T).negShift x.negShift - eL ≤ A.poly2 q p T) →
      Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.boundCondPrimesLog q S K ≤ J * c * RLat.rel S K - A.poly2 q
      (g • Λ) S - A.poly2 q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M47110 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)

def logFinrank_5 (F : Type) [Field F] [NumberField F] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ F)) ^ 2
def arFm2 {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z)
    (s : A.psIdl) (Q : ℕ) : A.M.F :=
  C.E.rHBd ((s : A.F), (Q : A.F))

structure FinSupportMonomMvPolyData (A : SmMask) (c : ℝ) : Prop where
  fin : ∀ {k R H N z} (C : A.MvPBall k R H N z) (s : A.psIdl) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
    A.IsFinGenerated (arFm2 C s Q) ∧ BinFm.IntStep (arFm2 C s Q) (k * R)
  mvP4 : ∀ {k R H N z} (C : A.MvPBall k R H N z) (q : Nat.Primes) (m R' : ℕ) (s : A.psIdl) (y : A.M.F),
      A.IsFinGenerated y → BinFm.IntStep y R' →
    H < (q : ℕ) → (∀ v, N v ≠ 0) → IsCoprime s (((q : ℕ) : A.psIdl) ^ m) → 2 * house (s : A.F) ≤
        ((q : ℕ) : ℝ) ^ m →
    A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval y) (arFm2 C s (q ^ m)) ≤ ∑ v, A.logAux_2 q ((A.natNeEval2 q).isUnitIffEval y) (z v) +
      m * Real.log (q : ℕ) * (radius (arFm2 C s (q ^ m)).negShift *
          (∑ v, radius (z v).negShift - radius (arFm2 C s (q ^ m)).negShift)) +
      (k + 1) * log7 c k R H + (k * R : ℝ) ^ 2 * logFinrank_5 A.F
  red : ∀ {k R H N z} (C : A.MvPBall k R H N z), ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 c k R H)) ∧
        ∀ (P : A.PrA) (s : A.psIdl) (Q : ℕ) (σ : WittVectorSubfieldCarrier P.1),
      2 * H < (P.1 : ℕ) → IsUnit (Q : WittVectorSubfieldCarrier P.1) → Q * σ = P.2 s →
          (∀ v, IsUnit (σ - (N v : WittVectorSubfieldCarrier P.1))) →
      dist (A.reduceFil P (arFm2 C s Q))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v)) (onePointSubfield_2 σ)) ^ 2 ≤
                 4 * (k * R) * f P

def NumFieldCond_14 : Prop := ∀ (A₀ : AGG) (d₀ : ArakDeg A₀) (F : Type) [Field F] [NumberField F],
    IsFrobeniusRankInvariant A₀ →
  ∃ (B : NumFieldPrimesPlaceDegData A₀ F) (dg : NumFieldDegSubDegData d₀ B), FinSupportMonomMvPolyData ⟨F, A₀, d₀, B, dg⟩ 2000

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M83752 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)

section
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n) (dep : ι → ℕ)
  (τ : ι → ℝ≥0)
structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInc K τ l ∧ rangeInc K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInc K τ l ∧
      rangeInc K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  inlInjEqEq : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → zModGtSub K dep β i = zModGtSub K dep β' i' →
      β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zModGtSub K dep β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, zModGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hDepEqAdd : ∀ β i, i ≤ K.Q ^ 13 + 1 → logLeRk2 K dep (zModGtSub K dep β i) = K.realAux_5 + i * K.L
  hDepEq_2 : ∀ β i j, i ≤ rangeInc K τ (G.InrD.submatId β) → depAux_5 K dep τ (zModGtSub K dep β i, j) = dep3 (G.InrD.matDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algMap K dep τ (β, false), j) = dep3 (G.InrD.matDep β) (rangeInc K τ (G.InrD.submatId β)) j
  lamBound_6 : ∀ (β : InrD dep) i, SubMem (dep3 (n := n) (G.InrD.matDep β) (i + 1)) (dep3 (G.InrD.matDep β) i)
  kind : (∀ β i, IntMetricSpaceMulActionDepClass.int (zModGtSub K dep β i) = false) ∧ ∀ α, IntMetricSpaceMulActionDepClass.int (algMap K dep τ α) = IntMetricSpaceMulActionDepClass.int α
  injectiveAux_2 : Function.Injective (algMap K dep τ)
  hDepEq : ∀ ω, (∀ α j, depAux_19 K dep τ ω (algMap K dep τ α, j) = polyMvP K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (algMap K dep τ) → depAux_19 K dep τ ω x = 0
  card : Fintype.card (toLexA K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (mat2 dep) ≤ K.Q ^ 15
  size : ∀ x, K.CardAbs (IntMetricSpaceMulActionDepClass.int x) (logLeRk2 K dep x) ∧ K.realAux_2 ≤ logLeRk2 K dep x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depAux_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polyMvP K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure DepFinrankEqInlDepData : Prop where
  hDepEqFinrankEq : ∀ z v, dep11 K dep τ z v ∘ Prod.map (algMap K dep τ) id =
      matrixDep_3 K dep z (v ∘ Prod.map (algMap K dep τ) id)
  hDepEqInl_2 : ∀ y v x c, depAux_21 K dep y v (.inl x, c) = v (.inl x, c)
  hDepEq_4 : ∀ u y v, powNeZero (depAux_8 K dep τ u) (depAux_21 K dep y v) ∘ Prod.map (algMap K dep τ) id =
    matrixDep_3 K dep (fun l I => y l I * u ^ rangeInc K τ l)
            (powNeZero (depAux_8 K dep τ u) v ∘ Prod.map (algMap K dep τ) id)
  hDepEq_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depAux_8 K dep τ u v (algMap K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ rangeInc K τ (G.InrD.submatId β) * v (.inr (β, false))
structure DepLamAllDepData : Prop where
  topE : valLtOne K.S (aevalEqCoeff K dep τ) (depAux_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hDepLeLam : ∀ ω, valLtOne K.S (polyMvP K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  realAux_19 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    valLtOne K.S (polyMvP K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.InrD.submatId β)) ≤
        7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  depAux_13 : ∀ (N : ℕ) (s t : InrD dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    valLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x,
        (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def DepCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → RangeInclusionDepDepData K dep τ
def DepCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepFinrankEqInlDepData K dep τ
def DepCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → DepLamAllDepData K dep τ
def DepCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (N : ℕ) (s t : InrD dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexA K dep × Fin n → ℝ≥0,
    (∀ α j, a (algMap K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
        (∀ x, x.1 ∉ Set.range (algMap K dep τ) → a x = 0) ∧
    valLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N *
        (K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) - 2 * K.erA 10 * K.lam * K.J) ≤
      ℓ * singleLe K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
def DepStdCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → Nonempty (DepSmDep K dep τ)
def NormFinrankDepCond {A : SmMask} {n : ℕ} (K : RealDep A n) (q : Nat.Primes) (M : A.psIdl) : Prop :=
  ∀ (u : A.psIdl) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - K.S.real18) ≤
      normFinrankPadicValInt q (u ^ G)
def DepStdCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤
      K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), ValH R q m ∧ NormFinrankDepCond K q M ∧ ∀ ω ∈ rkBd7,
      R.RampProfiles q ω
def DepPrimesCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (q : Nat.Primes) (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ)
      (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
    SgSm Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) →
  SgSm Z pt (powNeZero (depAux_8 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def DepPrimesCond_4 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → R.DepLamCond q m ∧
  (∀ g : sgEquiv, saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.mvPEqEval q m) (R.mvPEqEval q m) ≤ m * (3 * K.erA 60)) ∧
  LogDistCond K q (R.mvPEqEval q m)
def DepPrimesCond_2 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ) (g : sgEquiv),
  saMvP (submodAux_21 g R.Z) (eNNRealId (powNeZero (depAux_8 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
          K.S.LeadInlCarrier R.I R.F g (10 * K.π) 1
def ExplicitInequalitiesCond : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.natNeEval2 q).b T (R.mvPEqEval q m) ≤
      K.erA 11 * K.J * radius T.negShift + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def DepPrimesCond_5 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
  K.S.SubgroupEquivBoxPminData R.I (fun y => -A.logAux_2 q (R.mvPEqEval q m) y) (fun l : Fin K.j₀ => R.h l) (K.erA 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.erA 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def DepPrimesCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      LamMatrixCond_2 K q (R.mvPEqEval q m) R.F
def DepPrimesCond_7 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      DepMatrixCond_5 K q (R.mvPEqEval q m) R.F (logLeRk2 K dep ∘ algMap K dep τ)
def DepPrimesCond_9 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      SubgroupEquivLogCond K q (fun l => m * rangeInc K τ l) (R.mvPEqEval q m) R.F
def DepPrimesCond_6 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m → ∀ ω : ι → ℝ≥0,
      (∀ l, ω l = τ l ∨ ω l = 0) → R.RampProfiles q ω →
  MatrixDepCond K q (R.mvPEqEval q m) R.F ω (R.sub19 q m ω)
def DepPrimesCond_8 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : sgEquiv), (∀ l, ω l ≠ τ l → z l = 0) →
  saMvP (submodAux_21 g R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π →
          Real.log (q : ℕ) * dist (g • R.sub19 q m ω) (R.sub19 q m ω) ≤ K.erA 10 * K.J
def DepPrimesCond_10 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauDep K dep τ → ∀ (R : DepSmDep K dep τ) (q : Nat.Primes) (m : ℕ), ValH R q m →
      (∀ l, τ l * K.J ≤ (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInc K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → sgEquiv, mv 0 = 1 ∧
  ∀ z, ExpLogCond K q (fun l => m * rangeInc K τ l) 2 z →
    saMvP (submodAux_21 (mv z) R.Z) (eNNRealId (dep11 K dep τ z) R.Z) K.π ∧
            saMvP (submodAux_21 (mv z) R.F) (eNNRealId (matrixDep_3 K dep z) R.F) K.π
def DepStdCond_3 : Prop := ∀ {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDep A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauDep K dep τ → ∀ (rkBd7 : List (ι → ℝ≥0)) (M : A.psIdl), rkBd7.length ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J →
  ∃ a : DepPrimesMatrixDepData K dep τ, NormFinrankDepCond K a.q M ∧ ∀ ω ∈ rkBd7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralEqLogCond_2 ω

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M19092 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId topBot SmLiftH)
open Arithmetic.E.UFRep (dep3 DepCond_2)
open Arithmetic.G (InrD mat2)

class IntMetricSpaceMulActionDepClass (σ : Type) where
  int : σ → Bool

variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : IntMetricSpaceMulActionDepClass (mat2 dep) := ⟨Prod.snd⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

/- P.M35333 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSubCond_4 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepCondNorm q a U U' ∧ A.B.indepCondNorm q a U U' ≤ logNorm a * RLat.rel U U'

def PrimesSubCond_12 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepCondNorm q a U hGt_10 ≤ A.B.indepCondNorm q a U U' + A.B.indepCondNorm q a U' hGt_10

def PrimesSubCond_5 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.indepCondNorm q a (U ⊔ U') V ≤ A.B.indepCondNorm q a U V + A.B.indepCondNorm q a U' V + A.B.boundCondPrimesLog q U U' ∧
    A.B.indepCondNorm q a V (U ⊓ U') ≤ A.B.indepCondNorm q a V U + A.B.indepCondNorm q a V U' + A.B.boundCondPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RLat.rel U U' - A.B.indepCondNorm q a U U' ≤ A.B.boundCondPrimesLog q U U'

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def InjectiveSupportMonomCond : Prop :=
  ∀ (A : SmMask) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.IsFinGenerated (z v) ∧ BinFm.IntStep (z v) R) → Nonempty (A.MvPBall k R H N z)

def LogFinrankLogCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z) (s : A.psIdl),
      (∀ v, s ≠ N v) →
    A.FamInter (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * varLocalHeight s + 2 * (k * R) * logFinrank_2 A.F +
      logAux_6 2000 k R H) (C.rHBd s)

def PrimesBelowCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z),
    ∃ (f : A.PrA → ℝ) (g : Nat.Primes → ℝ), A.BelowA f g ∧
    PrimePadicValNatCond g (2 * (k * R) * (∑ v, A.D (z v) + logAux_6 2000 k R H)) ∧ ∀ (P : A.PrA) (s : A.psIdl),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.reduceFil P (C.rHBd s))
        (evalE7 P.1 (fun v => oneCl (N v : ZMod P.1)) (fun v => A.reduceFil P (z v))
                 (onePointSubfield_2 (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def LogCond_7 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.rHBd u) ≤ ∑ v, A.D (z v) +
      Real.log u * (radius (C.rHBd u).negShift * (∑ v, radius (z v).negShift - radius (C.rHBd u).negShift)) +
          (k + 1) * log7 2000 k R H

def PrimesLogCond_5 : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCond g (∑ v, A.D (z v) + logAux_6 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd 0))
        ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.rHBd ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def PrimesStepCond : Prop :=
  ∀ (A : SmMask) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPBall k R H N z)
      (q : Nat.Primes) (s u : A.psIdl)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepCondNorm q (u ^ G) ((C.rHBd 0).step a) ((C.rHBd s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.rHBd 0) + logAux_6 2000 k R H

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end
end

/- P.M62652 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms

def PrimesSubCond_11 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.grpOver ℓ (U ⊓ U') =
      A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U'

def SubSummableCond : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.SubBotBotCases U → A.SubBotBotCases U' →
    (∀ ℓ : Nat.Primes, (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ U U'

def PrimesSubCond_16 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.SubBotBotCases U →
      A.SubBotBotCases U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ A.B.boundCondPrimesLog q U U'

def PrimesSubCond_15 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.relReal2 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F *
        RLat.rel U U'

def PrimesSubCond_13 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.relReal2 ℓ a (U ⊔ U') V ≤ A.B.relReal2 ℓ a U V + A.B.relReal2 ℓ a U' V + A.B.locJoinDefect ℓ U U'

def PrimesSubCond_14 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    A.B.relReal2 ℓ a V (U ⊓ U') ≤ A.B.relReal2 ℓ a V U + A.B.relReal2 ℓ a V U' + A.B.locJoinDefect ℓ U U'

def PrimesSubCond_18 : Prop :=
  ∀ (A : SmMask) (ℓ : Nat.Primes) (a : A.psIdl) (U U' : A.M.Sub Unit), a ≠ 0 → A.SubBotBotCases U → A.SubBotBotCases U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U' ≤
      A.B.relReal2 ℓ a U U' + A.B.locJoinDefect ℓ U U'

def NumFieldPrimesCond_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    logNorm a = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    normFinrankPadicValInt q a = ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def ArithAllDegreesFormCond_54 : Prop := PrimesSubCond_15 → NumFieldPrimesCond_4 → PrimesSubCond_4

def ArithAllDegreesFormCond_68 : Prop := PrimesSubCond_13 → PrimesSubCond_14 → PrimesSubCond_18 → NumFieldPrimesCond_4 → PrimesSubCond_16 →
    PrimesSubCond_5

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open Arithmetic.AllDegreesForm.ColumnAxioms

theorem assembleAux (assemble : ArithAllDegreesFormCond_54) (le : PrimesSubCond_15) (errCond : NumFieldPrimesCond_4) :
    PrimesSubCond_4 :=
  assemble le errCond

theorem assembleSup (assemble : ArithAllDegreesFormCond_68) (matrixMapOne : PrimesSubCond_11) (summable : SubSummableCond)
    (hMap_306 : SubSummableCond → PrimesSubCond_16) (sup : SubSummableCond → PrimesSubCond_13)
    (inf : PrimesSubCond_11 → SubSummableCond → PrimesSubCond_14) (lower : SubSummableCond → PrimesSubCond_18)
    (errCond : NumFieldPrimesCond_4) :
    PrimesSubCond_5 :=
  assemble (sup summable) (inf matrixMapOne summable) (lower summable) errCond (hMap_306 summable)

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem matrixMapOne : PrimesSubCond_11 := by
  intro A ℓ U U'
  have h := A.B.grpOverE ℓ (1 : Matrix Unit Unit ℤ) U U'
  have hc : matZ A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [SMS.Sub.comapIffVal4] using h

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms

namespace ArithAllDegreesFormCond_68

theorem logBound_173 (s : Finset Nat.Primes) {f g : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * g ℓ :=
  Finset.sum_le_sum fun ℓ _ =>
    mul_le_mul_of_nonneg_left (h ℓ) (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))

end ArithAllDegreesFormCond_68

open ArithAllDegreesFormCond_68 in
/-- 用线性估计证明条件 ArithAllDegreesFormCond_68。 -/
theorem supInf : ArithAllDegreesFormCond_68 := by
  intro sup inf lower errCond hMap_306 A q a U U' V ha hU hU'
  classical
  set s := (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q with hs
  have hq : q ∉ s := Finset.notMem_erase q _
  have hidx := hMap_306 A q U U' s hU hU' hq
  have hlen : ∀ W W', A.B.indepCondNorm q a W W' = ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a W W' :=
      fun W W' => by
    simp only [NumFieldPrimesPlaceDegData.indepCondNorm, hs]
  refine ⟨?_, ?_, ?_⟩
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a (U ⊔ U') V ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U V + ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U' V +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => sup A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have key : ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V (U ⊓ U') ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V U + ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a V U' +
          ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact logBound_173 s fun ℓ => inf A ℓ a U U' V ha hU hU'
    rw [hlen, hlen, hlen]
    linarith
  · have primeCond_24 := (errCond A.F q a ha).2
    have key : normFinrankPadicValInt q a * RLat.rel U U' ≤
        ∑ ℓ ∈ s, Real.log ℓ * A.B.relReal2 ℓ a U U' + ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' := by
      rw [primeCond_24, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (lower A ℓ a U U' ha hU hU')
        (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    rw [hlen]
    linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end
end

namespace APF.GeoPlace

/-- 满秩条件下，最大子空间的局部实现是基准格。 -/
theorem realizeTop {L : Type} [CRL L] (v : GeoPlace L) : v.realize ⊤ = v.T.o :=
  CSys.ClCmp.subE2 (T := v.T) (𝔏 := L) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩

end APF.GeoPlace

/- P.M85545 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSubgroupEquivCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (g : sgEquiv) (n : A.X q),
      (∀ T, A.SubBotBotCases T → A.poly2 q (g • n) (A.cardPos2 g T) = A.poly2 q n T) ∧
    ∀ y, A.IsFinGenerated y → A.logAux_2 q (g • n) (g • y) = A.logAux_2 q n y

def PrimesIntegralEqCond_5 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n n' : A.X q), (A.natNeEval2 q).intE n = 0 → (A.natNeEval2 q).intE n' = 0 →
    (∀ T, |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o

def PrimesSubCond_6 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natNeEval2 q).intE n = 0 →
    A.logAux_2 q n (x • L2F.ofLatEl T) = -(x * A.poly2 q n T)

def PrimesIntegralEqCond_4 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natNeEval2 q).intE n = 0 → 1 ≤ R →
      A.IsFinGenerated y →
    A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    A.logAux_2 q n (APF.RMA.box y z) ≤ A.logAux_2 q n y + A.logAux_2 q n z + 2000 * R * Real.log (2 * R)

def PrimesSubCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases T → 0 ≤
      A.B.boundCondPrimesLog q S T ∧
    A.poly2 q n S + A.poly2 q n T + A.B.boundCondPrimesLog q S T ≤ A.poly2 q n (S ⊔ T) + A.poly2 q n (S ⊓ T) + 4

def PrimesIntegralEqCond_3 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natNeEval2 q).intE n = 0 →
      A.IsFinGenerated y →
    BinFm.IntStep y R → 0 < L → A.FamInter (R + L) (A.D y) (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
    (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
        Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logAux_2 q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - A.logAux_2 q n y ≤ L * A.poly2 q n (y.step l)

def PrimesMatrixCond_6 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (x Θ T : A.M.F), (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval x) + cPair T.negShift Θ.negShift -
    radius T.negShift * √(2 * A.B.matrixSupportMonom q Θ x) ≤ (A.natNeEval2 q).b T ((A.natNeEval2 q).isUnitIffEval (APF.RMA.box x Θ))

def PrimesSupportMonomCond_2 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.IsFinGenerated w → A.IsFinGenerated Θ →
      BinFm.IntStep w R →
    BinFm.IntStep Θ R → 0 < N →
    A.B.matrixSupportMonom q (m • Θ) (m • w) ≤ m *
        (A.B.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M40766 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.RealDep.LamLowDepData
open APF

variable {A : SmMask} {n : ℕ} {K : RealDep A n} (h : K.LamLowDepData)
include h

theorem leTransOnePosLe : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.hLe_4
theorem leTransOnePosLe_2 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.leTransOnePosLe
theorem starPos : (0 : ℝ) < K.Q := one_pos.trans_le h.leTransOnePosLe_2
theorem addBoundPowPosLe : (n : ℝ) ≤ K.Q := by exact_mod_cast h.addBd6
theorem powBd2 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.starPos i
theorem oneLeLam (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.leTransOnePosLe_2
theorem relLe {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.leTransOnePosLe_2 hij
theorem powLeF {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.leTransOnePosLe (h.powBd2 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.relLe hij
theorem powBoundAux_13 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.powLeF hij
theorem oneLePow (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.oneLeLam i
theorem oneBound_6 : 1 ≤ K.J := (h.oneLeLam 60).trans h.hJBound
theorem valuePos_3 : 0 < K.J := one_pos.trans_le h.oneBound_6
theorem lamBound_3 : 1 ≤ K.lam := (h.oneLeLam 60).trans h.powBd15
theorem lamStrictBd : 0 < K.lam := one_pos.trans_le h.lamBound_3
theorem powBoundAux_20 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.powBd2 j) (h.powBd2 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.powLeF hij) hx
theorem powEq_15 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.powBd2 a).ne'
  have h₂ := (h.powBd2 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem lamEq_4 (i : ℕ) : K.erA i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem lamEq_3 : K.erA 0 = K.lam := by rw [lamEq_4, pow_zero, div_one]
theorem valPos4 (i : ℕ) : 0 < K.erA i := div_pos h.lamStrictBd (h.powBd2 i)
theorem powLeLeOneInvPosLe {i j : ℕ} (hij : i ≤ j) : K.erA j ≤ K.erA i :=
  div_le_div_of_nonneg_left h.lamStrictBd.le (h.powBd2 i) (h.relLe hij)
theorem mulBoundAux_6 {i j : ℕ} (hij : i < j) : 100 * K.erA j ≤ K.erA i := h.powBoundAux_20 h.lamStrictBd.le hij
theorem powEq_4 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.erA j = K.erA i :=
  h.powEq_15 _ e
theorem addEq_58 (i : ℕ) : K.Q * K.erA (i + 1) = K.erA i := by
  simpa using h.powEq_4 (a := 1) (i := i) rfl
omit h in
theorem mulEqLam (i j : ℕ) : K.erA i * K.erA j = K.erA (i + j) * K.lam := by
  simp only [lamEq_4, pow_add]
  ring
theorem oneBound_7 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.erA i :=
  le_trans ((one_le_div (h.powBd2 60)).2 h.powBd15) (h.powLeLeOneInvPosLe hi)
theorem valuePos_8 : 0 < K.L := div_pos h.valuePos_3 (h.powBd2 13)
theorem powEq_14 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.powBd2 13).ne'
omit h in
theorem mulEqAdd_2 (i : ℕ) : K.L * K.erA i = K.erA (i + 13) * K.J := by
  simp only [lamEq_4, RealDep.L, pow_add]
  ring
theorem oneBound_26 : K.S.algIndepEqZero ≤ 1 := h.tr.1.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
theorem levelLeOne : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.powBd2 60)).2 (h.oneLeLam 60))
theorem valuePos_12 : 0 < K.D₀ := h.valuePos_3.trans_le h.low.2.2.1
theorem leMulOfOneLeLeftMulLeMulOfNonnegLe : K.S.lamBinEntropy_2 ≤ K.μ := (le_mul_of_one_le_left h.lamBinEntropy_2.1 (h.oneLeLam 20)).trans
    h.lamBinEntropy_2.2.1
theorem valueNonneg_10 : 0 ≤ K.μ := h.lamBinEntropy_2.1.trans h.leMulOfOneLeLeftMulLeMulOfNonnegLe
theorem powLeMul_9 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.valuePos_12.le (h.lamBound_3.trans h.low.2.2.2))
      (h.powBd2 20).le).trans
    h.lamBinEntropy_2.2.2
theorem powBoundAux_83 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.powBd2 20).le).trans h.powLeMul_9).trans
    (mul_le_of_le_one_left h.valueNonneg_10 h.levelLeOne)
theorem oneBound_22 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.oneLeLam 20) h.oneBound_6).trans
    h.powBoundAux_83
theorem xLtCard {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.logBd
theorem matrixZModEqPow : 1 ≤ K.ρ := by exact_mod_cast h.lamBound_3.trans h.low.2.2.2
omit h in
theorem sigEq_2 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.hValueNonneg_3
theorem lamLeSig : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.lamStrictBd
  obtain ⟨h₁, h₂⟩ := h.zilberHeights
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem sigPosAux : 0 < K.sig := lt_of_lt_of_le (by linarith [h.lamStrictBd]) h.lamLeSig.1
theorem mulLeLam : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.addBoundPowPosLe h.zilberHeights.2 K.S.hValueNonneg_3 h.starPos.le
    _ = _ := by ring
theorem mulBoundAux_13 : K.erA 4 ≤ (⌈K.erA 4⌉₊ : ℝ) ∧ (⌈K.erA 4⌉₊ : ℝ) ≤ 2 * K.erA 4 ∧ 0 < ⌈K.erA 4⌉₊ ∧
    ⌈K.erA 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.valPos4 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.valPos4 4).le, h.oneBound_7 (i := 4) (by norm_num)]
  · exact ((h.powLeLeOneInvPosLe (Nat.zero_le 4)).trans_eq lamEq_3).trans h.low.2.2.2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA.RealDep.LamLowDepData
end
end

/- P.M99862 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm

def matrixAux_261 {R : Type} [CommRing R] (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 1]

def subAux_80 {A : SmMask} {k : ℕ} (E : A.B.SuppDeg k) (s : A.psIdl) (e : ℕ) : A.M.Sub (Fin e) :=
  (E.sections e).map (mvPolyFractionRing (symMat (matrixAux_261 s) e))

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end
end

/- P.M96749 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def LogLog : Prop :=
  ∀ (A : SmMask) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R → BinFm.IntStep z R →
    PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y z) (A.D y + A.D z - A.D (APF.RMA.box y z) + 2000 * R * Real.log (2 * R)) ∧
    A.BelowA (fun P => dist (A.reduceFil P (APF.RMA.box y z)) (APF.RMA.box (A.reduceFil P y) (A.reduceFil P z)) ^ 2)
        (fun ℓ => 8 * R * A.B.scalarIm ℓ y z) ∧
    A.BelowA (fun P => cPair (A.reduceFil P y) (A.reduceFil P z) - cPair y z) (fun ℓ => 4 * R * A.B.scalarIm ℓ y z)

def SubBelowCond : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.SubBotBotCases U → A.SubBotBotCases U' →
    PrimePadicValNatCond (fun ℓ => A.B.locJoinDefect ℓ U U') (4 - A.idlEqP U - A.idlEqP U') ∧
    A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊔ U') ∧ A.idlEqP U + A.idlEqP U' - 4 ≤ A.idlEqP (U ⊓ U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U'))
        (fun ℓ => A.B.locJoinDefect ℓ U U')

def SupportMonomStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ) (l : ℤ), A.IsFinGenerated y → BinFm.IntStep y R → -A.idlEqP (y.step l) ≤ A.D y

def SupportMonomDerivationCond : Prop :=
  ∀ (A : SmMask) (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFinGenerated y → BinFm.IntStep y R → A.FamInter R (A.d₀.D y) (A.B.derivationAux_8 y)

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M53901 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SubBelowCond_2 : Prop :=
  ∀ (A : SmMask) (U U' : A.M.Sub Unit), A.SubBotBotCases U → A.SubBotBotCases U' →
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') ∧
    A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U')

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M46197 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubBelowCond_2

theorem mat150 (K : Type) [CommRing K] :
    matZ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
  ext i (j | j) <;> simp

theorem matNe (A : SmMask) (P : Nat.Primes) {U U' : A.M.Sub Unit} (h : A.SubBotBotCases U) (h' : A.SubBotBotCases U') :
    A.B.localReal P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ := by
  have sum := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') (SMS.GeneratedBy.dirSubmodules h h')
  have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
  intro htop
  exact ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])

theorem matrixEqRel_4 (A : SmMask) (P : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localReal P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') =
      (A.B.pl P).T.rel (A.B.grpOver P (U ⊔ U')) (A.B.grpOver P U ⊔ A.B.grpOver P U') := by
  rw [NumFieldPrimesPlaceDegData.localReal, mat150, SMS.Sub.directSumSubmsId, A.B.realize_directSum, SMS.Sub.directSumSubmsId]
  simp only [SMS.Sub.matEqS]

theorem polynomialEqEqFinrankBound_2 (A : SmMask) (P : A.PrA) (U U' : A.M.Sub Unit) :
    RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U') =
      ((A.rkBd P).M.rel (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')).toReal := by
  have le : A.polyE P U ⊔ A.polyE P U' ≤ A.polyE P (U ⊔ U') := (A.polyE P).mono.le_map_sup U U'
  rw [FMS.subE3 le, FMS.relEqSub le]

theorem polynomialEqEq_30 (A : SmMask) (P : A.PrA) (U U' : A.M.Sub Unit) :
    RLat.rkDist (A.polyE P (U ⊓ U')) (A.polyE P U ⊓ A.polyE P U') =
      RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U') := by
  have le₁ : A.polyE P U ⊔ A.polyE P U' ≤ A.polyE P (U ⊔ U') := (A.polyE P).mono.le_map_sup U U'
  have le₂ : A.polyE P (U ⊓ U') ≤ A.polyE P U ⊓ A.polyE P U' := (A.polyE P).mono.map_inf_le U U'
  rw [RLat.supInfCommEq, FMS.subE3 le₁, FMS.subE3 le₂]
  have above := RLat.val_sup_add_val_inf U U'
  have below := RLat.val_sup_add_val_inf (A.polyE P U) (A.polyE P U')
  simp only [FMS.subCardEq, A.finrankBoundPolynomialIdentity] at above below ⊢
  linarith

theorem infLeHt (A : SmMask) {U U' : A.M.Sub Unit} (h : A.SubBotBotCases U) (h' : A.SubBotBotCases U') (P : Nat.Primes)
    (s : Finset (A.psIdl →+* WittVectorSubfieldCarrier P)) :
    ∑ τ ∈ s, RLat.rkDist (A.polyE ⟨P, τ⟩ (U ⊔ U')) (A.polyE ⟨P, τ⟩ U ⊔ A.polyE ⟨P, τ⟩ U') ≤ A.dim * A.B.locJoinDefect P U U' := by
  have bound := A.B.polyIdBd P s (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U')
  have fin := matNe A P h h'
  rw [← NumFieldPrimesPlaceDegData.localReal] at bound
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FMS.relNe _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    matrixEqRel_4] at real
  simp only [mat150, SMS.Sub.directSumSubmsId, A.B.poly3, SMS.Sub.matEqS] at real
  rw [Finset.sum_congr rfl fun τ _ => polynomialEqEqFinrankBound_2 A ⟨P, τ⟩ U U']
  exact real

end SubBelowCond_2

open SubBelowCond_2 in
theorem supBelow : SubBelowCond_2 := by
  intro A U U' h h'
  have sup : A.BelowA (fun P => RLat.rkDist (A.polyE P (U ⊔ U')) (A.polyE P U ⊔ A.polyE P U')) (fun ℓ => A.B.locJoinDefect ℓ U U') :=
    ⟨fun P => by simp only [polynomialEqEqFinrankBound_2]; exact ENNReal.toReal_nonneg, infLeHt A h h'⟩
  refine ⟨sup, ?_⟩
  simpa only [polynomialEqEq_30] using sup

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
end

/- P.M05817 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

variable {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A₀ F)

private theorem relNeTop (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0)
    (U U' : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelEdist.relBd _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top

private theorem addBound_429 (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U U' hGt_10 : B.M.Sub Unit) :
    B.relReal2 ℓ a U hGt_10 ≤ B.relReal2 ℓ a U U' + B.relReal2 ℓ a U' hGt_10 := by
  unfold NumFieldPrimesPlaceDegData.relReal2
  set o := B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o
  have hsup : (B.pl ℓ).T.rel (B.grpOver ℓ U' ⊔ o) (B.grpOver ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) := by
    have h := RelEdist.relLeReal (B.pl ℓ).T.toMSys (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) o
    rwa [sup_assoc, sup_idem] at h
  have hle : (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ hGt_10 ⊔ o) ≤
      (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ U' ⊔ o) + (B.pl ℓ).T.rel (B.grpOver ℓ U') (B.grpOver ℓ hGt_10 ⊔ o) :=
    (RelEdist.relBd2 _ _ (B.grpOver ℓ U' ⊔ o) _).trans (add_le_add le_rfl hsup)
  rw [← ENNReal.toReal_add (relNeTop B ℓ ha U U')
      (relNeTop B ℓ ha U' hGt_10)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨relNeTop B ℓ ha U U', relNeTop B ℓ ha U' hGt_10⟩) hle

theorem unfoldSumAddDistrib : PrimesSubCond_12 := by
  intro A q a U U' hGt_10 ha
  unfold NumFieldPrimesPlaceDegData.indepCondNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (addBound_429 A.B ℓ ha U U' hGt_10) (Real.log_natCast_nonneg _)

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M92178 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomDerivationCond

variable (A : SmMask)

theorem derivationEqStep (y : A.A₀.M.F) (a : ℝ) : (A.B.derivationAux_8 y).step a = A.B.ext (y.step a) := rfl

theorem derivationAux_23 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.IsFinGenerated (A.B.derivationAux_8 y) := by
  refine ⟨(hy.1.image A.B.ext).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨y.step a, ⟨a, rfl⟩, rfl⟩
  · rw [derivationEqStep]
    exact A.B.hMap_44 _ (hy.2 a)

theorem derivationAux_60 {y : A.A₀.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.B.derivationAux_8 y) R :=
  ⟨fun a => congrArg A.B.ext (h.1 a), (congrArg A.B.ext h.2.1).trans A.B.ext_top,
    (congrArg A.B.ext h.2.2).trans (L2F.bot2 A.B.ext A.B.hEqAux_11)⟩

theorem derivationEq_59 {y : A.A₀.M.F} (hy : A.A₀.IsFinGenerated y) : A.D (A.B.derivationAux_8 y) = A.d₀.D y := by
  simp only [SmMask.D, ArakDeg.D, SmMask.idlEqP, derivationEqStep]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a =>
      A.dg.hDegEq _ (hy.2 a))

end SupportMonomDerivationCond

theorem derivationDerivationEq : SupportMonomDerivationCond := fun A _ _ hy h =>
  ⟨SupportMonomDerivationCond.derivationAux_23 A hy, SupportMonomDerivationCond.derivationAux_60 A h, (SupportMonomDerivationCond.derivationEq_59 A hy).le⟩

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M63578 -/
section
open MeasureTheory
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SupportMonomStepCond

theorem stepEq_71 {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem iocEqStep {A : SmMask} {y : A.M.F} {R : ℕ} (hl : BinFm.IntStep y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.idlEqP (y.step a) = -A.idlEqP (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [stepEq_71 hl l ha], setIntegral_const]
  simp

end SupportMonomStepCond

theorem stepNegNonneg : SupportMonomStepCond := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.idlEqP (y.step a) := fun a => neg_nonneg.2 (A.sMonNonpos (hy.2 a))
  calc -A.idlEqP (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.idlEqP (y.step a) :=
        (SupportMonomStepCond.iocEqStep hl l).symm
    _ ≤ ∫ a, -A.idlEqP (y.step a) := setIntegral_le_integral (A.intgGtDeg hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [SmMask.D, integral_neg]

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M21912 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SubCond_5 : Prop :=
  ∀ (A : SmMask) (S S' : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases S' →
    A.idlEqP S + A.idlEqP S' + A.B.withZeroMultiplicative S S' - 4 ≤ A.idlEqP (S ⊔ S') + A.idlEqP (S ⊓ S')

def SubSummableCond : Prop :=
  ∀ (A : SmMask) (S S' : A.M.Sub Unit), A.SubBotBotCases S → A.SubBotBotCases S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ S S'

def PrimesSubCond_7 : Prop :=
  ∀ (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.SubBotBotCases S → A.SubBotBotCases S' →
    A.B.grpPrimes q S n + A.B.grpPrimes q S' n - A.B.locJoinDefect q S S' ≤ A.B.grpPrimes q (S ⊔ S') n + A.B.grpPrimes q (S ⊓ S') n

def SubStepCond : Prop :=
  ∀ (A : SmMask) (y : A.M.F) (R : ℕ), BinFm.IntStep y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ), χ ⊥ =
      0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

/- P.M11260 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.Box

def SubCondCond_3 : Prop := SummableNeTopOfTsumNeTopTheory.SubCond_5 ∧ SummableNeTopOfTsumNeTopTheory.SubSummableCond ∧ SubBelowCond_2

end Arithmetic.AllDegreesForm.ColumnAxioms.Box
end
