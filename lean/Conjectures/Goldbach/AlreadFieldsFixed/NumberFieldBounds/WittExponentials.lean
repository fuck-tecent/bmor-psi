import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.HeightTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules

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

/-! 借助阿廷–哈塞指数的整性，在截断维特向量上处理加法与乘法的转换。 在一般位置的维特点上比较格运算前后的秩，控制提升产生的核。 把模素数幂的滤过延拓到维特系数，检验线性运算与行变换的相容性。 -/

/- P.M84160 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily
open APF.ResGeo (PFC ResGG)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def LiesOver (D : ℕ) (x : inrE dep → WittVectorSubfieldCarrier p) (y : ι → WittVectorSubfieldCarrier p) : Prop :=
  ∀ β : inrE dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def MvPolyConstantCoeffCond (π : ∀ N : ℝ, psIdl (PFC p) dep →ₗ[PFC p] DualCarrier p dep (PFC p) N) (e : psIdl (PFC p) dep) (y : ι → WittVectorSubfieldCarrier p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((smDep10 p dep (PFC p) (valLtOne2 T) θ).map (LinearMap.mulLeft (PFC p) e)).map (π N) =
      natEqPoly p dep (PFC p) N (smDep4 dep (PFC p) y (valLtOne2 T) θ)

def MatrixValueZModIntCastData {A : Type} [Ring A] [Algebra (PFC p) A] (D : ℕ) (t : ProjH (WCP.elimInrDep dep) →₀ A)
    (ϱ : psIdl (PFC p) dep →ₐ[PFC p] A) (e : psIdl (PFC p) dep) (x : inrE dep → WittVectorSubfieldCarrier p) : Prop :=
  ∃ J ∈ iteratedPreimage p (PFC p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ iteratedPreimage p (PFC p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def PrimeDepCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → WittVectorSubfieldCarrier p) → psIdl (PFC p) dep, DepSurjDep p dep (PFC p) π e ∧ (∀ y, MvPolyConstantCoeffCond π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (PFC p) A] (D : ℕ) (t : ProjH (WCP.elimInrDep dep) →₀ A), SmBd p (PFC p) t →
      (∀ I (β : inrE dep), p ^ (D + β.1.2 + 1) ≤ domDeg p I β → t I = 0) →
      ∃ ϱ ν, Lift p (PFC p) D t e ϱ ν ∧ ∀ x y, LiesOver D x y → MatrixValueZModIntCastData D t ϱ (χ y) x

def PrimeSubfieldCond_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : MatZeroLocus p Ω j κ) (P : BindD), P.SrLam j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : SACell X D c,
    ∃ m : distLeAdd X P D, ∀ (x : B → WittVectorSubfieldCarrier p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β) → (m.a.G.midFldGt {d}).sub3 (idealSpan m.a.T x) ≤ m.lift (Y a)

section PrimeDepDepthDepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)
structure SubLenAevalEqDepData (y : ι → WittVectorSubfieldCarrier S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, FMS.rank (S.X.M S.P ⊓ Y a ⊔ S.X.psIdl S.P) = FMS.rank (S.X.M S.P ⊓ S.X.Y 0 (eval3 (evalEqZero3 dep T)) 0 a ⊔ S.X.psIdl S.P)
  move : ∃ (x : inrE dep → WittVectorSubfieldCarrier S.p) (e : psIdl (PFC S.p) dep), MvPolyConstantCoeffCond S.h.π e y ∧ MatrixValueZModIntCastData S.ddA S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y a)
def ExpAlgebraMapCond (Z : S.Ω.Sub Unit) (b : Submodule (PFC S.p) (DualCarrier S.p dep (PFC S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (evalEqZero3 dep T).Nonempty ∧ SubLenAevalEqDepData S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P ∧
    b = natEqPoly S.p dep (PFC S.p) S.P.N (smDep4 dep (PFC S.p) y (valLtOne2 T) θ)) ∨ S.Pair Z b
end PrimeDepDepthDepData

def DepDepCondCond_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCond_16 dep (maxAux_22 (sgEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ y T Y θ, (evalEqZero3 dep T).Nonempty → SubLenAevalEqDepData S y T Y →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P))
      (S.subDep t (natEqPoly S.p dep (PFC S.p) S.P.N (smDep4 dep (PFC S.p) y (valLtOne2 T) θ))) ≤ C * S.P.ε * S.X.analyticAtA S.P

def DepDepCondCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCond_16 dep (maxAux_15 (sgEval dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => ExpAlgebraMapCond S (Z a) (b a)) → (y.ForAllA fun a => ExpAlgebraMapCond S (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (PFC S.p) (DualCarrier S.p dep (PFC S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P

def PrimeNeZeroCond_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) (Z' : A' → MSS → ZMod (p ^ n))
  (w' : G.mat2 dep → A' → WittVectorSubfieldCarrier p) (x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p))), ModuleRealization ζ ξ κ l → LocU (fun ω α => Z α ω) →
    IsFrame (Matrix.of w) → LocU (fun ω α => Z' α ω) → IsFrame (Matrix.of w') →
    RLat.val (x.eval (subAux_29 ξ Z w σ)) = RLat.val (x.eval (subAux_29 ξ Z' w' σ))

def PrimeNeZeroCond_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (s : Finset (ι → WittVectorSubfieldCarrier p)), p ≠ 2 → (∀ i, dep i ≤ n) → ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) →
    ∃ (d : CardSubMemH ζ κ (fIff dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : SACell d.midMem D c, ∀ y ∈ s, ∀ x, LiesOver D x y →
      ∀ (T : Finset (inrE dep)) (a : ℝ), (d.midMem.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤
        subAux_29 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), eval3 T, 0, a - c / (p : ℝ) ^ D⟩

def ComparisonConstantDiagonalCond : Prop := DepMaxCond_2 → DepElimInrCond → DepGeneralPositionCond → DepDepCondCond_8
def ComparisonConstantDiagonalCond_2 : Prop := DepDepCondCond_6 → DepDepCondCond_8 → DepDepCondCond_2 → DepDepCondCond_3 → DepMaxCond_2 → DepDepCondCond_4 → DepDepCondCond_5
def ArithCond_53 : Prop := PrimeDepCond_14 → PrimeSubfieldCond_20 → PrimeNeZeroCond_58 → PrimeNeZeroCond_57 → DepDepCondCond_5 →
  DepCardCond_3 comparisonConstantDiagonal

end Arithmetic.AllDegreesForm
end
end

/- P.M00784 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def valuationDistinct_6 : G.mat2 dep → G.mat2 dep → WittVectorSubfieldCarrier p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : ResGG p} {n : ℕ}

def subAux_105 (ξ : SubmodZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  subAux_29 ξ E (valuationDistinct_6 dep p) 1 ⟨z, eval3 (evalEqZero3 dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def PrimeNeZeroCond_85 (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
    (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
      saMvP2 x + saMvP2 x' ≤ k →
      |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ Z w σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s

def PrimeNeZeroCond_88 (n k : ℕ) (s : UFRep) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.mat2 dep → MSS → ZMod (p ^ n)) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l →
    LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ relDep_2 ξ E (valuationDistinct_6 dep p) σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) →
      x'.ForAllA (IhCases.SrLam k) → saMvP2 x + saMvP2 x' ≤ k →
      |RLat.rel (subAux_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (subAux_57 ξ E (valuationDistinct_6 dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        relDep_2 ξ E (valuationDistinct_6 dep p) σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤
        1 / k * relDep_2 ξ E (valuationDistinct_6 dep p) σ s
end Constants

def DepConstantFamilyCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.sgEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.maxAux_15 (E.ConstantFamily.sgEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_85 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def DepConstantFamilyCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.ConstantFamily.sgEval dep : ℝ) + 1) * ε ≤ 1 → E.ConstantFamily.maxAux_15 (E.ConstantFamily.sgEval dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : BindD, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.SrLam (fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N)) →
  PrimeNeZeroCond_88 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M02549 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo FMS SMS

namespace PrimeSubfieldCond_20
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}

omit [Fintype B] [DecidableEq B] in
private theorem measurableGt_25 (β : B) : Measurable fun ω : srA B => (ω β).1 := (measurable_pi_apply β).fst

private theorem cellBd2 (X : MatZeroLocus p Ω j κ) (P : BindD) {E F : Set (srA B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.srCl ⊆ F) : X.algIndepEqZero P (X.C.cell E) ≤ X.algIndepEqZero P (X.C.cell F) := by
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hK := hM.diff P.msSetSr2
  rw [SumPoly.rkBdIff, MatZeroLocus.M, MatZeroLocus.smMat5, ← X.C.hCellE _ _ hE hM, ← X.C.hCellE _ _ hF hM,
    ← X.C.hCell2 _ _ (hF.inter hM) hK]
  refine X.C.cellBd (hE.inter hM) ((hF.inter hM).union hK) (Filter.Eventually.of_forall fun ω hω => ?_)
  by_cases hR : ω ∈ P.srCl
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

variable (p) in
private def subringAux_68 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : Set (srA B) :=
  {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetSubring_10 (P : BindD) (D : ℕ) (H : Set (B → ℕ)) : MeasurableSet (subringAux_68 p P D H) := by
  have m : Measurable (MatZeroLocus.mvPEqZero (p := p) P D : srA B → B → ℤ) :=
    Measurable.of_eval fun β => ((measurableGt_25 β).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

variable (p B) in
private def piFinsetRange_4 (P : BindD) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem subringMembership_88 (P : BindD) (D : ℕ) {ω : srA B} (hω : ω ∈ P.srCl) :
    ω ∈ subringAux_68 p P D (piFinsetRange_4 B p P D) := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  have normLeEval : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have hvAux := hω.1 β
    have hx := hω.2 β
    simp only [morGt] at hvAux
    exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.1, hx.2]) hq),
      Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hvAux.2, hx.1]) hq)⟩
  refine ⟨fun β => (MatZeroLocus.mvPEqZero (p := p) P D ω β).toNat, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun β => ?_),
    fun β => ?_⟩
  · have := normLeEval β
    rw [Finset.mem_range, MatZeroLocus.mvPEqZero]
    omega
  · have := normLeEval β
    simp only [MatZeroLocus.mvPEqZero]
    omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem castSubCastNatCast (P : BindD) (D : ℕ) {ω : srA B} {β : B} {h : ℕ} (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) :
    |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [MatZeroLocus.mvPEqZero, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BindD.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D), Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.floor_le ((ω β).1 * (p : ℝ) ^ D), Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

omit [Fintype B] [DecidableEq B] in
private theorem powBoundAux_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ} (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ WittGeo.comapA p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (WittGeo.comapA p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β = d β + c * (p : ℝ) ^ j β := by
    rw [WittGeo.comapA, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

omit [Fintype B] [DecidableEq B] in
/-- 给出 |P.y ω β - WittGeo.comapA p j D d β| 的上界。 -/
private theorem oneLeCastOut (P : BindD) {D s : ℕ} (hs : s ≤ p ^ D) {ω : srA B} {β : B} {h : ℕ} {d : B → ℕ}
    (e : MatZeroLocus.mvPEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - WittGeo.comapA p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have low : (h : ℝ) ≤ WittGeo.comapA p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundAux_448 (j := j) (c := 0) D (l.1.trans (Nat.le_add_right _ _))
  have high : WittGeo.comapA p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : WittGeo.comapA p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [WittGeo.comapA, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (castSubCastNatCast P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;> nlinarith [this.1, this.2]

section Lift
variable {M : FMS.{0} (midCl p)} {c s : ℕ} {w : SubRead M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
private theorem monotoneLift : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CRL.aEqBot (L := g.N.Sub Unit) ((g.logLePow ⊥).trans_eq (by rw [FMS.rank_bot, mul_zero]))
end Lift

private theorem oneBound_117 (X : MatZeroLocus p Ω j κ) (P : BindD) (S : Ω.Sub Unit) : rank (X.algIndepEqZero P S) ≤ 1 := by
  have top : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, probReal_univ]
  have h₁ : rank (S ⊓ X.M P) ≤ rank (⊤ : Ω.Sub Unit) := strictrank.monotone le_top
  have h₂ : 0 ≤ rank (S ⊓ X.smMat5 P) := ENNReal.toReal_nonneg
  rw [SumPoly.rkBdE]
  linarith

private theorem sumEq_180 (T : Finset B) (ω : srA B) : degNeEval (eval3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [WittGeo.degNeEval, WittGeo.eval3, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

section Window
variable {X : MatZeroLocus p Ω j κ} {P : BindD} {D c s : ℕ} {η : ℝ} {w : SubRead (X.FlipH P) j (c + 1)} (g : LiftSubLiftInfCellData w s η)
  (hw : ∀ H : Set (B → ℕ),
    w.G.midFldGt H = X.algIndepEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2}) := by
  refine P.msSetSr2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp P.msSr).sub_const _).abs measurable_const

include hw
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (srA B)} (hF : MeasurableSet F)
    (h : subringAux_68 p P D H ∩ P.srCl ⊆ F) : w.G.midFldGt H ≤ X.algIndepEqZero P (X.C.cell F) :=
  (hw H).trans_le (cellBd2 X P (measurableSetSubring_10 P D H) hF h)

private theorem maxBound_3 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.midFldGt {d} ≤ g.lift (X.algIndepEqZero P (X.C.cell (P.srCl ∩ {ω | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2}))) := by
  refine (g.liftBd d).trans (monotoneLift g (cellBound_4 hw (measurableSetBound d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => oneLeCastOut P hs (e β) (hh β)⟩

private theorem liftLeSub (hs : s ≤ p ^ D) (E : Set (srA B)) (hE : MeasurableSet E) : g.lift (X.algIndepEqZero P (X.C.cell E)) ≤
    g.a.G.midFldGt {d | ∃ ω ∈ E ∩ P.srCl, ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2} := by
  have cover : X.algIndepEqZero P (X.C.cell E) ≤ w.G.midFldGt {h | ∃ ω ∈ E ∩ P.srCl, ∀ β, MatZeroLocus.mvPEqZero (p := p) P D ω β = h β} := by
    rw [hw]
    refine cellBd2 X P hE (measurableSetSubring_10 (B := B) P D _) fun ω hω => ?_
    obtain ⟨h, -, e⟩ := subringMembership_88 (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (monotoneLift g cover).trans ((g.liftLePow _).trans (g.a.G.sSubLe ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => oneLeCastOut P hs (e β) (hd β)⟩

private theorem addBound_510 (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    WittGeo.comapA p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : P.srCl ∩ {ω : srA B | ∀ β, |P.y ω β - WittGeo.comapA p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, opTgt⟩ => ?_
    have h₁ := (abs_le.1 (opTgt β)).1
    have h₂ := (hω.1 β).1
    simp only [BindD.y, morGt] at h₁ h₂
    linarith [(hω.2 β).2]
  have := maxBound_3 g hw hs d
  rw [empty, X.C.cellEqBot, MatZeroLocus.algIndepEqZero, bot5, liftEqSucc g, le_bot_iff, WittGeo.SASupp.midFldGt, WittGeo.SASupp.inlEqSingleEq,
    ComplUnion.subIff8] at this
  exact hd this

/-- 以 g.lift (X.algIndepEqZero P (Y a)) 为上界。 -/
private theorem idealSpanLeLift_4 (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (x : WCP.Pt p B (midCl p)) {T : Finset B} (hT : T.Nonempty) {Y : ℝ → Ω.Sub Unit}
    (hY : ∀ a, (X.Y 0 (eval3 T) 0 a).sub3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D))
    (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T x) ≤ g.lift (X.algIndepEqZero P (Y a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have hM : MeasurableSet (P.sr28 : Set (srA B)) := P.msSetSr
  have hL : MeasurableSet {ω : srA B | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω} :=
    measurableSet_le measurable_const (ms4 _ _)
  have cover : w.G.midFldGt {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ≤
      X.algIndepEqZero P (X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (eval3 T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell (P.sr28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ degNeEval (eval3 T) 0 ω}) := by
      rw [X.one7]
      exact (X.C.hCellE _ _ hM hL).symm
    rw [cut]
    refine cellBound_4 hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - WittGeo.comapA p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h₂ := powBoundAux_448 (j := j) D (hh β)
      have h₃ : P.y ω β ≤ WittGeo.comapA p j D d β + 1 := le_of_mul_le_mul_right (by push_cast at h₂; nlinarith) hq
      simp only [BindD.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 (by linarith)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, sumEq_180]
    linarith
  refine (g.move _ d).trans (monotoneLift g ((ComplUnion.monotoneLLe _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (sub31 _ Unit).mono ((ComplUnion.monotoneLLe _ inf_le_right).trans ((hY _).trans_eq ?_))
  rw [add_sub_cancel_right]

private theorem idealSpanLeLift_3 (u : SACell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algIndepEqZero P S).sub3 (w.U ξ).1 = X.algIndepEqZero P (S.sub3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ) (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittGeo.comapA p j D d β)) :
    (g.a.G.midFldGt {d}).sub3 (idealSpan g.a.T (WCP.wittVec2 p (midCl p) z)) ≤ g.lift (X.algIndepEqZero P (X.Y z (eval3 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (eval3 ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [eval3], X.one7, ← X.C.hCellEqTop]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [sumEq_180] using ha)
    rw [this, MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    exact le_top
  exact idealSpanLeLift_4 g hw u hc hU _ hT (u.pt z T) d a ha
end Window

end PrimeSubfieldCond_20

open PrimeSubfieldCond_20 in
/-- 逐步推得条件 PrimeSubfieldCond_20。 -/
theorem mulPosIffOfPosLeftPos : PrimeSubfieldCond_20 := by
  intro p _ B _ _ j Ω κ X P hP c
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left hP.ε_pos).1 (by linarith [hP.facBd])
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) := by
    have := hP.ε_pos
    have := hP.r_pos
    positivity
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (c + 2)] with D boundedDegree_140 hComputableGt u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  obtain ⟨w, hw, hU⟩ := prLeIcc u P
  obtain ⟨g⟩ := hs _ w
  refine ⟨{
    N := g.N
    a := g.a
    lift S := g.lift (X.algIndepEqZero P S)
    mono := (monotoneLift g).comp (sub31 (X.diffSubsetLe P) Unit).mono
    lift_inf S S' h := by rw [← g.lift_inf, MatZeroLocus.algIndepEqZero, leInfSubmSysEq _ ((Sub.nId _).trans_le h)]
    hLiftEq S := congrArg g.lift (SumPoly.leInfLeLeftEq _ S)
    lift_top := by rw [MatZeroLocus.algIndepEqZero, top6, g.lift_top]
    hLiftBound S := (SumPoly.rkBdE _ S).ge.trans (g.hLiftBound _)
    logLePow S := by
      rw [← SumPoly.rkBdE (X.diffSubsetLe P)]
      refine (g.logLePow _).trans ?_
      nlinarith [oneBound_117 X P S]
    top := addBound_510 g hw (boundedDegree_140.trans pow)
    liftBound_2 := maxBound_3 g hw (boundedDegree_140.trans pow)
    liftLeComap := liftLeSub g hw (boundedDegree_140.trans pow)
    move := idealSpanLeLift_3 g hw u (hComputableGt.trans pow) hU }, ?_⟩
  intro x T Y hT hY d a ha
  exact idealSpanLeLift_4 g hw u (hComputableGt.trans pow) hU x hT hY d a ha

end Arithmetic.AllDegreesForm
end
end

/- P.M04605 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo Arithmetic.E.ConstantFamily
open FMS SMS
open APF.ResGeo (PFC)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)

/-- 逐步推得多元多项式的比较关系。 -/
private theorem depMvPoly_5 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : WCP.inrE dep → WittVectorSubfieldCarrier S.p) (T : Finset ι)
    (homMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤
      θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) :
    (S.oneLeVal t).sub3 (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubmod_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homMove _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (ProbabilityMono.castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [ProbabilityMono.comapEq_17 S d w β, (ProbabilityMono.powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, ProbabilityMono.elimInrE] at ha
  simp only [← ProbabilityMono.aevalEqEq_32, ProbabilityMono.evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem depLeLift_2 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : WCP.inrE dep → WittVectorSubfieldCarrier S.p} {e : WCP.psIdl (PFC S.p) dep}
    (T : Finset ι) (θ : ℝ) (htrAux : MatrixValueZModIntCastData S.ddA S.m.a.T S.h.ϱ e x)
    (homMove : ∀ d (c : ℝ), c ≤ ∑ β ∈ evalEqZero3 dep T, (S.P.A + S.P.Δ - 3 - WittGeo.comapA S.p (fIff dep) S.ddA d β) →
      (S.m.a.G.midFldGt {d}).sub3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y c)) :
    (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T)
        (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map (LinearMap.mulLeft (midCl S.p) e) ≤
      ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (ProbabilityMono.mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := htrAux
  have main := (depMvPoly_5 S h x T homMove ha hJA).trans (ProbabilityMono.liftBound_6 _)
  have small := (ProbabilityMono.logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem depBound_27 {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) {y : ι → WittVectorSubfieldCarrier S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y) (θ : ℝ) :
    S.subDep t (WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T)
        (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ))) ≤
      S.existsAlgIndepOnInjective t (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P) := by
  obtain ⟨x, e, real21, tr, mv⟩ := hY.move
  rw [← real21.2 _ S.cutValuePosLe]
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ le_sup_right (depLeLift_2 S h T θ tr mv hφ)

private theorem depBound_29 {y : ι → WittVectorSubfieldCarrier S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ) ≤
      WCP.natEqPoly S.p dep (PFC S.p) S.P.N (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ') := by
  obtain ⟨x, e, real21, -⟩ := hY.move
  rw [← real21.2 _ S.cutValuePosLe, ← real21.2 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrankEqDep_6 (y : ι → WittVectorSubfieldCarrier S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (WCP.natEqPoly S.p dep (PFC S.p) S.P.N
        (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) θ)) : ℝ) =
      ProbabilityMono.logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [WCP.finrankEqDep, ProbabilityMono.logLeRk]
  simp only [ProbabilityMono.aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ))
    (Set.ext fun a => (ProbabilityMono.ptsIff S _ θ a).symm)

private theorem depBound_28 {y : ι → WittVectorSubfieldCarrier S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : SubLenAevalEqDepData S y T Y)
    (θ : ℝ) : rank (S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P) - rank (S.X.psIdl S.P) ≤
      (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalH (fun β => eval3 (evalEqZero3 dep T) β)
        (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ

/-- 逐步推得条件 ComparisonConstantDiagonalCond。 -/
theorem depWide_2 : ComparisonConstantDiagonalCond := by
  intro depAux_140 encardBoundDep encardBd2 ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  set Z := S.X.M S.P ⊓ Y ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P with hZImpl
  set b := fun c : ℝ => WCP.natEqPoly S.p dep (PFC S.p) S.P.N
    (WCP.smDep4 dep (PFC S.p) y (WCP.valLtOne2 T) c) with hb
  have below : S.subDep t (b θ') ≤ S.existsAlgIndepOnInjective t Z := depBound_27 S h hY θ
  have hIioE : S.subDep t (b θ') ≤ S.subDep t (b θ) :=
    ProbabilityMono.leRflSubmodLe S t (depBound_29 S hY (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t Z) (S.subDep t (b θ')) (S.subDep t (b θ))
  rw [RLat.supInfCommEq _ (S.subDep t (b θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, hb, finrankEqDep_6] at triA
  have len := (abs_le.1 (depAux_140 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.interSubsetLeftEventuallyLELe))).2
  have szZMod := depBound_28 S hY θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β)
    (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (encardBoundDep dep S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := encardBd2 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P = maxAux_28 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P +
      20 * (Fintype.card (WCP.inrE dep) : ℝ) * S.P.ε * S.X.analyticAtA S.P + maxAux_26 (sgEval dep) * S.P.ε * S.X.analyticAtA S.P +
      maxAux_35 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P + 2 * (2 * |C₀| * S.P.ε * S.X.analyticAtA S.P) := by
    simp only [maxAux_22, Arithmetic.E.ConstantFamily.sgEval]; ring
  show _ ≤ maxAux_22 (sgEval dep) C₀ * S.P.ε * S.X.analyticAtA S.P
  rw [split]
  linarith

end Arithmetic.AllDegreesForm
end
end

/- P.M64578 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)

section TruncCarrier
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixMatrix_11 (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) : Matrix (G.mat2 dep) (G.mat2 dep) (WittVectorSubfieldCarrier p) :=
  Matrix.of (G.rkE dep y fun a => Pi.single a 1)

def matrixDep_12 (dep : ι → ℕ) : G.mat2 dep → G.mat2 dep → WittVectorSubfieldCarrier p := fun a => Pi.single a 1
end TruncCarrier

def PrimeNeZeroCond_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittVectorSubfieldCarrier p) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p),
    IsFrame (matrixMatrix_11 dep y) ∧ Matrix.of (G.rkE dep y w) = matrixMatrix_11 dep y * Matrix.of w

def SubmodTendstoCond_2 : Prop := ∀ {α L : Type} [CRL L] (x : sm6 α) (f : α → L2F L) (b : α → ℝ),
  Tendsto (fun ε => RLat.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (RLat.val (x.eval fun a => (f a).step (b a))))

def SubmodLatticeHomCond : Prop := ∀ {α L : Type} [CRL L] (x : sm6 α) (f g : α → L2F L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, RLat.val (Θ u) = RLat.val u) ∧
    x.ForAllA fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  RLat.val (x.eval fun a => (f a).step (b a)) = RLat.val (x.eval fun a => (g a).step (b a))

def PrimeNeZeroCond_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) (σ : ℝ) (x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p))),
    ModuleRealization ζ ξ κ l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) →
    ∃ E : G.mat2 dep → MSS → ZMod (p ^ n), LocU (fun ω α => E α ω) ∧
      RLat.val (x.eval (subAux_29 ξ Z w σ)) = RLat.val (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ))

def PrimeNeZeroCond_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.mat2 dep → MSS → ZMod (p ^ n)) (σ : ℝ) (x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p))),
    ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) → LocU (fun ω α => E' α ω) →
    RLat.val (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ)) = RLat.val (x.eval (subAux_29 ξ E' (matrixDep_12 dep) σ))

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M34622 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP Arithmetic.AllDegreesForm

def PrimeDepCond_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ), WittMod p c → ∃ π : ∀ N : ℝ, psIdl (APF.ResGeo.PFC p) dep →ₗ[APF.ResGeo.PFC p] DualCarrier p dep (APF.ResGeo.PFC p) N,
    DepSurjDep p dep (APF.ResGeo.PFC p) π (dep23 p dep c (APF.ResGeo.PFC p)) ∧
      ∀ y : ι → WittVectorSubfieldCarrier p, MvPolyConstantCoeffCond π (depAux_26 dep c (APF.ResGeo.PFC p) y) y

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M08118 -/
section
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.PPM

private theorem evalBd7 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : sm6 α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem subLeAdd_21 {L : Type*} [Lattice L] [RLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RLat.strictMonotoneLe (inf_le_inf h h')
  linarith [RLat.val_sup_add_val_inf a a', RLat.val_sup_add_val_inf b b']

private theorem subLeAdd {L : Type*} [Lattice L] [RLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := RLat.strictMonotoneLe (sup_le_sup h h')
  linarith [RLat.val_sup_add_val_inf a a', RLat.val_sup_add_val_inf b b']

private theorem tendstoGt_40 {L : Type*} [Lattice L] [RLat L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (minimalPeriodA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (hvAux : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have hupAux := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (hvAux.sub_const (val v₀)))
  simp only [sub_self, add_zero] at hupAux
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupAux ?_ ?_
  · filter_upwards [minimalPeriodA, hv₀] with ε h h' using RLat.strictMonotoneLe (mono h h')
  · filter_upwards [minimalPeriodA, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendstoGtStep_16 {L : Type*} [CRL L] (y : L2F L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have hIsGLBEqBy : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := CRL.isGLBGt (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (RLat.strictMonotoneLe (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := hIsGLBEqBy.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (RLat.strictMonotoneLe (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem lowEval : SubmodTendstoCond_2 := by
  intro α L _ x f b
  have low : ∀ z : sm6 α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact evalBd7 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendstoGtStep_16 (f a) (b a)
  | sup x y hx hy => exact tendstoGt_40 (· ⊔ ·) sup_le_sup subLeAdd_21 (low x) (low y) hx hy
  | inf x y hx hy => exact tendstoGt_40 (· ⊓ ·) inf_le_inf subLeAdd (low x) (low y) hx hy

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M82408 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily
open FMS

namespace DepDepCondCond_5
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem subDepLeMax (depAux_146 : DepDepCondCond_8) (depAux_144 : DepDepCondCond_2) (depAux_143 : DepDepCondCond_3) (S : SrCan dep) (hS : S.P.ε ≤ 1)
    {C₀ : ℝ} {t : inrE dep → ℕ} (ht : S.GeneralPositionA t C₀) {Z : S.Ω.Sub Unit}
    {b : Submodule (midCl S.p) (DualCarrier S.p dep (midCl S.p) S.P.N)} (pair : ExpAlgebraMapCond S Z b) :
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ max (maxAux_22 (sgEval dep) C₀) (maxAux_37 (sgEval dep) C₀) * S.P.ε * S.X.analyticAtA S.P := by
  rcases pair with ⟨y, T, Y, θ, hT, hY, rfl, rfl⟩ | pair
  · exact ⟨⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩,
      (depAux_146 dep C₀ S hS t ht y T Y θ hT hY).trans (analyticAtBound_2 S (le_max_left _ _))⟩
  · exact subDepLeMax_2 depAux_144 depAux_143 dep C₀ S hS t ht Z b pair

end DepDepCondCond_5

/-- 逐步推得条件 ComparisonConstantDiagonalCond_2。 -/
theorem depMax_3 : ComparisonConstantDiagonalCond_2 := by
  intro depAux_141 depAux_146 depAux_144 depAux_143 depAux_140 encardBound_21 ι _ _ dep S hS α Z b x y hx hy
  have hD : maxAux_15 (sgEval dep) = 6 * max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep))) := rfl
  show _ ≤ maxAux_15 (sgEval dep) * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P
  rw [hD]
  set C := max (max (max (maxAux_22 (sgEval dep) (coeffEqF (sgEval dep))) (maxAux_37 (sgEval dep) (coeffEqF (sgEval dep))))
      (maxAux_28 (sgEval dep) (coeffEqF (sgEval dep)))) (maxAux_30 (sgEval dep) (coeffEqF (sgEval dep)))
  obtain ⟨t, ht⟩ := depAux_141 dep S hS
  have encodeBd : ∀ a, ExpAlgebraMapCond S (Z a) (b a) → (S.X.psIdl S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      RLat.rkDist (S.existsAlgIndepOnInjective t (Z a)) (S.subDep t (b a)) ≤ C * S.P.ε * S.X.analyticAtA S.P := fun a pa =>
    have opTgt := DepDepCondCond_5.subDepLeMax depAux_146 depAux_144 depAux_143 S hS ht pa
    ⟨opTgt.1, opTgt.2.trans (analyticAtBound_2 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have addBd58 : ∀ Z', S.X.psIdl S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |rank (S.existsAlgIndepOnInjective t Z') - (rank Z' - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := fun Z' low high =>
    (depAux_140 dep _ S hS t ht Z' low high).trans (analyticAtBound_2 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (encardBound_21 dep _ S hS t ht).trans (analyticAtBound_2 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.analyticAtA S.P)
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) addBd58
    (hx.mono fun a => encodeBd a) (hy.mono fun a => encodeBd a)
  have finrankDim_2 := analyticAtFinrank_2 S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Arithmetic.AllDegreesForm
end
end

/- P.M58151 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP APF.PPM.WCP.RestrictRestrict Arithmetic.AllDegreesForm MvPolynomial

/-- 逐步推得条件 PrimeDepCond_27。 -/
theorem goal_of (h1 : PrimeDepCond_25) (h2 : PrimeDepCond_19) (h3 : PrimeDepCond_18) : PrimeDepCond_27 := by
  intro p _ ι _ _ dep c hc
  choose π₀ hmapAux htrAux using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (APF.ResGeo.PFC p) c hc N hN
  have hgeAux : ∀ N hN τ γ, (smDep9 p dep (APF.ResGeo.PFC p) τ γ).map (π₀ N hN) =
      natEqPoly p dep (APF.ResGeo.PFC p) N (smDep6 p dep (APF.ResGeo.PFC p) τ γ) := fun N hN τ γ => by
    simpa only [smDep9, smDep6, dep30, dep19, not_le] using hmapAux N hN fun w => γ ≤ dep15 p dep τ w
  have hle : ∀ N hN τ γ, (smDep10 p dep (APF.ResGeo.PFC p) τ γ).map (π₀ N hN) =
      natEqPoly p dep (APF.ResGeo.PFC p) N (smDep7 p dep (APF.ResGeo.PFC p) τ γ) := fun N hN τ γ => by
    simpa only [smDep10, smDep7, dep30, dep19, not_le] using hmapAux N hN fun w => dep15 p dep τ w ≤ γ
  have hlt : ∀ N hN, (smDep13 p dep (APF.ResGeo.PFC p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]
    simpa only [smDep13, smDep3, dep30, dep19, not_lt] using hmapAux N hN fun w => dep15 p dep 1 w < N
  have hENNRealEqBy : ∀ (y : Pt p ι (APF.ResGeo.PFC p)) N hN (T : Finset ι) (θ : ℝ),
      ((smDep10 p dep (APF.ResGeo.PFC p) (valLtOne2 T) θ).map
          (LinearMap.mulLeft (APF.ResGeo.PFC p) (depAux_26 dep c (APF.ResGeo.PFC p) y))).map (π₀ N hN) =
        natEqPoly p dep (APF.ResGeo.PFC p) N (smDep4 dep (APF.ResGeo.PFC p) y (valLtOne2 T) θ) :=
    fun y N hN T θ => htrAux N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact linEqDep _ (hlt N hN) ((hgeAux N hN 1 N).trans depEqBot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact hENNRealEqBy _ N hN T θ
  · simp only [dite_eq_left hN]
    exact hgeAux N hN τ γ
  · simp only [dite_eq_left hN]
    exact hENNRealEqBy y N hN T θ

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M95158 -/
section
open Filter Topology
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.PPM

namespace SubmodLatticeHomCond

variable {α L : Type} [CRL L]

theorem evalEq_298 (Θ : LatticeHom L L) (s : α → L) (x : sm6 α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [sm6.eval]
  | sup x y hx hy => simp [sm6.eval, hx, hy]
  | inf x y hx hy => simp [sm6.eval, hx, hy]

theorem evalBoundAux_24 {s t : α → L} (x : sm6 α) (h : x.ForAllA fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [sm6.eval, sm6.ForAllA] using h
  | sup x y hx hy =>
    simp only [sm6.ForAllA] at h
    simpa [sm6.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [sm6.ForAllA] at h
    simpa [sm6.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem forAllData_15 {p q : α → Prop} (x : sm6 α) (h : x.ForAllA p) (hpq : ∀ a, p a → q a) : x.ForAllA q := by
  induction x with
  | atom a => simpa [sm6.ForAllA] using hpq a (by simpa [sm6.ForAllA] using h)
  | sup x y hx hy =>
    simp only [sm6.ForAllA] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [sm6.ForAllA] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end SubmodLatticeHomCond

open SubmodLatticeHomCond in
theorem keyEval_2 (h : SubmodTendstoCond_2) : SubmodLatticeHomCond := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → L2F L), (∀ ε > 0, RLat.val (x.eval fun a => (g a).step (b a)) ≤
      RLat.val (x.eval fun a => (f a).step (b a - ε))) →
      RLat.val (x.eval fun a => (g a).step (b a)) ≤ RLat.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, hvalAux, hallAux⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      evalBoundAux_24 x (forAllData_15 x hallAux fun a ha => (ha (b a)).1)
    rw [← hvalAux, evalEq_298]
    exact RLat.strict.monotone hle
  · obtain ⟨Θ, hvalAux, hallAux⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [evalEq_298]
      exact evalBoundAux_24 x (forAllData_15 x hallAux fun a ha => (ha (b a)).2)
    exact (RLat.strict.monotone hle).trans_eq (hvalAux _)

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M15524 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.PPM Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_80

def isomRel {α : Type} : sm6 α → List α
  | .atom a => [a]
  | .sup x y => isomRel x ++ isomRel y
  | .inf x y => isomRel x ++ isomRel y

theorem forAllDataMembership {α : Type} (x : sm6 α) : x.ForAllA (· ∈ isomRel x) := by
  induction x with
  | atom a => exact List.mem_singleton_self a
  | sup x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩
  | inf x y ih ih' =>
    exact ⟨ih.mono fun _ h => List.mem_append_left _ h, ih'.mono fun _ h => List.mem_append_right _ h⟩

end PrimeNeZeroCond_80

open PrimeNeZeroCond_80 in
theorem depTransport (h₁ : PrimeNeZeroCond_67) (h₂ : SubmodLatticeHomCond) : PrimeNeZeroCond_80 := by
  intro p _ _ W n ζ ξ κ l ι A _ _ _ _ dep Z w σ x hc hZImpl hw
  obtain ⟨E, hE, opTgt⟩ := hc.transport (τ := fun _ : Fin (isomRel x).length => G.mat2 dep) Z (Matrix.of w)
    (fun i => matrixMatrix_11 dep ((isomRel x).get i).y)
    (fun i => G.wt dep ((isomRel x).get i).s ((isomRel x).get i).t) hZImpl hw fun i => (h₁ p dep _ w).1
  refine ⟨E, hE, (h₂ x (fun a => ξ E (matrixMatrix_11 dep a.y) (G.wt dep a.s a.t))
    (fun a => ξ Z (Matrix.of (G.rkE dep a.y w)) (G.wt dep a.s a.t)) (fun a => a.β * σ) ?_).symm⟩
  intro ε hε
  obtain ⟨Φ, -, hΦ, -, -, hn⟩ := opTgt ε hε
  refine ⟨(Φ.app Unit : _), fun u => hΦ Unit u, (forAllDataMembership x).mono fun a ha c => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  have hi := hn i
  rw [← (h₁ p dep ((isomRel x).get i).y w).2] at hi
  exact ⟨hi.1 c, hi.2 c⟩

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M00639 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.E.ConstantFamily Arithmetic.AllDegreesForm

private theorem evalEq_480 {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : sm6 α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', hinf]

/-- 逐点验证条件 PrimeNeZeroCond_73。 -/
theorem depHE (h : PrimeNeZeroCond_67) : PrimeNeZeroCond_73 := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hEImpl
  obtain ⟨g, hg⟩ := ResGeo.LevelLift.algNumsEqConj hE hEImpl
  have hLocEq_60 : (fun α => moveVar g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.DepTight dep (ι → WittVectorSubfieldCarrier p), subAux_29 ξ E' (matrixDep_12 dep) σ a =
      (W.act.hom g).app Unit (subAux_29 ξ E (matrixDep_12 dep) σ a) := by
    intro a
    have frame : IsFrame (Matrix.of (G.rkE dep a.y (matrixDep_12 dep))) := (h p dep a.y (matrixDep_12 dep)).1
    simp only [subAux_29]
    rw [← hLocEq_60, ← hc.matNeZero.zMod_5 E _ _ g hE frame]
    rfl
  have word : x.eval (subAux_29 ξ E' (matrixDep_12 dep) σ) =
      (W.act.hom g).app Unit (x.eval (subAux_29 ξ E (matrixDep_12 dep) σ)) := by
    rw [← evalEq_480 _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.rank_act g Unit _).symm

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M04279 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps
open APF Arithmetic.AllDegreesForm

namespace PrimeNeZeroCond_67
variable {p : ℕ} [Fact p.Prime] {ι A : Type} [Fintype ι] [DecidableEq ι]

theorem matrixEqDep (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) :
    Matrix.of (G.rkE dep y w) = matrixMatrix_11 dep y * Matrix.of w := by
  ext ⟨β, b⟩ a
  cases b <;>
    simp [G.rkE, matrixMatrix_11, Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem depEqOne_3 (dep : ι → ℕ) (y : ι → WittVectorSubfieldCarrier p) : matrixMatrix_11 dep y * matrixMatrix_11 dep (-y) = 1 := by
  refine (matrixEqDep dep y (matrixMatrix_11 dep (-y))).symm.trans ?_
  ext ⟨β, b⟩ a
  cases b <;> simp [G.rkE, matrixMatrix_11, Matrix.one_apply, Pi.single_apply, eq_comm]

end PrimeNeZeroCond_67

theorem matrixAux_226 : PrimeNeZeroCond_67 := by
  intro p _ _ ι A _ _ dep y w
  refine ⟨?_, PrimeNeZeroCond_67.matrixEqDep dep y w⟩
  set N := (matrixMatrix_11 dep y).map (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) with hN
  have hinv : N * (matrixMatrix_11 dep (-y)).map WittVector.constantCoeff = 1 := by
    rw [hN, ← Matrix.map_mul, PrimeNeZeroCond_67.depEqOne_3, Matrix.map_one _ (map_zero _) (map_one _)]
  have := invertibleOfRightInverse N _ hinv
  exact Matrix.linearIndependent_rows_of_invertible N

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M22500 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open APF.PPM.WCP Arithmetic.AllDegreesForm

theorem depSubfield_9 (hF : PrimeDepCond_27) (hL : PrimeDepCond_31) : PrimeDepCond_14 := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exPowInt (p := p)
  obtain ⟨π, hπ, hENNRealEqBy⟩ := hF p dep c hc
  refine ⟨π, dep23 p dep c (APF.ResGeo.PFC p), depAux_26 dep c (APF.ResGeo.PFC p), hπ, hENNRealEqBy, ?_⟩
  intro A _ _ D t ht hCutEqMin
  obtain ⟨ϱ, ν, hl, htrAux⟩ := hL p dep (APF.ResGeo.PFC p) c hc A D t ht hCutEqMin
  exact ⟨ϱ, ν, hl, fun x y hxy => htrAux x y hxy⟩

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end
end

/- P.M16548 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps

theorem depHZ (h₁ : PrimeNeZeroCond_80) (h₂ : PrimeNeZeroCond_73) : PrimeNeZeroCond_58 := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc hZImpl hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc hZImpl hw
  obtain ⟨E', hEImpl, e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hEImpl

end Arithmetic.AllDegreesForm.CMProps
end
end

/- P.M28757 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
open Arithmetic.AllDegreesForm

theorem depSubfieldGoalOf : PrimeDepCond_14 :=
  depSubfield_9 (goal_of (depOut_3 (depSubsingletonOrNontrivial depDepEq_4)) depUnfold_2 depMapProd)
    (depHcoeff (depHcoeff_2 depDepEq_4) depElimInr_3 depRange (depMapProd_2 depDepEq_4) (elimValueValue depDepEq_4))

end Arithmetic.AllDegreesForm.CMProps.DepWittVectorTheory_2
end

/- P.M42632 -/
section
namespace Arithmetic.AllDegreesForm.CMProps

theorem arithmeticAllDegreesForm_61 : Arithmetic.AllDegreesForm.ComparisonConstantDiagonalCond := Arithmetic.AllDegreesForm.depWide_2

end Arithmetic.AllDegreesForm.CMProps
end

/- P.M40226 -/
section
namespace Arithmetic.AllDegreesForm.CMProps

theorem depHZDepTransport : PrimeNeZeroCond_58 :=
  depHZ (depTransport matrixAux_226 (keyEval_2 lowEval)) (depHE matrixAux_226)

end Arithmetic.AllDegreesForm.CMProps
end

/- P.M81070 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.MatAlg

theorem mulPosIffOfPosLeftPos : PrimeSubfieldCond_20 := Arithmetic.AllDegreesForm.mulPosIffOfPosLeftPos

end Arithmetic.AllDegreesForm.CMProps.MatAlg
end

/- P.M69035 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)

def ConstantFamilyComparisonConstant : Prop := DepConstantFamilyCond → DepCardCond_3 E.ConstantFamily.comparisonConstantDiagonal

def ArithAllDegreesFormCond_82 : Prop := PrimeNeZeroCond_58 → DepConstantFamilyCond_2 → DepConstantFamilyCond

def DepPrimeCond : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n)),
  ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) → ∀ (σ : ℝ) (s : UFRep),
    (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) ∧
    (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) ∧
    relDep_2 ξ E (valuationDistinct_6 dep p) σ s = G.relDep s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.UFRep.S dep s (V := ι → WittVectorSubfieldCarrier p) (.c ω γ)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.prodGt2 ζ E σ)

def DepPrimeCond_3 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD) (s : UFRep) (σ : ℝ), ModuleRealization ζ ξ κ l → Nonempty (G.InrD dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (θ : ℝ),
    (G.UFRep.S dep s (.t z T θ)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      d.midMem.M P ⊓ subAux_105 ξ E z T ((evalEqZero3 dep T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P

def DepPrimeCond_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FMS.{0} (PFC p)) (κ : ℝ) (X : MatZeroLocus p Ω (fIff dep) κ) (P : BindD) (D : ℕ) (m : distLeAdd X P D), PrimeDepCond_14 →
  P.SrLam (fIff dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : WittDualLift p (dep := dep) m.a.T D P.N) (χ : (ι → WittVectorSubfieldCarrier p) → psIdl (PFC p) dep),
    (∀ y, MvPolyConstantCoeffCond h.π (χ y) y) ∧ ∀ x y, LiesOver D x y → MatrixValueZModIntCastData D m.a.T h.ϱ (χ y) x

def DepPrimeCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (P : BindD) (s : Finset (ι → WittVectorSubfieldCarrier p)), PrimeSubfieldCond_20 → PrimeNeZeroCond_57 → p ≠ 2 → (∀ i, dep i ≤ n) →
  ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) → P.SrLam (fIff dep) κ →
  ∃ (d : CardSubMemH ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D), ∀ y ∈ s, ∀ x, LiesOver D x y → ∀ T : Finset ι,
    (evalEqZero3 dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ evalEqZero3 dep T, (P.A + P.Δ - 3 - WittGeo.comapA p (fIff dep) D d' β) →
      (m.a.G.midFldGt {d'}).sub3 (idealSpan m.a.T x) ≤
        m.lift (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def DepPrimeCond_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD), PrimeNeZeroCond_58 → ModuleRealization ζ ξ κ l → P.SrLam (fIff dep) κ →
  ∀ (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (a : ℝ), (evalEqZero3 dep T).Nonempty →
    FMS.rank (d.midMem.M P ⊓ subAux_105 ξ E z T a ⊔ d.midMem.psIdl P) =
      FMS.rank (d.midMem.M P ⊓ d.midMem.Y 0 (eval3 (evalEqZero3 dep T)) 0 a ⊔ d.midMem.psIdl P)

def DepPrimeCond_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → WittVectorSubfieldCarrier p), ∃ x : inrE dep → WittVectorSubfieldCarrier p, LiesOver D x y

def DepPrimeCond_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (P : BindD) (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → WittVectorSubfieldCarrier p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → ModuleRealization ζ ξ κ l → LocU (fun ω α => E α ω) →
  ∃ (d : CardSubMemH ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D) (h : WittDualLift p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (evalEqZero3 dep T).Nonempty →
      SubLenAevalEqDepData (G.depAux_50 d ok hCutEqMin h) y T (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def ArithAllDegreesFormCond_81 : Prop := PrimeDepCond_14 → PrimeSubfieldCond_20 → PrimeNeZeroCond_58 → PrimeNeZeroCond_57 → DepPrimeCond_7 →
  DepPrimeCond_4 → DepPrimeCond_2 → DepPrimeCond_6 → DepPrimeCond_8

def DepPrimeCond_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResGG p) (n : ℕ) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (d : CardSubMemH ζ κ (fIff dep) E) (P : BindD) (ok : P.SrLam (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : distLeAdd d.midMem P D)
  (h : WittDualLift p (dep := dep) m.a.T D P.N) (s : UFRep) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p) (a : IhCases ι V),
  DepPrimeCond → DepPrimeCond_3 → ModuleRealization ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.SrLam k →
  (∀ v T θ, a = .t v T θ → (evalEqZero3 dep T).Nonempty → SubLenAevalEqDepData (G.depAux_50 d ok hCutEqMin h) (y v) T
      (subAux_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  ExpAlgebraMapCond (G.depAux_50 d ok hCutEqMin h)
    ((G.UFRep.S dep s (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submodSubfield_13 p dep P.N y a)

def ArithAllDegreesFormCond_80 : Prop := DepPrimeCond_8 → DepPrimeCond → DepPrimeCond_3 → DepPrimeCond_5 → DepDepCondCond_5 → DepConstantFamilyCond_2

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M79608 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)

private theorem evalEq_133 {α L : Type} [Lattice L] {f g : α → L} {x : sm6 α} (h : x.ForAllA fun a => f a = g a) :
    x.eval f = x.eval g := by
  induction x with
  | atom a => exact h
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih h.1) (ih' h.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih h.1) (ih' h.2)

section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private def ArithAllDegreesFormCond_99 {V : Type} [Zero V] (x : G.DepTight dep V) : Prop := x.y = 0 ∧ x.s ≤ x.t

omit [Fintype ι] in
private theorem depAux_102 {V : Type} [Zero V] (s : UFRep) (β : G.InrD dep) : (G.UFRep.dep7 dep s (V := V) β).ForAllA ArithAllDegreesFormCond_99 :=
  ⟨⟨rfl, le_rfl⟩, ⟨rfl, fun _ => zero_le⟩⟩

private theorem depAux_64 {V : Type} [Zero V] (s : UFRep) : (G.UFRep.M dep s (V := V)).ForAllA ArithAllDegreesFormCond_99 := by
  unfold G.UFRep.M
  split
  · exact ⟨rfl, le_rfl⟩
  · refine (sm6.smIffAll _ _ _).2 ⟨depAux_102 s _, fun x hx => ?_⟩
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    exact depAux_102 s β

private theorem depAux_57 {V : Type} [Zero V] (s : UFRep) : (G.UFRep.psIdl dep s (V := V)).ForAllA ArithAllDegreesFormCond_99 := by
  refine ⟨depAux_64 s, (sm6.forAllD _ _ _).2 ⟨⟨rfl, fun _ => zero_le⟩, fun x hx => ?_⟩⟩
  obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨rfl, le_rfl⟩

private theorem depAux_113 {V V' : Type} [Zero V] [Zero V'] (s : UFRep) :
    (G.UFRep.M dep s (V := V)).map (G.DepTight.map fun _ => (0 : V')) = G.UFRep.M dep s (V := V') := by
  unfold G.UFRep.M
  rcases h : (Finset.univ : Finset (G.InrD dep)).toList with _ | ⟨β, l⟩
  · rfl
  · simp only [sm6.map, sm6.submodEq_52, List.map_map]
    rfl

private theorem depAux_112 {V V' : Type} [Zero V] [Zero V'] (s : UFRep) :
    (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map fun _ => (0 : V')) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  show sm6.accCard _ (sm6.inf _ _) = sm6.inf _ _
  rw [sm6.accCard]
  congr 1
  · exact depAux_113 s
  · rw [sm6.smId34, List.map_map]
    rfl

private theorem depAux_130 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UFRep) (f : G.DepTight dep V → L)
    (g : G.DepTight dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UFRep.M dep s (V := V)).eval f = (G.UFRep.M dep s (V := V')).eval g := by
  rw [← depAux_113 (V := V) (V' := V') s, sm6.eval17]
  refine evalEq_133 (sm6.ForAllA.mono (fun x hx => ?_) (depAux_64 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e

private theorem depAux_120 {V V' L : Type} [Zero V] [Zero V'] [Lattice L] (s : UFRep) (f : G.DepTight dep V → L)
    (g : G.DepTight dep V' → L) (h : ∀ a b e, f ⟨0, a, b, e⟩ = g ⟨0, a, b, e⟩) :
    (G.UFRep.psIdl dep s (V := V)).eval f = (G.UFRep.psIdl dep s (V := V')).eval g := by
  rw [← depAux_112 (V := V) (V' := V') s, sm6.eval17]
  refine evalEq_133 (sm6.ForAllA.mono (fun x hx => ?_) (depAux_57 s))
  obtain ⟨y, a, b, e⟩ := x
  obtain ⟨rfl, -⟩ := hx
  exact h a b e
end UFRep

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [DecidableEq ι] in
private theorem zEq_14 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (w : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]

omit [Fintype ι] in
private theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α l
  by_cases h : α = l
  · subst h
    simp [valuationDistinct_6]
  · simp [valuationDistinct_6, h, Ne.symm h]

/-- 分情况证明 K (Function.update v i (v i + c • v j)) 的线性无关性。 -/
private theorem linearIndependentUpdate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (hvAux : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at hvAux ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := hvAux _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := hvAux _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

private theorem updateRowAux {A σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (h : IsFrame M) {α γ : σ} (hNeA : α ≠ γ) (χ : WittVectorSubfieldCarrier p) : IsFrame (M.updateRow α (M α + χ • M γ)) := by
  unfold IsFrame at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linearIndependentUpdate h hNeA _

private theorem matrixValDistinct_2 : IsFrame (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold IsFrame
  have e : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) = fun α => Pi.basisFun (ResGeo.PFC p) (G.mat2 dep) α := by
    funext α l
    by_cases h : l = α
    · subst h
      simp [valuationDistinct_6]
    · simp [valuationDistinct_6, h]
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

private def zRange (z : ι → WittVectorSubfieldCarrier p) (S : Finset (G.InrD dep)) : G.mat2 dep → G.mat2 dep → WittVectorSubfieldCarrier p := fun α =>
  if α.2 = false ∧ α.1 ∈ S then valuationDistinct_6 dep p α + z (G.InrD.submatId α.1) • valuationDistinct_6 dep p (α.1, true)
  else valuationDistinct_6 dep p α

omit [Fintype ι] in
private theorem depEqValDistinct (z : ι → WittVectorSubfieldCarrier p) : zRange z (∅ : Finset (G.InrD dep)) = valuationDistinct_6 dep p := by
  funext α
  simp [zRange]

private theorem univEqRk (z : ι → WittVectorSubfieldCarrier p) : zRange z (Finset.univ : Finset (G.InrD dep)) = G.rkE dep z (valuationDistinct_6 dep p) := by
  funext ⟨β, b⟩
  cases b <;> simp [zRange, G.rkE]

omit [Fintype ι] in
private theorem matrixEq_1224 (z : ι → WittVectorSubfieldCarrier p) {S : Finset (G.InrD dep)} {β : G.InrD dep} (hβ : β ∉ S) :
    Matrix.of (zRange z (insert β S)) = (Matrix.of (zRange z S)).updateRow (β, false)
      (Matrix.of (zRange z S) (β, false) + ((p : WittVectorSubfieldCarrier p) ^ 0 * z (G.InrD.submatId β)) • Matrix.of (zRange z S) (β, true)) := by
  ext ⟨β', b⟩ l
  by_cases h : (β', b) = (β, false)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [zRange, hβ]
  · rw [Matrix.updateRow_ne h]
    cases b
    · have : β' ≠ β := fun e => h (by rw [e])
      simp [zRange, this]
    · simp [zRange]

variable [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}

/-- 用归纳法证明 IsFrame (Matrix.of (zRange z S)) 等条件。 -/
private theorem matrixEq_1009 (hξ : BaseSubmodZModBotData ζ ξ κ) {E : G.mat2 dep → MSS → ZMod (p ^ n)} (hE : LocU fun ω α => E α ω)
    (z : ι → WittVectorSubfieldCarrier p) {s t : G.InrD dep → ℝ≥0} (hst : s ≤ t) (S : Finset (G.InrD dep)) :
    IsFrame (Matrix.of (zRange z S)) ∧
      ξ E (Matrix.of (zRange z S)) (G.wt dep s t) = ξ E (Matrix.of (valuationDistinct_6 dep p)) (G.wt dep s t) := by
  induction S using Finset.induction_on with
  | empty => rw [depEqValDistinct]; exact ⟨matrixValDistinct_2, rfl⟩
  | insert β S hβ ih =>
    rw [matrixEq_1224 z hβ]
    have ne : ((β, false) : G.mat2 dep) ≠ (β, true) := by simp
    refine ⟨updateRowAux ih.1 ne _, ?_⟩
    rw [hξ.mvPDvdEval E _ _ _ _ 0 _ ne hE ih.1 fun m => ?_, ih.2]
    show ∑ j : Fin n, (if m + 0 ≤ (j : ℕ) then (if (j : ℕ) = G.InrD.matDep β then s β else 0) else 0) ≤
      ∑ j : Fin n, (if m ≤ (j : ℕ) then (if (j : ℕ) = G.InrD.matDep β then t β else 0) else 0)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [add_zero]
    split_ifs
    exacts [hst β, le_rfl, le_rfl]
end Frame

section Values
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
  {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ} {E : G.mat2 dep → MSS → ZMod (p ^ n)}

private theorem valuationDistinctEqProdGt_2 (hξ : BaseSubmodZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ) (a b : G.InrD dep → ℝ≥0)
    (e : ℝ) : subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ = G.prodGt2 ζ E σ ⟨0, a, b, e⟩ := by
  unfold subAux_29 G.prodGt2
  rw [zEq_14, zEq_14, matrixEqOne_46]
  beta_reduce
  rw [hξ.base E _ hE]

private theorem finrankEqEqValDistinct (hξ : BaseSubmodZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ) (z : ι → WittVectorSubfieldCarrier p)
    {a b : G.InrD dep → ℝ≥0} (hab : a ≤ b) (e : ℝ) :
    subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ ⟨0, a, b, e⟩ = subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, a, b, e⟩ := by
  unfold subAux_29
  rw [zEq_14, zEq_14, ← univEqRk]
  beta_reduce
  rw [(matrixEq_1009 hξ hE z hab _).2]
end Values

/-- 逐点验证条件 DepPrimeCond_2。 -/
theorem depValEq : DepPrimeCond_2 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P hF hC ok z T a hT
  have hξ := hC.matNeZero
  have hE := d.valE2
  have hB : Nonempty (G.InrD dep) := ⟨hT.choose⟩
  have hMulEqPow_15 : P.ε * P.Δ = P.ε ^ 2 * P.N := by rw [ok.variableChangeEq]; ring
  have hN : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.facBd] : 0 < P.ε ^ 2 * P.N) (sq_nonneg _)
  have hε := ok.ε_pos
  have hLamMembership := ok.cartanMatrixPosDef
  have hq : 0 < P.ε * P.A / P.N := by positivity
  set c := √(P.ε * P.A / P.N) with hc
  have ofRealPosDef : 0 < c := Real.sqrt_pos.2 hq
  have hPowEqSqSqrt_6 : c ^ 2 = P.ε * P.A / P.N := Real.sq_sqrt hq.le
  let s : UFRep := ⟨c, P.ε, ofRealPosDef, hε⟩
  set σ := P.A / c with hσ
  have hDivPosDistinct : σ ≠ 0 := (div_pos hLamMembership ofRealPosDef).ne'
  have hA : P.A = s.A * σ := by
    show P.A = c * (P.A / c)
    field_simp
  have hNsImpl : P.N = s.N * σ := by
    show P.N = P.ε / c * (P.A / c)
    rw [div_mul_div_comm, ← sq, hPowEqSqSqrt_6]
    field_simp
  have hΔ : P.Δ = s.ε * P.N := ok.variableChangeEq
  let x : sm6 (G.DepTight dep (ι → WittVectorSubfieldCarrier p)) :=
    G.UFRep.M dep s ⊓ .atom ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ ⊔ G.UFRep.psIdl dep s
  have SubmodCompletionMeasureCond : (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) = d.midMem.M P :=
    (depAux_130 s (subAux_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsInter.dep25 d hB hA)
  have hEvalEq_4 : (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) = d.midMem.psIdl P :=
    (depAux_120 s (subAux_29 ξ E (valuationDistinct_6 dep p) σ) (G.prodGt2 ζ E σ) (valuationDistinctEqProdGt_2 hξ hE σ)).trans (G.AtomsInter.dep24 d hB hA hNsImpl hΔ)
  have EvalCond_2 : (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) = d.midMem.M P := by
    rw [← SubmodCompletionMeasureCond]
    exact evalEq_133 (sm6.ForAllA.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankEqEqValDistinct hξ hE σ z hab e)
      (depAux_64 s))
  have hEvalEq_37 : (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) = d.midMem.psIdl P := by
    rw [← hEvalEq_4]
    exact evalEq_133 (sm6.ForAllA.mono (fun ⟨y, a, b, e⟩ ⟨hy, hab⟩ => by subst hy; exact finrankEqEqValDistinct hξ hE σ z hab e)
      (depAux_57 s))
  have hFinrankEqEq : (subAux_29 ξ E (G.rkE dep z (valuationDistinct_6 dep p)) σ) ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ = subAux_105 ξ E z T a := by
    simp only [subAux_29, subAux_105, zEq_14, div_mul_cancel₀ a hDivPosDistinct, mul_one]
  have hValDistinctEqAevalEq : (subAux_29 ξ E (valuationDistinct_6 dep p) σ) ⟨0, eval3 (evalEqZero3 dep T), 0, a / σ⟩ = d.midMem.Y 0 (eval3 (evalEqZero3 dep T)) 0 a := by
    rw [valuationDistinctEqProdGt_2 hξ hE σ, G.AtomsInter.mul166 d, div_mul_cancel₀ a hDivPosDistinct]
    congr 1
    funext β
    simp
  have frame : IsFrame (Matrix.of (G.rkE dep z (valuationDistinct_6 dep p))) := by
    rw [← univEqRk]
    exact (matrixEq_1009 hξ hE z (le_refl (0 : G.InrD dep → ℝ≥0)) _).1
  have := hF p W n ζ ξ κ σ l dep E (valuationDistinct_6 dep p) E (G.rkE dep z (valuationDistinct_6 dep p)) x hC hE matrixValDistinct_2 hE frame
  simp only [x, sm6.eval23, sm6.eval20, sm6.atomE, SubmodCompletionMeasureCond, hEvalEq_4, EvalCond_2, hEvalEq_37, hFinrankEqEq, hValDistinctEqAevalEq] at this
  rw [← FMS.subCardEq, ← FMS.subCardEq]
  exact this.symm

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M13408 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def atomSup_2 (y : V → ι → WittVectorSubfieldCarrier p) : sm6 (IhCases ι V) → Finset (ι → WittVectorSubfieldCarrier p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => atomSup_2 y x ∪ atomSup_2 y x'
  | .inf x x' => atomSup_2 y x ∪ atomSup_2 y x'

private theorem sMembership_53 (y : V → ι → WittVectorSubfieldCarrier p) {q : IhCases ι V → Prop} {s : Finset (ι → WittVectorSubfieldCarrier p)} :
    ∀ {x : sm6 (IhCases ι V)}, x.ForAllA q → atomSup_2 y x ⊆ s →
      x.ForAllA fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [atomSup_2])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
  | .inf _ _, hx, hs => ⟨sMembership_53 y hx.1 (fun _ h => hs (by simp [atomSup_2, h])),
      sMembership_53 y hx.2 (fun _ h => hs (by simp [atomSup_2, h]))⟩
end Points

/-- 逐步推得条件 ArithAllDegreesFormCond_80。 -/
theorem hzeroDep : ArithAllDegreesFormCond_80 := by
  classical
  intro hzeroDep_2 hzeroA hvalAux hZModEq_6 hPowEqMatrix ι _ _ dep n k hNeA hDepPos_3 algebraMapAux_179 ε hε hSubMemPow comapAlgebraMap_12 hFinrankEqBy_2 A ρ v₀ σ₀ hA hvAux par
  have hne' : Nonempty (G.InrD dep) := ⟨⟨(hNeA.some, 0), (hDepPos_3 hNeA.some).1⟩⟩
  set b : ℝ := (Fintype.card (WCP.inrE dep) : ℝ)
  have hAddEq_148 : 100 * (b + 1) * ε ≤ 1 := comapAlgebraMap_12
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := Arithmetic.E.ConstantFamily.addLePow_80 (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (hDepPos_3 i).2
  have base : ∀ (d : CardSubMemH ζ (σ ^ 2) (fIff dep) E) (D : ℕ) (m : distLeAdd d.midMem P D) (h : WittDualLift p (dep := dep) m.a.T D P.N),
      relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ = (G.depAux_50 d ok hCutEqMin h).X.analyticAtA (G.depAux_50 d ok hCutEqMin h).P := by
    intro d D m h
    rw [(hzeroA dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ RLat.rel (G.depDepE.dep25 d hne' InrGtCond) (G.depDepE.dep24 d hne' InrGtCond EmptyCarrier hMulEq_53)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin ∅ hp2 hdn hC hU
    let S := G.depAux_50 d ok hCutEqMin h
    have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (WCP.inrE dep) P.N) := hvAux.le.trans intE
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤
      S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · obtain ⟨d, D, m, h, algMap147⟩ := hzeroDep_2 dep p W n ζ ξ (σ ^ 2) l E P ok hCutEqMin (atomSup_2 y x ∪ atomSup_2 y x') hp2 hdn
      hC hU
    let S := G.depAux_50 d ok hCutEqMin h
    have pr : ∀ a : IhCases ι V, (a.SrLam k ∧ ∀ v T θ, a = .t v T θ → y v ∈ atomSup_2 y x ∪ atomSup_2 y x') →
        ExpAlgebraMapCond S ((G.UFRep.S dep ⟨A, ε, hA, hε⟩ (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submodSubfield_13 p dep P.N y a) := fun a ha =>
      hZModEq_6 dep p W n ζ ξ (σ ^ 2) l E d P ok hCutEqMin D m h ⟨A, ε, hA, hε⟩ σ k y a hzeroA hvalAux hC hDepPos_3 InrGtCond EmptyCarrier hMulEq_53 ha.1
        fun v T θ e hT => algMap147 _ (ha.2 v T θ e) T hT
    have key := hPowEqMatrix dep S ((le_of_eq hEmptyCarrierSubring).trans hSubMemPow) (IhCases ι V)
      (fun a => (G.UFRep.S dep ⟨A, ε, hA, hε⟩ (G.ptA (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (subAux_29 ξ E (valuationDistinct_6 dep p) σ)) (submodSubfield_13 p dep P.N y) x x'
      ((sMembership_53 y hx Finset.subset_union_left).mono pr)
      ((sMembership_53 y hx' Finset.subset_union_right).mono pr)
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, hε⟩ * σ = P.N := EmptyCarrier.symm
    simp only [subAux_57, evalSubmodSubfield, sm6.evalId8]
    rw [hPosEq_4, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    change Arithmetic.E.ConstantFamily.maxAux_15 (Arithmetic.E.ConstantFamily.sgEval dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [hEmptyCarrierSubring]
    have hw' : ((saMvP2 x : ℝ) + saMvP2 x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (saMvP2 x : ℝ) + saMvP2 x' := by positivity
    rcases le_or_gt 0 (Arithmetic.E.ConstantFamily.maxAux_15 (Arithmetic.E.ConstantFamily.sgEval dep)) with hC0Aux | hC0Aux
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hC0Aux) hε.le).trans hFinrankEqBy_2
    · have : Arithmetic.E.ConstantFamily.maxAux_15 (Arithmetic.E.ConstantFamily.sgEval dep) * ((saMvP2 x : ℝ) + saMvP2 x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0Aux.le hw0) hε.le
      exact this.trans (by positivity)

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M36422 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (ResGG)

namespace DepPrimeCond

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev endDep (V : Type) [Zero V] : G.DepTight dep Unit → G.DepTight dep V := G.DepTight.map fun _ => (0 : V)

theorem submodEq_71 {α β : Type} (f : α → β) (x : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x l).map f = sm6.sm118 (x.map f) (l.map (sm6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map f)) ih

theorem submodEq_66 {α β : Type} (f : α → β) (x : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x l).map f = sm6.sm45 (x.map f) (l.map (sm6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map f)) ih

variable (dep) (s : UFRep) (V : Type) [Zero V]

theorem depAux_66 : (G.UFRep.M dep s (V := Unit)).map (endDep V) = G.UFRep.M dep s (V := V) := by
  unfold G.UFRep.M
  split
  · rfl
  · rw [submodEq_71, List.map_map]
    rfl

theorem depAux_71 : (G.UFRep.psIdl dep s (V := Unit)).map (endDep V) = G.UFRep.psIdl dep s (V := V) := by
  show sm6.inf (sm6.map _ _) (sm6.map _ _) = _
  rw [depAux_66, submodEq_66, List.map_map]
  rfl

theorem depAux_107 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.UFRep.S dep s (V := Unit) (.c ω γ)).map (endDep V) = G.UFRep.S dep s (V := V) (.c ω γ) := by
  show sm6.sup (sm6.inf (sm6.map _ _) _) (sm6.map _ _) = _
  rw [depAux_66, depAux_71]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.mat2 dep → MSS → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem zEq_14 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]

omit [Fintype ι] [NeZero p] in
theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp [valuationDistinct_6, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem valuationDistinctDep (hc : ModuleRealization ζ ξ κ l) (hE : LocU fun ω α => E α ω) (σ : ℝ) :
    subAux_29 ξ E (valuationDistinct_6 dep p) σ ∘ endDep (ι → WittVectorSubfieldCarrier p) = G.prodGt2 ζ E σ ∘ endDep (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, subAux_29, G.prodGt2, G.DepTight.map]
  rw [zEq_14, zEq_14, matrixEqOne_46, hc.matNeZero.base E _ hE]

end DepPrimeCond
open DepPrimeCond in
theorem depKey : DepPrimeCond := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := valuationDistinctDep hc hE σ
  have hM : (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
    rw [← depAux_66 dep s (ι → WittVectorSubfieldCarrier p), ← depAux_66 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
  have hO : (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
    rw [← depAux_71 dep s (ι → WittVectorSubfieldCarrier p), ← depAux_71 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [relDep_2, G.relDep, hM, hO]
  · rw [← depAux_107 dep s (ι → WittVectorSubfieldCarrier p), ← depAux_107 dep s (ι → ZMod (p ^ n)), sm6.eval17, sm6.eval17, key]

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M41046 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGG p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem eEq_32 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.mat2 dep → M) :
    G.rkE dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.rkE]

omit [Fintype ι] [NeZero p] in
private theorem matrixEqOne_46Local41046 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, valuationDistinct_6, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ} {E : G.mat2 dep → MSS → ZMod (p ^ n)}
  (hξ : BaseSubmodZModBotData ζ ξ κ) (hE : LocU fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem valuationDistinctEqProdGt (s t : G.InrD dep → ℝ≥0) (c : ℝ) :
    subAux_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, s, t, c⟩ = G.prodGt2 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [subAux_29, G.prodGt2, eEq_32, matrixEqOne_46Local41046, hξ.base E _ hE]

private theorem depAux_98 (hB : Nonempty (G.InrD dep)) (s : UFRep) :
    (G.UFRep.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.AtomsInter.sLeDep s _ hB S, G.AtomsInter.sLeDep s _ hB S]
  simp only [G.UFRep.dep7, G.UFRep.intE, sm6.eval20, sm6.atomE, valuationDistinctEqProdGt hξ hE]

private theorem depAux_115 (hB : Nonempty (G.InrD dep)) (s : UFRep) :
    (G.UFRep.psIdl dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subAux_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt2 ζ E σ) := by
  rw [G.UFRep.psIdl, G.UFRep.psIdl, sm6.eval20, sm6.eval20, depAux_98 hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [sm6.smIffEval, List.forall_mem_map, sm6.atomE, G.UFRep.evRange, G.UFRep.intE, valuationDistinctEqProdGt hξ hE]
end Zero

theorem depWeight : DepPrimeCond_3 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.InrD dep => if G.InrD.submatId β ∈ T then (1 : ℝ≥0) else 0) = eval3 (evalEqZero3 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, G.InrD.submatId, h]
  have scale : ((G.sgEval dep T : ℝ) * s.A - θ * s.N) * σ = ((evalEqZero3 dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.AtomsInter.depE3, hA, hN]
    ring
  simp only [G.UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, depAux_98 hC.matNeZero d.valE2 σ hB s,
    depAux_115 hC.matNeZero d.valE2 σ hB s, G.depDepE.dep25 d hB hA, G.depDepE.dep24 d hB hA hN hΔ]
  simp only [subAux_105, subAux_29, G.UFRep.opTgt, weight, scale]

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M99577 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)

private theorem relEq_98 {α L : Type} [Lattice L] [RLat L] {f g : α → L}
    (h : ∀ x : sm6 α, RLat.val (x.eval f) = RLat.val (x.eval g)) (x y : sm6 α) :
    RLat.rel (x.eval f) (y.eval f) = RLat.rel (x.eval g) (y.eval g) := by
  have hxy := h (.inf x y)
  simp only [sm6.eval] at hxy
  simp only [RLat.rel, h x, hxy]

private theorem matrixValDistinct {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] :
    IsFrame (Matrix.of (valuationDistinct_6 dep p)) := by
  unfold IsFrame
  have hrows : (fun α l => (Matrix.of (valuationDistinct_6 dep p) α l).coeff 0) =
      fun α => Pi.basisFun (PFC p) (G.mat2 dep) α := by
    funext α l
    by_cases hl : l = α
    · subst hl; simp [valuationDistinct_6]
    · simp [valuationDistinct_6, hl]
  rw [hrows]
  exact (Pi.basisFun (PFC p) (G.mat2 dep)).linearIndependent

theorem depHmarked : ArithAllDegreesFormCond_82 := by
  intro hF hU ι _ _ dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedImpl hc A ρ v₀ σ₀ hA hv₀ hP p _ _ W ζ ξ σ l B _ _ Z w V y hC hZImpl hw
    hσ hp
  obtain ⟨E, hE, -⟩ := hC.transport (I := Empty) (τ := fun _ => Unit) Z (Matrix.of w) (fun i => i.elim)
    (fun i => i.elim) hZImpl hw (fun i => i.elim)
  have hrel := relEq_98 (fun x => hF p W n ζ ξ (σ ^ 2) σ l dep Z w E (valuationDistinct_6 dep p) x hC hZImpl hw hE
    (matrixValDistinct dep p))
  have hbase : relDep_2 ξ Z w σ ⟨A, ε, hA, hε⟩ = relDep_2 ξ E (valuationDistinct_6 dep p) σ ⟨A, ε, hA, hε⟩ := hrel _ _
  obtain ⟨h1, h2⟩ := hU dep n k hι hDepPos_3 hk ε hε hSubMemPow hmarkedImpl hc A ρ v₀ σ₀ hA hv₀ hP p W ζ ξ σ l E y hC hE hσ hp
  refine ⟨hbase ▸ h1, fun x x' hx hx' hk' => ?_⟩
  rw [hbase]
  convert h2 x x' hx hx' hk' using 3
  exact hrel _ _

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M62314 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC)

theorem depRep : DepPrimeCond_7 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok hCutEqMin
  obtain ⟨π, e, χ, hd, hENNRealEqBy, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, htrAux⟩ := hl _ D m.a.T m.a.rep fun I β => m.evRange hCutEqMin I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.facBd]) ok.ε_pos.le
  have inlInr : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.variableChangeEq]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.hMulBound_2]
  obtain ⟨μ, hμ⟩ := RestrictRight.existsMvPoly_2 (K := PFC p) ν fun β β' =>
    RestrictRight.commute9 m.a.rep (hν.intMem β) (hν.intMem β')
  obtain ⟨b, hb⟩ := RestrictRight.smEqMap (π P.N) {a | finsuppWt p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, hENNRealEqBy, htrAux⟩

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M11310 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)

theorem depMemFilter : DepPrimeCond_5 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P ok hCutEqMin D m h s σ k V y a hZImpl hM hC hDepPos_3 hA hN hΔ ha hY
  cases a with
  | t v T θ =>
    obtain ⟨i, hi⟩ := ha.1
    have hT : (evalEqZero3 dep T).Nonempty := ⟨⟨(i, 0), (hDepPos_3 i).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    refine .inl ⟨y v, T, subAux_105 ξ E (fun j => (WittVector.frobenius)^[dep j - 1] (y v j)) T, θ * P.N, hT,
      hY v T θ rfl hT, ?_, rfl⟩
    exact hM dep p W n ζ ξ κ l E d P s σ hC ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ _ T θ
  | c ω γ =>
    obtain ⟨i, hi⟩ := ha.2.1
    refine .inr (.inr ⟨ω, γ * P.N, ha.1, ⟨⟨(i, 0), (hDepPos_3 i).1⟩, hi⟩, ?_, rfl⟩)
    rw [G.ptA, (hZImpl dep p W n ζ ξ κ l E hC d.valE2 σ s).2.2.2 ω γ]
    exact G.AtomsInter.valMap d ⟨⟨(i, 0), (hDepPos_3 i).1⟩⟩ hA hN hΔ ω γ

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M11345 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)

theorem depHcont_2 : ArithAllDegreesFormCond_81 := by
  intro htargetAux_3 hMod hClosedBallCons argumentAux_19 logNonnegDep logNonnegDep_2 hLen logNonneg_4 ι _ _ dep p _ _ W n ζ ξ κ l E P ok hCutEqMin s hp hDepPos_3 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := logNonnegDep_2 dep p W n ζ ξ κ l E P s hMod argumentAux_19 hp hDepPos_3 hcont hunif ok
  obtain ⟨h, χ, hENNRealEqBy, htrAux⟩ := logNonnegDep dep p W.M κ d.midMem P D m htargetAux_3 ok hCutEqMin
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact hLen dep p W n ζ ξ κ l E d P hClosedBallCons hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := logNonneg_4 dep p D y
    exact ⟨x, χ y, hENNRealEqBy y, htrAux x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M85303 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open Arithmetic.AllDegreesForm

namespace DepPrimeCond_6

theorem surjectiveWittVector (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : WittVectorSubfieldCarrier p → WittVectorSubfieldCarrier p) := by
  have h := (WittVector.frobeniusEquiv p (APF.ResGeo.PFC p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end DepPrimeCond_6

theorem depElimInr : DepPrimeCond_6 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : APF.PPM.WCP.inrE dep, ∃ x : WittVectorSubfieldCarrier p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (DepPrimeCond_6.surjectiveWittVector p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M10834 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo APF.PPM.WCP Arithmetic.AllDegreesForm
open APF.ResGeo (PFC ResGG)

theorem depHcont : DepPrimeCond_4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s hMulEqOne_2 hBSubsetO hp2 hDepPos_3 hcont hunif hok
  obtain ⟨d, c, htRank⟩ := hBSubsetO p W n ζ ξ κ l dep E s hp2 hDepPos_3 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, hmodAux⟩ := (htRank.and (hMulEqOne_2 p (inrE dep) (fIff dep) W.M κ d.midMem P hok c)).exists
  obtain ⟨m, hm⟩ := hmodAux u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (evalEqZero3 dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (evalEqZero3 dep T) b
end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M54059 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory

theorem arithmeticAllDegreesForm_50 (h₁ : ConstantFamilyComparisonConstant) (h₂ : ArithAllDegreesFormCond_82) (h₃ : ArithAllDegreesFormCond_80) (h₄ : ArithAllDegreesFormCond_81)
    (h₅ : DepPrimeCond) (h₆ : DepPrimeCond_3) (h₇ : DepPrimeCond_5) (h₈ : DepPrimeCond_7) (h₉ : DepPrimeCond_4)
    (h₁₀ : DepPrimeCond_2) (h₁₁ : DepPrimeCond_6) : ArithCond_53 :=
  fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end

/- P.M21433 -/
section
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm

/-- 逐步推得条件 ConstantFamilyComparisonConstant。 -/
theorem depConstantFamily : ConstantFamilyComparisonConstant := by
  intro polynomialPadicAlgCl_2 ι _ _ dep n k hNeA hDepPos_3 hι hn
  have hnum : E.ConstantFamily.ComparisonConstantMaxCond := E.ConstantFamily.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamily.maxNonneg
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 hNeA) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamily.sgEval dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := E.ConstantFamily.maxNonneg.2 (E.ConstantFamily.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamily.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamily.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := polynomialPadicAlgCl_2 dep n k hNeA hDepPos_3 hk (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hSubMemPow hDep_5 poly120
    (E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstantDiagonal k := by
    exact_mod_cast E.ConstantFamily.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k), E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstantDiagonal k : ℝ) *
      (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k *
          (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamily.comparisonConstantDiagonal k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end
end

/- P.M58916 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory

theorem hzeroDepDepHcont : ArithCond_53 :=
  arithmeticAllDegreesForm_50 depConstantFamily depHmarked hzeroDep depHcont_2 depKey depWeight depMemFilter
    depRep depHcont depValEq depElimInr

end Arithmetic.AllDegreesForm.CMProps.DepFrobeniusTheory
end

/- P.M33004 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def matrixFinrankEq (ξ : SubmodZModCarrier W n) (E : G.mat2 dep → MSS → ZMod (p ^ n)) (y : ι → WittVectorSubfieldCarrier p)
    (T : Finset (WCP.inrE dep)) : W.M.F :=
  ξ E (Matrix.of (G.rkE dep y fun α => Pi.single α 1)) (G.wt dep (eval3 T) 0)

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M55909 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA

def PrimeSubfieldCond_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FMS.{0} (ResGeo.PFC p)} {κ : ℝ}
  (X : SFModules m Ω κ) {Φ : Ω.toSMS.Hom M.toSMS} (h : FMS.SubAppH Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : PrStab (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c,
      ∀ ξ, u.U ξ = ofFnUnits (fun z => (X.finsuppEqAdd z).map h) D ξ

def PrimeNeZeroCond_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E)
  (D c : ℕ) (u : ∀ β, PrStab (d.prod5 β) D c),
    ∃ w : SACell d.midMem D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = univList fun β => ((u β).U (ξ β)).1

def PrimeDepCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittVectorSubfieldCarrier p), IsFrame (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p)))

def PrimeNeZeroCond_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n)
  (ξ : SubmodZModCarrier W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.mat2 dep → MSS → ZMod (p ^ n))
  (y : ι → WittVectorSubfieldCarrier p) (hj : ∀ β : WCP.inrE dep, β.1.2 < n), BaseSubmodZModBotData ζ ξ κ → LocU (fun ω α => E α ω) →
    IsFrame (Matrix.of (G.rkE dep y fun α : G.mat2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))) →
    matrixFinrankEq ξ E y ∅ = 0 ∧ ∀ (β : WCP.inrE dep) (T : Finset (WCP.inrE dep)), β ∉ T →
      matrixFinrankEq ξ E y (insert β T) =
        (APF.RMA.box (ξ E (matrixAux_177 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) (matrixFinrankEq ξ E y T))

def PrimeNeZeroCond_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MSS → ZMod (p ^ n)) (d : CardSubMemH ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, PrStab (d.prod5 β) D c) (ξ : WCP.Pt p σ (midCl p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = (APF.RMA.box (t β) (cone T))) →
    (∀ β, LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up (t β) ε) →
    ∀ T, LocSm2 (univList fun β => ((u β).U (ξ β)).1) (fractionSr ζ j E 0 (eval3 T) 0) (cone T) (T.card * ε)

def ArithAllDegreesFormCond_84 : Prop :=
  PrimeSubfieldCond_29 → PrimeNeZeroCond_77 → PrimeDepCond_16 → PrimeNeZeroCond_78 → PrimeNeZeroCond_79 → PrimeNeZeroCond_57

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M06977 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA
open FMS SMS APF.ResGeo

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]

private theorem insertWeightedShift (d : CardSubMemH ζ κ j E) (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E z (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β (z β)).up) (fractionSr ζ j E z (eval3 T) 0)) := by
  rw [← d.singleEqProd2, ← d.add143, insertEqSingle h, add_zero]

private theorem indOnEmptyEq2 (d : CardSubMemH ζ κ j E) {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    fractionSr ζ j E z (eval3 T) 0 = fractionSr ζ j E z' (eval3 T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.evalEqU z fun _ => le_rfl).trans (d.evalEqU z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [insertWeightedShift d z hβ, insertWeightedShift d z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem prodEq_115 (d : CardSubMemH ζ κ j E) (β β' : σ) (h : β ≠ β') (w w') :
    (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').up ∧ (d.prod5 β w).DifferentiableIcc (d.prod5 β' w').degEv := d.prod15 h w w'

section Product
variable {d : CardSubMemH ζ κ j E} {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)

private def overAux_22 (ξ : WCP.Pt p σ (midCl p)) : (mvMat W.M)ˣ :=
  valInvMulE (prodEq_115 d) (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem overEq_7 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ).1 = univList fun β => ((u β).U (ξ β)).1 := rfl

private theorem overEq_9 (ξ : WCP.Pt p σ (midCl p)) :
    (overAux_22 u ξ)⁻¹.1 = univList fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem overEqOne_2 : overAux_22 u 0 = 1 :=
  Units.ext (by simp only [overEq_7, Pi.zero_apply, PrStab.U_zero]; exact one48)

private theorem cellOverGt {f : σ → WittVector p (midCl p) → mvMat W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → mvMat W.M}
    (hf : ∀ β ξ, Over (d.prod5 β) (f β ξ)) (grA : ∀ β, IsLocalIdeal (d.prod5 β 0) D (f β) (co β)) :
    d.midMem.SAEndSupp D fun ξ => univList fun β => f β (ξ β) := fun k k' => by
  have cell := d.midMem.max11 d.cellIff2.hCellEqProd d.cellIff2.hCellEqProd2 D
  have pr : ∀ (k : σ → ℤ) β, Over (d.prod5 β) ((d.prod5 β 0).degMinpoly p D (k β)) := fun _ _ => .instMulIdCard 0 _
  obtain ⟨x, wt, val⟩ := prodMemSMon (fun β => (grA β).mulMemSMon (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, mul210 (prodEq_115 d) (pr k') fun β => hf β _,
      mul210 (prodEq_115 d) (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem stabOver_2 {S : W.M.Sub Unit} (h : ∀ β w, (d.prod5 β w).MsSetCell S)
    (ξ : WCP.Pt p σ (midCl p)) : Stab (overAux_22 u ξ).1 S :=
  stabProd (fun β => (u β).stab10 _ (h β)) _

private theorem commuteOver_2 (ξ : WCP.Pt p σ (midCl p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (overAux_22 u ξ).1 (d.midMem.e (morGt ⁻¹' F)) :=
  d.midMem.commute16 (msMorGt hF) (stabOver_2 u (fun β w => d.prodCell β w hF) ξ)
    (stabOver_2 u (fun β w => d.prodCell β w hF.compl) ξ)

private theorem cellEq_17 (ξ : WCP.Pt p σ (midCl p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).sub3 (overAux_22 u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.cellIff2.hCellEqStep, ← d.single38 0]
  exact aEqB4 (stabOver_2 u (fun β' w => d.lam4 β' w 0 rfl a) ξ) (appEnd _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem overCard_2 (ξ ε : WCP.Pt p σ (midCl p)) (β : σ) :
    LocSm2 ((overAux_22 u ε)⁻¹ * (overAux_22 u ξ)⁻¹ * overAux_22 u (ξ + ε)).1 (d.prod5 β 0).up (d.prod5 β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WCP.Pt p σ (midCl p)) β, Over (d.prod5 β) ((u β).U (ξ β))⁻¹.1 :=
    fun ξ β => ((u β).over _).fderivE
  rw [Units.val_mul, Units.val_mul, overEq_9, overEq_9, overEq_7,
    mul210 (prodEq_115 d) (inv ε) (inv ξ),
    mul210 (prodEq_115 d) (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine prodA3 (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (sgSubIff.1 ((u β').castGtNe (ξ β') (ε β'))).1
  · have comapBd := fun a w => (d.prod15 h w 0).1 a
    refine (LocSm2.subZeroSubmSys fun a => ?_).mono (by positivity)
    exact (((u β').stab3 _ (comapBd a)).mul ((u β').stab3 _ (comapBd a))).mul ((u β').stab10 _ (comapBd a))

private theorem offEqRight {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) (c / (p : ℝ) ^ D) := by
  have sumSm2 : ∀ T : Finset σ, β ∉ T → LocSm2 ((u β).U (z' β)).1 (fractionSr ζ j E z (eval3 T) 0) (fractionSr ζ j E z' (eval3 T) 0) 0 :=
    fun T hT => by
    rw [indOnEmptyEq2 d (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .subZeroSubmSys fun a => (u β).stab10 _ fun w => d.lam4 β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, insertWeightedShift d z (T.notMem_erase β), insertWeightedShift d z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (sgSubIff.1 ((u β).pt (z' β))).1.box (sumSm2 _ (T.notMem_erase β))
  · exact (sumSm2 T hβ).mono (by positivity)

private theorem prodGt25 (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    LocSm2 (l.map fun β => ((u β).U (z β)).1).prod (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E (fun β => if β ∈ l then z β else 0) (eval3 T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using LocSm2.subZeroSubmSys fun a => Stab.ackMem ((fractionSr ζ j E 0 (eval3 T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := offEqRight u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem overCard (z : σ → ℤ) (T : Finset σ) :
    LocSm2 (overAux_22 u (WCP.wittVec2 p (midCl p) z)).1 (fractionSr ζ j E 0 (eval3 T) 0)
      (fractionSr ζ j E z (eval3 T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := prodGt25 u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all

end Product

theorem castNonnegConst : PrimeNeZeroCond_77 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have const : ((Fintype.card σ * c : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * ((c : ℝ) / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := overAux_22 u
            zero := overEqOne_2 u
            poly := cellOverGt (fun β => (u β).over) fun β => (u β).smE
            hGt_5 := cellOverGt (fun β ξ => ((u β).over ξ).fderivE) fun β => (u β).hGt_6
            measurableSetCommute := fun ξ _ => commuteOver_2 u ξ
            hCell3 := cellEq_17 u
            castGtNe := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ overCard u hc z T a }, fun ξ => overEq_7 u ξ⟩
  rw [const]
  exact (congrArg _ (d.cellIff2.hCellEqProd β a)).trans_le
    ((overCard_2 u hc ξ ε β a).trans_eq (d.cellIff2.hCellEqProd β _).symm)

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M04718 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA

namespace PrimeNeZeroCond_79
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → MSS → ZMod (p ^ n)}

omit [Fintype σ] in
theorem insertEqSingle {β : σ} {T : Finset σ} (h : β ∉ T) : eval3 (insert β T) = Pi.single β 1 + eval3 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [eval3, e, h]
  · simp [eval3, e]

omit [Fintype σ] in
theorem aevalEqEqZero_18 : eval3 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [eval3]

theorem valueEqZero_1065 (d : CardSubMemH ζ κ j E) : fractionSr ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (smZMod57 0 E) 0 (smZMod56 n j 0 0) (d.smModGt8 0)
  have w : smZMod56 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [smZMod56]
  simp only [zero_smul, RMA.valEqZero3] at h
  change ζ (smZMod57 0 E) (smZMod56 n j 0 0) = 0
  rw [w]
  exact h

theorem insert4 (d : CardSubMemH ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    fractionSr ζ j E 0 (eval3 (insert β T)) 0 = (APF.RMA.box ((d.prod5 β 0).up) (fractionSr ζ j E 0 (eval3 T) 0)) := by
  have single := d.singleEqProd2 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.add143, insertEqSingle h, add_zero]

theorem subZeroLeTop {K : Type} [Field K] {M : FMS.{0} K} (φ : mvMat M) : LocSm2 φ 0 0 0 := fun a => by
  rw [sub_zero, L2F.stepEqBot]
  split_ifs
  · exact le_top
  · exact (SMS.Sub.subEqBot5 φ).le

/-- 用归纳法证明LocSm2的等式。 -/
theorem commuteEqOrNeGt (d : CardSubMemH ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, PrStab (d.prod5 β) D c)
    (ξ : WCP.Pt p σ (midCl p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : LocSm2 ((u β).U (ξ β)).1 (d.prod5 β 0).up y ε) :
    LocSm2 (univList fun β => ((u β).U (ξ β)).1) (d.prod5 β 0).up y ε := by
  set f : σ → mvMat W.M := fun β => ((u β).U (ξ β)).1
  have mvPNeEval : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commute6 (d.prod15 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : univList f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [univList, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => mvPNeEval a b))
  have adjLeSm : ∀ a, ResGeo.Stab ((Finset.univ.toList.erase β).map f).prod ((d.prod5 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => ResGeo.Stab φ _) (fun _ _ h h' => h.mul h') (ResGeo.Stab.ackMem _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab10 (ξ β') fun z => (d.prod15 ne z 0).1 a
  rw [split]
  simpa using h.mul (LocSm2.subZeroSubmSys adjLeSm)

end PrimeNeZeroCond_79

open PrimeNeZeroCond_79 in
theorem coneShift : PrimeNeZeroCond_79 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε coneShift_2 coneShift_3 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [aevalEqEqZero_18, valueEqZero_1065 d, coneShift_2, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact subZeroLeTop _
  | insert β T hβ ih =>
    rw [insert4 d hβ, coneShift_3 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((commuteEqOrNeGt d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M63359 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo Arithmetic.AllDegreesForm RMA

/-- 逐步推得条件 ArithAllDegreesFormCond_84。 -/
theorem depElimInr_2 : ArithAllDegreesFormCond_84 := by
  intro depAux_137 submodZMod_29 hClosedBallCons hRootAux_3 submodZModDep p _ _ W n ζ ξ κ l ι _ _ dep E s hp hDepPos_3 hC hE
  have hj : ∀ β : WCP.inrE dep, fIff dep β < n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (fIff dep) hj E hE
  let d : CardSubMemH ζ κ (fIff dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : WCP.inrE dep => depAux_137 p (b.X β) (b.logAbs β) hp
  let domDeg : (ι → WittVectorSubfieldCarrier p) → ι → WittVectorSubfieldCarrier p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : WCP.inrE dep × s => hb q.1 (domDeg q.2.1 q.1.1.1)
  obtain ⟨C, sizes6⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (sizes6 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (sizes6 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (WCP.inrE dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D hPowBd73 hPowBd75
  choose u hu using hPowBd73
  let u' : ∀ β, PrStab (d.prod5 β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := submodZMod_29 p W n ζ κ (fIff dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := hRootAux_3 p W n ζ ξ κ dep E (domDeg y) hj hC.matNeZero hE (hClosedBallCons p dep (domDeg y))
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, LocSm2 ((u' β).U (x β)).1 (d.prod5 β 0).up
      (ξ E (matrixAux_177 β (domDeg y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (sgSubIff.1 (hPowBd75 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) hpD.le)
  have algMap147 := submodZModDep p W n ζ κ (fIff dep) E d D _ u' x _ (matrixFinrankEq ξ E (domDeg y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (WCP.inrE dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := algMap147.mono hcard a
  rw [hw x]
  simp only [subAux_29, mul_one]
  exact key

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end
end

/- P.M74065 -/
section
namespace Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2

theorem arithmeticAllDegreesForm_55 (h : ArithAllDegreesFormCond_84) (h₁ : PrimeSubfieldCond_29) (h₂ : PrimeNeZeroCond_77) (h₃ : PrimeDepCond_16)
    (h₄ : PrimeNeZeroCond_78) (h₅ : PrimeNeZeroCond_79) : Arithmetic.AllDegreesForm.PrimeNeZeroCond_57 :=
  h h₁ h₂ h₃ h₄ h₅

end Arithmetic.AllDegreesForm.CMProps.DepFactTheory_2
end

/- P.M42406 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

abbrev InrInlH3 (A : SmMask) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.natNeEval2 ℓ).T.toSMS.Sub Unit

instance (A : SmMask) : IsModularLattice (InrInlH3 A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : SmMask}

def cutWtGt (S : A.M.Sub Unit) : InrInlH3 A := (S, fun ℓ => A.B.grpOver ℓ S)

namespace InrInlH3

def index (a : InrInlH3 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ a.1) (a.2 ℓ)

structure ValH (a : InrInlH3 A) : Prop where
  word : A.SubBotBotCases a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.grpOver ℓ a.1
  fin : PrimesReal (index a)

end InrInlH3

def convA (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : InrInlH3 A :=
  NumRk10.conv r (fun j => cutWtGt (Y j)) (fun j => cutWtGt (Z j)) i

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end
end
