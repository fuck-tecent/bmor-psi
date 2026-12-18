import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GaussianLimits
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.IntegralGenerators8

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

/-! 分解理想的绝对范数，比较有限素位的对数和与无穷位的大小。 在一般位置的维特点上比较格运算前后的秩，控制提升产生的核。 把维特向量的各分量作为多项式变量，记录截断深度与权。 -/

/- P.M41727 -/
section
open scoped NNReal BigOperators

noncomputable section

namespace APF.PPM

namespace sm6
variable {α β γ : Type}
section ihA4
variable {L : Type*} [Lattice L] (f : α → L)
theorem ForAllA.evalBd2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : sm6 α}
    (hx : x.ForAllA fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem submodEq_52 (g : α → sm6 β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm118 x₀ l).accCard g = sm118 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end ihA4
end sm6

abbrev InrD (n : ℕ) := Option (Fin 6 × Fin n)
def InrD.submatId {n : ℕ} : InrD n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def InrD.matDep {n : ℕ} : InrD n → ℕ
  | none => 0
  | some q => q.2
abbrev mat2 (n : ℕ) := InrD n × Bool
abbrev sm3 (n : ℕ) := mat2 n × Fin n → ℝ≥0

def rkE {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : Pt A) (E : mat2 n → M) : mat2 n → M
  | (β, false) => E (β, false) + y β.submatId • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : InrD n → ℝ≥0) : sm3 n := fun q =>
  if (q.2 : ℕ) = q.1.1.matDep then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def sgEval (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : InrD n => β.submatId ∈ T).card

structure DepTight (V : Type) (n : ℕ) where
  y : V
  s : InrD n → ℝ≥0
  t : InrD n → ℝ≥0
  β : ℝ
def DepTight.map {V V' : Type} {n : ℕ} (f : V → V') (x : DepTight V n) : DepTight V' n := ⟨f x.y, x.s, x.t, x.β⟩
def DepTight.ElimInr2 {V : Type} {n : ℕ} (x : DepTight V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def prodGt2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : Ultralimits.BotCases W n)
    (E : mat2 n → Ultralimits.MSS → ZMod (p ^ n)) (σ : ℝ) (x : DepTight (Pt (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (rkE x.y E) (wt x.s x.t)).step (x.β * σ)

inductive IhCases (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def IhCases.map {V V' : Type} (f : V → V') : IhCases V → IhCases V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def IhCases.SrLam {V : Type} : IhCases V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ

namespace UFRep
variable (s : UFRep) (n : ℕ) {V : Type} [Zero V]
def intE (β : InrD n) (α : ℝ) : DepTight V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def evRange (ω : Fin 7 → ℝ≥0) (γ : ℝ) : DepTight V n := ⟨0, 0, fun β => ω β.submatId, γ * s.N⟩
def opTgt (z : V) (T : Finset (Fin 7)) (θ : ℝ) : DepTight V n :=
  ⟨z, fun β => if β.submatId ∈ T then 1 else 0, 0, sgEval n T * s.A - θ * s.N⟩
def M : sm6 (DepTight V n) :=
  .sm118 (.atom (intE n none s.A)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def psIdl : sm6 (DepTight V n) :=
  s.M n ⊓ .sm45 (.atom (s.evRange n 1 1)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β (s.A + s.ε * s.N)))
def S : IhCases V → sm6 (DepTight V n)
  | .t z T θ => (s.M n ⊓ .atom (s.opTgt n z T θ)) ⊔ s.psIdl n
  | .c ω γ => (s.M n ⊓ .atom (s.evRange n ω γ)) ⊔ s.psIdl n
end UFRep

end APF.PPM
end
end

/- P.M57832 -/
section
open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace APF.PPM
open Ultralimits

abbrev primeSubmod := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  sm6 (IhCases (Pt (ZMod (p ^ n)))) → sm6 (IhCases (Pt (ZMod (p ^ n)))) → ℝ
abbrev mat7 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ), BotCases W n → ℝ → Prop

def ackMem : Finset (Fin 7) := {0, 1, 4, 5, 6}
def univToList_2 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : Pt A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def normLePow (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : sm6 (IhCases (Pt ℤ))) : sm6 (IhCases (Pt A)) :=
  x.map (IhCases.map fun z l => (z l : A))

structure FrameElim where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  hZeroGe : ℝ≥0
  signType3 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  primrecGtUnpair2 : ℝ

namespace FrameElim
variable (c : FrameElim)
def expEq_19 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, c.hZeroGe, c.signType3, 0, 0, 0]
def h {V : Type} : sm6 (IhCases V) := .atom (.c expEq_19 c.θ)
def o (γ : ℝ) : sm6 (IhCases (Pt ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (sig v e 0) ackMem (5 * c.θ))) ((normLePow 3 c.B).map fun z => .atom (.t (sig v e z) ackMem (5 * c.θ)))
def d (v : Fin 3) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (univToList_2 v 0) Finset.univ (3 * c.θ)))
    ((normLePow 2 c.B).map fun z => .atom (.t (univToList_2 v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure DualDualConeCondFreeRingData (D : primeSubmod) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zMod_182 : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  hAtomEqZero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) ackMem (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  hAtomEqZero_2 : ∀ v z, D p c.n N (.atom (.t (univToList_2 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zModIsUnit_2 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.primrecGtUnpair2 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end FrameElim

def SignTypeCond_3 (D : primeSubmod) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (hZeroGe signType3 : ℝ≥0), 1 ≤ r₀ → hZeroGe ≤ 3 / 5 → 1 / 2 ≤ signType3 → signType3 ≤ 3 / 5 →
    ∃ (c : FrameElim) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.hZeroGe = hZeroGe ∧ c.signType3 = signType3 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.primrecGtUnpair2 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((hZeroGe + signType3) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.DualDualConeCondFreeRingData D p N

def SubmodForAllDataCond_2 (X : mat7) (D : primeSubmod) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (sm6 (IhCases V) × sm6 (IhCases V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.ForAllA IhCases.SrLam ∧ q.2.ForAllA IhCases.SrLam) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : mat2 n → MSS → ZMod (p ^ n)) (y : V → Pt (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : sm6 (DepTight (Pt (ZMod (p ^ n))) n) => x.eval (prodGt2 ζ E σ)
      let primesAux_25 := RLat.rel (val (s.M n)) (val (s.psIdl n))
      v₀ ≤ primesAux_25 ∧ ∀ q ∈ 𝒲,
        |RLat.rel (val ((q.1.map (IhCases.map y)).accCard (s.S n))) (val ((q.2.map (IhCases.map y)).accCard (s.S n))) -
          primesAux_25 * D p n (s.N * σ) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))| ≤ η * primesAux_25

def IntLog (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) (x : Pt unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def rkBd (i m : ℕ) (x : Pt unifOnA) : Pt (ZMod m) := fun l => (x l i : ZMod m)

/-- 将 𝔏、val 等组织成一组数据。 -/
structure PadicFrobenius (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CRL 𝔏]
  val : DepTight (Pt unifOnA) R.n → 𝔏
  Tight : Pt unifOnA → Set 𝔏
  ixA : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, IntLog R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : InrD R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTight (Pt unifOnA) R.n, IntLog R τ x.y → x.ElimInr2 → val x ∈ Tight x.y
  hTightMembership_2 : ∀ z, IntLog R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, IntLog R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  valuationPrimesEq : ∀ y : Pt ℤ, Tight (fun l => (y l : unifOnA)) = Tight 0
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤ (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β, (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R → 2 * (valSr.fin u).depth R < τ 6 → 0 ≤ g → IntLog R τ z →
    z 6 = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = 6 then 1 else 0) → ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) → Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    IntLog R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.submatId, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ LocU fun ω α => E p α ω
  facBd : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight (Pt unifOnA) R.n), x.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    x'.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel ((x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes (𝓝 (RLat.rel (x.eval val) (x'.eval val)))

private abbrev fieldProjectionType57832 {T : Sort*} (_ : T) := T
instance fieldProjection57832Aux1Part0 : fieldProjectionType57832 @PadicFrobenius.rk := @PadicFrobenius.rk

def TightCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (PadicFrobenius X R τ)

end APF.PPM
end
end

/- P.M61107 -/
section
namespace APF.PPM

def matrixAux_219 : mat7 := fun _ _ _ _ _ ζ κ => ValMvP ζ κ

end APF.PPM
end

/- P.M66472 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}

private def elimInr_62 (n : ℕ) : InrD n → PPM.WCP.inrE (PPM.WCP.depAux_17 n)
  | none => PPM.WCP.elimInr_5 n
  | some q => PPM.WCP.elimInr_10 q

private theorem elimInrEqSubmatrixEq (β : InrD n) : (elimInr_62 n β).1 = (β.submatId, β.matDep) := by cases β <;> rfl

private theorem bijectiveElimInr (n : ℕ) : Function.Bijective (elimInr_62 n) := by
  constructor
  · intro β β' h
    have h' : (β.submatId, β.matDep) = (β'.submatId, β'.matDep) := by rw [← elimInrEqSubmatrixEq, ← elimInrEqSubmatrixEq, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [PPM.WCP.depAux_17] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [PPM.WCP.depAux_17, hl] using hj⟩), rfl⟩

theorem isLeftIff (n : ℕ) : ∃ e : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n, ∀ β, (e β).submatId = β.1.1 ∧ (e β).matDep = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijectiveElimInr n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijectiveElimInr n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, elimInrEqSubmatrixEq]
  exact ⟨rfl, rfl⟩
def comapMap2 (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n := (isLeftIff n).choose
theorem eqvAux_18 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).submatId = β.1.1 := ((isLeftIff n).choose_spec β).1
theorem matrixDepEq_5 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).matDep = β.1.2 := ((isLeftIff n).choose_spec β).2
def elimInrSubmod (E : mat2 n → MSS → ZMod (p ^ n)) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool → MSS → ZMod (p ^ n) :=
  fun q => E (comapMap2 n q.1, q.2)
private def elimInrMatrix (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool ≃ mat2 n := (comapMap2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem arrowCongrEquivGt {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => E (i α) ω :=
  h.comp (uniqueSymmApply (i.symm.arrowCongr (Equiv.refl _)))
omit [Fact p.Prime] in
theorem elimInrFIffGt {E : mat2 n → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => elimInrSubmod E α ω :=
  arrowCongrEquivGt (elimInrMatrix n) h
theorem fIffLtN (hn : 0 < n) (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : fIff _ β < n := by
  refine β.2.trans_le ?_
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [hn, le_rfl]
theorem subLeRexp (hn : 0 < n) (l : Fin 7) : ∃ β : PPM.WCP.inrE (PPM.WCP.depAux_17 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [one_pos, hn]
theorem memFilterMemUniv (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (evalEqZero3 (PPM.WCP.depAux_17 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subLeRexp hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem depE3 (T : Finset (Fin 7)) : sgEval n T = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card :=
  (Finset.card_equiv (comapMap2 n) fun β => by simp [evalEqZero3, eqvAux_18]).symm

section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CRL L] (C : MsSpaceCell Ω L) {F : B → Set Ω}

private theorem cellEqInf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.hCellE _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]

private theorem cellEqSup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.hCell2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]

variable [Fintype B]

private theorem cellIff5 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp

private theorem cellIff4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite

section SubgroupCoreConditionCondition
variable (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)))

private theorem singleEq_101 : (Pi.single (comapMap2 n β) 1 : InrD n → ℝ≥0) ∘ comapMap2 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]

private theorem single37 : degNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [degNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]

private theorem single35 : degNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [degNeEval, Pi.single_apply, apply_ite NNReal.toReal]

private theorem mvPolyEqSum_4 : degNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [degNeEval]
end SubgroupCoreConditionCondition

variable {E : mat2 n → MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem finrankEqEq_16 (y : Pt (ZMod (p ^ n))) (E : mat2 n → MSS → ZMod (p ^ n)) :
    rkE y E ∘ elimInrMatrix n = smZMod57 (fun β => ((y β.1.1).val : ℤ)) (elimInrSubmod E) := by
  funext ⟨β, b⟩
  cases b
  · simp [elimInrMatrix, rkE, smZMod57, elimInrSubmod, eqvAux_18]
  · rfl
include d in
theorem mul166 (x : DepTight (Pt (ZMod (p ^ n))) n) : prodGt2 ζ E σ x =
    d.midMem.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have valE2 : LocU fun ω α => rkE x.y E α ω := by
    have h := arrowCongrEquivGt (elimInrMatrix n).symm (d.smModGt8 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← finrankEqEq_16, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (rkE x.y E) (elimInrMatrix n).toEmbedding (wt x.s x.t) valE2
    fun q hq => absurd ((elimInrMatrix n).surjective q.1) hq
  have weights : (fun q : (PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool) × Fin n => wt x.s x.t (elimInrMatrix n q.1, q.2)) =
      smZMod56 n (fIff _) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) := by
    funext q
    simp [wt, smZMod56, elimInrMatrix, matrixDepEq_5]
  rw [Equiv.coe_toEmbedding, finrankEqEq_16, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem cell3 (s t : InrD n → ℝ≥0) (c : ℝ) :
    prodGt2 ζ E σ ⟨0, s, t, c⟩ = d.midMem.C.cell {ω | c * σ ≤ degNeEval (s ∘ comapMap2 n) (t ∘ comapMap2 n) ω} := by
  rw [mul166 d, ← d.midMem.one7]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem intEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (α : ℝ) :
    prodGt2 ζ E σ (UFRep.intE n (comapMap2 n β) α) = d.midMem.C.cell {ω | α * σ ≤ morGt ω β} := by
  simp only [UFRep.intE, cell3 d, singleEq_101, single37]
private theorem singleEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) :
    prodGt2 ζ E σ ⟨0, 0, Pi.single (comapMap2 n β) 1, 0⟩ = d.midMem.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cell3 d, singleEq_101, Pi.zero_comp, single35, zero_mul]
private theorem msSetBd3 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (a : ℝ) : MeasurableSet {ω : srA _ | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp msMorGt)
private theorem msSetBd4 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : MeasurableSet {ω : srA _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)

variable {σ} {s : UFRep} {P : BindD} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem dep25 : (s.M n).eval (prodGt2 ζ E σ) = d.midMem.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cellIff5 d.midMem.C (S := S) fun β => (msSetBd3 (n := n) β P.A).inter (msSetBd4 β)
  simp only [d.midMem.C.hCellE _ _ (msSetBd3 _ _) (msSetBd4 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [UFRep.M, sm6.smIffEval2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    sm6.eval20, sm6.atomE, le_inf_iff, (comapMap2 n).forall_congr_right.symm, intEqCell d, singleEqCell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (comapMap2 n).apply_symm_apply none, intEqCell d]
  exact (h _).1
include hA hN hΔ
theorem dep24 : (s.psIdl n).eval (prodGt2 ζ E σ) = d.midMem.psIdl P := by
  have hMsSetEqBy : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => msSetBd3 β _
  have hMsSet3 : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : prodGt2 ζ E σ (s.evRange n 1 1) = d.midMem.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [UFRep.evRange, cell3 d, ← mvPolyEqSum_4, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [UFRep.psIdl, sm6.eval20, dep25 d hA, MatZeroLocus.psIdl, BindD.sr50, d.midMem.C.hCellE _ _ P.msSetSr (hMsSetEqBy.union hMsSet3),
    d.midMem.C.hCell2 _ _ hMsSetEqBy hMsSet3]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cellIff4 d.midMem.C fun β => msSetBd3 (n := n) β (P.A + P.Δ)).symm)
  simp only [sm6.smIffEval, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, sm6.atomE,
    (comapMap2 n).forall_congr_right.symm, intEqCell d, cut, scale]
theorem depE7 (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y (fun β => ((z β.1.1).val : ℤ)) (eval3 (evalEqZero3 _ T)) 0
      ((evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => if β.submatId ∈ T then (1 : ℝ≥0) else 0) ∘ comapMap2 n = eval3 (evalEqZero3 _ T) := by
    funext β
    simp [eval3, evalEqZero3, eqvAux_18]
  have scale : (sgEval n T * s.A - θ * s.N) * σ = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N := by
    rw [depE3, hA, hN]; ring
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, mul166 d, UFRep.opTgt,
    weight, scale, Pi.zero_comp]
theorem valMap (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => ω β.submatId) ∘ comapMap2 n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqvAux_18 β)
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, UFRep.evRange, cell3 d,
    d.midMem.one7, weight, Pi.zero_comp, hN, mul_assoc]

end APF.PPM.WittGeo
end
end

/- P.M01690 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : psIdl K (depA 2 (m + 1))}

omit [Fact p.Prime] in
private theorem smIffSupp {Q : psIdl K (depA 3 (m + 1))} :
    Q ∈ sm101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem qMemSm {Q : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (hs : s' ≤ s) :
    Q ∈ sm101 p K m s' :=
  smIffSupp.2 fun a ha => hs.trans (smIffSupp.1 h a ha)

omit [Fact p.Prime] in
private theorem qMemSubmod_3 (Q : psIdl K (depA 3 (m + 1))) (hs : s ≤ 0) : Q ∈ sm101 p K m s :=
  smIffSupp.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mulMemSubmod_9 {Q R : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (h' : R ∈ sm101 p K m s') :
    Q * R ∈ sm101 p K m (s + s') := by
  refine smIffSupp.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (smIffSupp.1 h b hb) (smIffSupp.1 h' c hc)

omit [Fact p.Prime] in
private theorem depBound {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ

omit [Fact p.Prime] in
private theorem depMembership_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0

private theorem valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a

private theorem pMemSubmod_8 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (hg : g' ≤ g) :
    P ∈ sm122 p K m v e g' :=
  smIffSig.2 fun I => qMemSm (smIffSig.1 h I) (by linarith)

private theorem pMemSubmod_6 (v : Fin 3) (e : ℕ) (P : psIdl K (depA 2 (m + 1))) : P ∈ sm122 p K m v e 0 := by
  refine smIffSig.2 fun I => qMemSubmod_3 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * idlEqP p 1 I := mul_nonneg (by positivity) (valNonneg32 I)
  linarith

theorem mulMemSubmod_18 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (h' : P' ∈ sm122 p K m v e g') :
    P * P' ∈ sm122 p K m v e (g + g') := by
  refine smIffSig.2 fun I => ?_
  rw [mulEqHasAntidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by
    rw [← mLeAdd, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine qMemSm (mulMemSubmod_9 (smIffSig.1 h q.1) (smIffSig.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring

theorem addMemSubmod_7 : (1 : psIdl K (depA 2 (m + 1))) ∈ sm14 p K m r l 0 s := by
  refine pMemSm.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact depMembership_2
  · rw [zero_mul]; exact pMemSubmod_6 v e 1

theorem mulMemSubmod_24 (h : P ∈ sm14 p K m r l T s) (h' : P' ∈ sm14 p K m r l T' s) : P * P' ∈ sm14 p K m r l (T + T') s := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨hd', hv'⟩ := pMemSm.1 h'
  refine pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩
  · rw [add_mul]; exact mulDep (hd i) (hd' i)
  · rw [add_mul]; exact mulMemSubmod_18 (hvAux v e he torsionPoints_2) (hv' v e he torsionPoints_2)

theorem submodMembership_23 (h : P ∈ sm14 p K m r l T s) {I : ProjH (depA 2 (m + 1))} (hI : 2 * (m + 1) * idlEqP p 1 I ≤ T) :
    D p K I P ∈ sm14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  have hI0 : 0 ≤ idlEqP p 1 I := valNonneg32 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine pMemSm.2 ⟨fun i => depBound (depMem I (hd i)) ?_, fun v e he torsionPoints_2 => pMemSubmod_8 (smMem31 (hvAux v e he torsionPoints_2) I) ?_⟩
  · have : 0 ≤ idlEqP p (valLtOne2 {i}) I := degNonneg (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem submodBound_33 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    sm14 p K m r l T' s ≤ sm14 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨hdegAux, hvAux⟩ := pMemSm.1 h
  refine pMemSm.2 ⟨fun i => depBound (hdegAux i) ?_, fun v e he torsionPoints_2 => pMemSubmod_8 (hvAux v e he torsionPoints_2) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith

theorem submodLeAdd : sm14 p K m r l T s ≤ smDep p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := pMemSm.1 h
  refine depIffSupp.2 fun a ha => ?_
  have hsum : idlEqP p 1 a = idlEqP p (valLtOne2 {0}) a + idlEqP p (valLtOne2 {1}) a := by
    simp [depE, valLtOne2, Fin.sum_univ_two]
  have h0 := depIffSupp.1 (hd 0) a ha
  have h1 := depIffSupp.1 (hd 1) a ha
  linarith

variable (p m) in
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w

private theorem univSig (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (sigA p K m v e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  have hsub := hl.add h0.exAlgClos
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem finsuppEqSum_12 {v : Fin 3} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (sigA p K m v e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (sigA p K m v e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v) (WVD.monotoneMvP _)
        (fun c => ?_) (z := sigA p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact univSig σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem finsuppEq_32 {v : Fin 3} {e : ℕ} {I : ProjH (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (sigA p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, idlEqP p 1 a = (Finsupp.weight (depAux_41 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_12 hb']
  simp only [depE, htwAux, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem pMemSubmod_5 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ sm122 p K m v e g)
    (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ sm122 p K m v e g := by
  refine smIffSig.2 fun I => smIffSupp.2 fun b hb => smIffSupp.1 (smIffSig.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigA p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

/-- 改写后证明与P₁有关的存在性结论。 -/
theorem submodDistinct (h : P ∈ sm14 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ sm14 p K m r l T s ∧ P₁ ∈ smDep2 p _ K 1 γ := by
  classical
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegAux => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegAux, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩,
    depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact depIffSupp.2 fun a ha => depIffSupp.1 (hd i) a (hsupp a ha).2
  · refine pMemSubmod_5 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
    rw [add_sub_cancel]
    exact hvAux v e he torsionPoints_2

theorem mulMemSubmod_25 (h : P ∈ sm123 p K m r l T s δ) (h' : P' ∈ sm123 p K m r l T' s δ') :
    P * P' ∈ sm123 p K m r l (T + T') s (δ + δ') := by
  have hmul : sm123 p K m r l T s δ * sm123 p K m r l T' s δ' ≤ sm123 p K m r l (T + T') s (δ + δ') := by
    rw [sm123, sm123, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mulMemSubmod_24 hQ hQ', A * A', mulDep hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')

theorem powMemSubmod_8 (h : P ∈ sm123 p K m r l T s δ) (k : ℕ) : P ^ k ∈ sm123 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, addMemSubmod_7, 1, depMembership_2, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mulMemSubmod_25 ih h

theorem submodBound_40 (h : sm14 p K m r l T s ≤ sm14 p K m r l T' s') (hδ : δ ≤ δ') :
    sm123 p K m r l T s δ ≤ sm123 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, depBound hA hδ, rfl⟩

end APF.PPM.WCP
end
end

/- P.M34780 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K m) in
def totalDegreeEqAeval_2 : psIdl K (depA 3 (m + 1)) →ₐ[K] (psIdl K (depA 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)

theorem evalEqQ (Q : psIdl K (depA 3 (m + 1))) : (totalDegreeEqAeval_2 K m Q).eval (X (succPos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [totalDegreeEqAeval_2]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, totalDegreeEqAeval_2, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem mLeSuccPos_2 {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ totalDegreeEqAeval_2 K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (succPos m) ^ M * R.eval (X (succPos m)) := by
    rw [← evalEqQ Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (succPos m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev BindD : Type := FractionRing (psIdl K (depA 3 (m + 1)))

variable (K m) in
def polynomialMapAlgHom : psIdl K (depA 3 (m + 1)) →ₐ[K] (BindD K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (psIdl K (depA 3 (m + 1))) (BindD K m))).comp (totalDegreeEqAeval_2 K m)

theorem algebraMapEq_224 (Q : psIdl K (depA 3 (m + 1))) : polynomialMapAlgHom K m Q = (totalDegreeEqAeval_2 K m Q).map (algebraMap _ (BindD K m)) := rfl

theorem mLeSuccPos {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polynomialMapAlgHom K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine mLeSuccPos_2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (BindD K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem aevalEqEqSuccPos_3 {S : Type} [CommRing S] (φ : psIdl K (depA 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalId p (depA 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem succPosEqPoly : polynomialMapAlgHom K m (X (succPos m)) = Polynomial.X := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem evalNeZero_16 {v : inrE (depA 3 (m + 1))} (hvAux : v ≠ succPos m) : (polynomialMapAlgHom K m (X v)).eval 0 ≠ 0 := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_right hvAux, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem addLeSuccPos [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : psIdl K (depA 2 (m + 1))}
    (hP : WVD.elim2 (mat227 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjH (depA 2 (m + 1))) {a : ProjH (depA 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigA p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  have : Infinite (BindD K m) := Infinite.of_injective _ (algebraMap K (BindD K m)).injective
  refine mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, sigEqAct]
  refine polynomialDvdArithAction hP v (matEqOne39 _ v) he ?_ ?_ ?_ I
  · rw [aevalEqEqSuccPos_3]; exact succPosEqPoly
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 2 (by decide))
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 0 (by decide))

theorem finsuppEq_14 {d : ℕ} (i : Fin d) (a : ProjH (depA d (m + 1))) :
    idlEqP p (valLtOne2 {i}) a =
      (Finsupp.weight (WVD.wittVector_8 p i) (a.mapDomain fun v : inrE (depA d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [valLtOne2, WVD.wittVector_8, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [valLtOne2, WVD.wittVector_8, h]

end APF.PPM.WCP.XNeZeroWt
end
end

/- P.M16865 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial

/-- 逐步推得与和有关的存在性结论。 -/
theorem existsPrimeCharP : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WVD.existsPrimeCharP 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  ·
    have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end APF.PPM.WCP
end
end

/- P.M52671 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {L L' : Type} [CRL L] [CRL L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

private theorem submodForAllData {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem addBound_200 (a a' b b' : L) : RLat.rkDist (a ⊔ b) (a' ⊔ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RLat.relBd4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RLat.relLeAddLe2 a a' b]

private theorem addBound_156 (a a' b b' : L) : RLat.rkDist (a ⊓ b) (a' ⊓ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RLat.relBd4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RLat.relLeAddLe a a' b]

private theorem relLeAdd2 (a a' b b' : L) :
    |RLat.rel a b - RLat.rel a' b'| ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  rw [RLat.rel2, RLat.rel2, abs_le]
  constructor <;> linarith [RLat.relBd2 a a' b, RLat.relBd2 a' b' b, RLat.relBd2 a' a b',
    RLat.relBd2 a b b', RLat.relNonneg a a', RLat.relNonneg a' a, RLat.relNonneg b b',
    RLat.relNonneg b' b]

private theorem mulBoundAux_213 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : RLat.rkDist (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [RLat.supInfCommEq, RLat.subE3 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [RLat.val_sup_add_val_inf S S', RLat.val_sup_add_val_inf (f S) (f S')]

/-- 用归纳法证明积的比较关系。 -/
theorem evalLeMul_4 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ RLat.rkDist (f (x.eval s)) (x.eval b) ≤ (5 * saMvP2 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submodForAllData hx
    exact (RLat.valNonneg8 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [saMvP2]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨valuationBound.1.trans le_sup_left, sup_le valuationBound.2 my.2⟩, ?_⟩
    have h₁ := mulBoundAux_213 inf len valuationBound my
    have h₂ := addBound_200 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := RLat.relBd4 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [sm6.eval, saMvP2]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨le_inf valuationBound.1 my.1, inf_le_left.trans valuationBound.2⟩, ?_⟩
    have h₂ := addBound_156 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [sm6.eval, saMvP2, inf _ _ my.1]
    push_cast
    linarith

theorem relEval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e)
    (hy : y.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    |RLat.rel (x.eval s) (y.eval s) - RLat.rel (x.eval b) (y.eval b)| ≤ 5 * (saMvP2 x + saMvP2 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submodForAllData hx
    exact (RLat.valNonneg8 ..).trans ha
  obtain ⟨valuationBound, derivationRatFunc_2⟩ := evalLeMul_4 inf len hx
  obtain ⟨my, valueEqZero_14⟩ := evalLeMul_4 inf len hy
  have e₁ := abs_le.1 (len _ valuationBound.1 valuationBound.2)
  have e₂ := abs_le.1 (len _ (le_inf valuationBound.1 my.1) (inf_le_left.trans valuationBound.2))
  have e₃ := abs_le.1 (relLeAdd2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [RLat.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end APF.PPM.WittGeo
end
end

/- P.M71008 -/
section
noncomputable section
namespace APF.PPM

def evalNeZero_5 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : Pt (ZMod (p ^ n))) : WCP.Pt p (Fin 7) K :=
  WCP.wittVec2 p K fun l => ((z l).val : ℤ)

def submodSubfield_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    IhCases (Pt (ZMod (p ^ n))) → Submodule K (WCP.DualCarrier p (WCP.depAux_17 n) K N)
  | .t z T θ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep4 (WCP.depAux_17 n) K (evalNeZero_5 p K z) (WCP.valLtOne2 T) (θ * N))
  | .c ω γ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep6 p (WCP.depAux_17 n) K (fun l => (ω l : ℝ)) (γ * N))

def relativeFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B

def primeSubmod_2 : primeSubmod := fun p _ n N x y =>
  relativeFinrank (x.eval (submodSubfield_11 p (ResGeo.PFC p) n N)) (y.eval (submodSubfield_11 p (ResGeo.PFC p) n N)) /
    Module.finrank (ResGeo.PFC p) (WCP.DualCarrier p (WCP.depAux_17 n) (ResGeo.PFC p) N)

end APF.PPM
end
end

/- P.M61225 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def SrCan.Pair (S : SrCan dep) (Z : S.Ω.Sub Unit) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : Prop :=
  (∃ z T θ, (evalEqZero3 dep T).Nonempty ∧ Z = S.subAux_73 z T θ ∧ b = S.submodDep_11 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.subAux_74 ω γ ∧ b = S.submodDep_12 ω γ
private theorem evalEq_200 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : sm6 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', inf]

namespace SrCan
variable (S : SrCan dep) (t : WCP.inrE dep → ℕ) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))
private theorem subDepEq_6 : S.subDep t (b ⊔ b') = S.subDep t b ⊔ S.subDep t b' := by
  rw [subDep, Submodule.map_sup, singleEqEq_5, subDep, subDep]
private theorem subDepEq_7 : S.subDep t (b ⊓ b') = S.subDep t b ⊓ S.subDep t b' := by
  rw [subDep, Submodule.map_inf _ S.h.bas.equivFun.injective, singleEqEq_3, subDep, subDep]
private theorem finrankEq_7 : rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [subDep, singleEqRk, LinearEquiv.finrank_map_eq]
private theorem rkEqDep2 :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem cardPos : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
private theorem cardNonneg_6 : 0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.rkEqDep2)
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
private theorem analyticAtFinrank {e : ℝ} (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |relativeFinrank b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (relativeFinrank b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 S.cardPos
  obtain ⟨low, high⟩ := S.cardNonneg_6 b b'
  have factor : relativeFinrank b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [S.rkEqDep2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end SrCan

theorem SrCan.relEqEval (S : SrCan dep) (t : WCP.inrE dep → ℕ) {α : Type}
    (b : α → Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (x y : sm6 α) :
    RLat.rel (x.eval fun a => S.subDep t (b a)) (y.eval fun a => S.subDep t (b a)) =
      relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t) := by
  rw [evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), RLat.relEqSub2, ← S.subDepEq_6,
    subCardEq, subCardEq, S.finrankEq_7, S.finrankEq_7, relativeFinrank, sub_mul]

private theorem DepCond_6.depGt {Q Q' : SrCan dep → ℝ → Prop} (h : DepCond_6 dep Q) (h' : DepCond_6 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    DepCond_6 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', hDep_13, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ hDep_13, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem SrCan.analyticAtBound (S : SrCan dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]

private theorem subDepLeMax (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (depLeAnalyticAt dep C₀).depGt (elimInrGe dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.analyticAtBound le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.analyticAtBound le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

/-- 逐步推得维数的比较关系。 -/
theorem forAllDataGtPair (dep : ι → ℕ) : DepCond_6 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := appE2 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((subDepLeMax dep C₀).depGt (zBound dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.analyticAtBound le)).depGt (disjointUnionA dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.analyticAtBound le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.analyticAtBound le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨encodeBd, addBd58⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) (addBd58 t ht)
    (hx.mono fun a => encodeBd t ht _ _) (hy.mono fun a => encodeBd t ht _ _)
  have finrankDim_2 := S.analyticAtFinrank t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end APF.PPM.WittGeo
end
end

/- P.M21260 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open WittGeo

private theorem mulVecLinAux_3 {α β : Type} {q : β → Prop} {f : α → β} {x : sm6 α} (h : x.ForAllA fun a => q (f a)) :
    (x.map f).ForAllA q := sm6.ForAllA.accCard (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h

private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SrLam) : (a.map f).SrLam := by
  cases a <;> exact h

private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {σ : ℝ}
  {E : mat2 n → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E)) {P : BindD}

private theorem equivFinE (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := PPM.WCP.depAux_17 n) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩

variable (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N)
abbrev WittGeo.mulPosIffOfPosLeft_2 : SrCan (PPM.WCP.depAux_17 n) := ⟨p, W.M, σ ^ 2, d.midMem, P, ok, D, m, hCutEqMin, h⟩

private theorem evalEqZero (hn : 0 < n) {s : UFRep} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SrLam) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt2 ζ E σ)) (submodSubfield_11 p (ResGeo.PFC p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn ha.1, depE7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, valMap d hA hN hΔ ω γ, rfl⟩
end Prime

/-- 逐步推得关于SubmodForAllDataCond_2的断言。 -/
theorem sumMemMap : SubmodForAllDataCond_2 matrixAux_219 primeSubmod_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WCP.depAux_17 n)
  set k : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WCP.inrE (WCP.depAux_17 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff (WCP.depAux_17 n)) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp val primesAux_25
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨fromBlocksE⟩ := ValMvP.blocks ex (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E) (fIffLtN hn) (elimInrFIffGt valE2)
  let d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E) := ⟨ex, fIffLtN hn, elimInrFIffGt valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin h
  have analyticAtA : primesAux_25 = S.X.analyticAtA S.P := congrArg₂ RLat.rel (dep25 d InrGtCond) (dep24 d InrGtCond EmptyCarrier hMulEq_53)
  have pair := evalEqZero d ok hCutEqMin h hn (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) _ (fun a => (UFRep.S ⟨A, ε, hA, εpos⟩ n a).eval (prodGt2 ζ E σ))
      (submodSubfield_11 p (ResGeo.PFC p) n P.N) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))
      (mulVecLinAux_3 ((hok q hq).1.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
      (mulVecLinAux_3 ((hok q hq).2.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [val, sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    rw [atomSupEq, atomSupEq]
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88

end APF.PPM
end
end

/- P.M56484 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)

namespace IhCases
variable {ι V : Type}
end IhCases

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def submodSubfield_11 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (wittVec2 p _ (y z)) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def comapA (x x' : sm6 (IhCases ι V)) : ℝ :=
  relativeFinrank (x.eval (submodSubfield_11 p dep N y)) (x'.eval (submodSubfield_11 p dep N y)) / Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end

namespace FinRules
variable (T : FinRules)
def RulesSumCond_2 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (comapA p T.dep N y r.S f.P + comapA p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, intHt (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * intHt (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ intHt (y r.z f.ϖ) ∧
          2 * intHt (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def ValConj (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J

end FinRules
def ComputableMonotoneCond : Prop := ∀ T : FinRules, T.ArBd → ∃ J₀ Q : ℕ, T.ValConj J₀ Q

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
end
open NumberField in
def NumFieldFinrankCond_11 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end Arithmetic
end
end
end

/- P.M38138 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)

section tightA
variable {ι : Type} (dep : ι → ℕ)

variable {dep}
def DepTight.ElimInr2 {V : Type} (x : DepTight dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

namespace UFRep
variable (dep) (s : UFRep) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
end UFRep
end tightA

section PairUpper
variable {ι : Type}

def NatAbsMin (R : UFTopUnif) (τ : ι → ℝ≥0) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def LogMaxCond (R : UFTopUnif) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def residueFieldValSubring (i m : ℕ) (x : ι → unifOnA) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 将 𝔏、val 等组织成一组数据。 -/
structure MatrixDepTightData (X : mat7) (R : UFTopUnif) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CRL 𝔏]
  val : DepTight dep (ι → unifOnA) → 𝔏
  Tight : (ι → unifOnA) → Set 𝔏
  ixA : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, NatAbsMin R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : InrD dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTight dep (ι → unifOnA), NatAbsMin R τ x.y → x.ElimInr2 → val x ∈ Tight x.y
  valuationPrimesMembership_2 : ∀ x : DepTight dep (ι → unifOnA), LogMaxCond R x.y → x.ElimInr2 → val x ∈ Tight 0
  hTightMembership_2 : ∀ z, NatAbsMin R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, NatAbsMin R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤
      (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R →
      2 * (valSr.fin u).depth R < τ l →
    0 ≤ g → NatAbsMin R τ z → z l = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = l then 1 else 0) →
    ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    NatAbsMin R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (InrD.submatId β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (InrD.submatId β), γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 dep → ResGeo.MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ ResGeo.LocU fun ω α => E p α ω
  facBd : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight dep (ι → unifOnA)), x.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    x'.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel
        ((x.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes
      (𝓝 (RLat.rel (x.eval val) (x'.eval val)))

private abbrev fieldProjectionType38138 {T : Sort*} (_ : T) := T
instance fieldProjection38138Aux1Part0 : fieldProjectionType38138 @MatrixDepTightData.rk := @MatrixDepTightData.rk

variable {dep}
def MatrixDepTightData.eval {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep)
    {V : Type} (Y : V → ι → unifOnA)
    (x : sm6 (IhCases ι V)) : W.𝔏 :=
  (x.accCard fun a => UFRep.S dep s (ptA Y a)).eval W.val
end PairUpper

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ}
def relDep (s : UFRep) (ζ : Ultralimits.BotCases W n) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  RLat.rel ((UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
      ((UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
end Mod

end Arithmetic.G
end
end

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

/- P.M95527 -/
section
section

open scoped BigOperators
noncomputable section
namespace Arithmetic.modularCard
open APF APF.PPM.WCP MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

abbrev LtA (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace LtA
variable {r : ℕ}
abbrev coeffGt : LtA r := .inl 0
abbrev equivPerm_2 : LtA r := .inl 1
abbrev aevalEqCoeff : LtA r := .inl 2
abbrev b0A : LtA r := .inl 3
abbrev a : LtA r := .inl 4
abbrev b : LtA r := .inl 5
abbrev c : LtA r := .inl 6
abbrev m : LtA r := .inl 7
abbrev s : LtA r := .inl 8
abbrev t : LtA r := .inl 9
abbrev maxLeRange : LtA r := .inl 10
abbrev q (i : Fin 3) : LtA r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : LtA r := .inr (.inr (v, j))
end LtA

def rkEqSm (r : ℕ) (v : Fin 3) : MvPolynomial (LtA r) ℤ := ∏ j, X (LtA.u v j) ^ ex r j
def mvP4 (r : ℕ) : MvPolynomial (LtA r) ℤ := ∏ v, ∏ j, X (LtA.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (LtA r) ℤ :=
  ![X LtA.aevalEqCoeff - rkEqSm r 0 * (rkEqSm r 2 * X (LtA.q 1) + X LtA.equivPerm_2 ^ r * rkEqSm r 1 * X (LtA.q 2)),
    X LtA.b0A - rkEqSm r 1 * (rkEqSm r 2 * X (LtA.q 0) - X LtA.coeffGt ^ r * rkEqSm r 0 * X (LtA.q 2)),
    X LtA.a - X LtA.coeffGt ^ r * X LtA.aevalEqCoeff,
    X LtA.b - X LtA.equivPerm_2 ^ r * X LtA.b0A,
    X LtA.c - (X LtA.a + X LtA.b),
    X LtA.m - (X LtA.s * X LtA.b + X LtA.t * X LtA.a),
    X LtA.maxLeRange - mvP4 r]
def mvPIffVal (r : ℕ) : ℕ → LtA r
  | 0 => LtA.maxLeRange
  | _ + 1 => LtA.c

def sm26 (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def sgEquiv (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def germFilter (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => sm26 m * (l - (2 * s + 1))
  | j + 1 => sgEquiv d κ (j + 1)
def gam (d r s l m κ : ℕ) (τ : LtA r → ℝ) : ℕ → ℝ
  | 0 => d * sm26 m * ((τ LtA.aevalEqCoeff + τ LtA.b0A) * (l + s) + (τ LtA.coeffGt + τ LtA.equivPerm_2) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ LtA.a) (max (τ LtA.b) (τ LtA.c)) +
      ((d - 1) * τ LtA.c + τ LtA.m) * ∑ i ∈ Finset.range (j + 1), (sgEquiv d κ (i + 1) : ℝ)
def powEqMul (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (sm26 m * (l + s + 1) + sgEquiv d κ (d + 1))

def submodAux_180 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : LtA r → ℝ) (γ : ℕ → ℝ)
    (g : ℕ → ℕ) :
    ℕ → Submodule K (psIdl K fun _ : LtA r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => aevalId p (fun _ : LtA r × Fin d => m + 1) K (y, x.2)) (rel r x.1))
        (fun x => τ x.1) γ
    fun j _ => (∏ i, grpOver p _ K (X (mvPIffVal r j, i))) ^ g j

def CardPrimeCond : Prop :=
  ∀ s l m κ d r k : ℕ, IsDomIsUnit s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → powEqMul d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : LtA r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      grpOver p _ (ResGeo.PFC p) (∏ i, X (LtA.c, i) ^ e i * X (LtA.m, i) ^ e' i) ∈
        submodAux_180 p (ResGeo.PFC p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def varLocalHeight (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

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

def NumFieldLmulCharpolyCond (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x →
      cF d r * logDiscr F ≤ AbcStatement.ht x →
      ∃ (h : ℝ) (z : LtA r → 𝓞 F), AbcStatement.ht x ≤ h ∧ RelAevalAllRelData d r (δ / 2 ^ (d + 2)) h (cF d r * logDiscr F) z

def lamEqMatrix (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def lamE (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def matrixAux_63 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := lamEqMatrix d t * cF d (lamEqMatrix d t) + J₀ + Q + 1

def MaxCandidateOrderCond : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), NumFieldLmulCharpolyCond cF → CardPrimeCond → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d →
      IsDomIsUnit s (lamE s d t) m κ →
    NumFieldFinrankCond_11 d (LtA (lamEqMatrix d t)) (Fin 7) (m + 1) (d + 1) (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ) J₀ Q →
    AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t J₀ Q)

end Arithmetic.modularCard
end
end
end

/- P.M33352 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard

abbrev arithmeticAux_2 (r m : ℕ) : LtA r → ℕ := fun _ => m + 1

end Arithmetic.A
end
end

/- P.M23309 -/
section
section

noncomputable section
namespace Arithmetic
open modularCard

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

theorem unfoldLe (d t : ℕ) : 2 ≤ lamEqMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamEqMatrix
  nlinarith

theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)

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

def MonomTotalDegreeCond (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem mvPolyAux_621 : MonomTotalDegreeCond (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem MonomTotalDegreeCond.mono (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : MonomTotalDegreeCond f n' := ⟨hf.1, hf.2.trans h⟩
theorem MonomTotalDegreeCond.mul (hf : MonomTotalDegreeCond f n) (hg : MonomTotalDegreeCond g n') : MonomTotalDegreeCond (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem MonomTotalDegreeCond.pow (hf : MonomTotalDegreeCond f n) (e : ℕ) : MonomTotalDegreeCond (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact mvPolyAux_621
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem MonomTotalDegreeCond.valLePow (hf : MonomTotalDegreeCond f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Bd.midFldGt (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

section Field
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := Real.log_nonneg (le_max_left _ _)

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

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def uniqueFactorMonoidAux {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def MaxDerivationCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧
  (x ≠ 0 → 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x) ∧
      (x ≠ 0 → y ≠ 0 → logNorm (x * y) = logNorm x + logNorm y) ∧
  ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n ∧ logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)|

def NumFieldFinrankCond_62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  finrank ℚ F * AbcStatement.ht ((a : F) / c) + Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
    logNorm c + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c)))

def PrimePowerGroupingBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ I :
    Ideal (𝓞 F), I ≠ ⊥ →
  ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
    (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - uniqueFactorMonoidAux I ≤
      ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ)

def NumMap : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F),
  AbcStatement.ht (y + 1) ≤ AbcStatement.ht y + Real.log 2 ∧ AbcStatement.ht (2 * y) ≤ AbcStatement.ht y + Real.log 2 ∧
  AbcStatement.ht y⁻¹ = AbcStatement.ht y ∧ AbcStatement.ht (y ^ 2) = 2 * AbcStatement.ht y ∧ AbcStatement.ht (-y) = AbcStatement.ht y

end Arithmetic.F
end
end

/- P.M01568 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard

namespace NormEqProdEmbeddingsHxyTheory
variable {F : Type} [Field F] [NumberField F]

theorem normLeHouse (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem heightLeFinrank_4 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem comapEqMul : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem absNormBound (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem prodEqNorm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine heightLeFinrank_4 _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (normLeHouse _ φ) (normLeHouse _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

/-- 给出 varLocalHeight (x + y) 的上界。 -/
theorem addLeMax_9 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine heightLeFinrank_4 _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (normLeHouse _ φ) (normLeHouse _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (varLocalHeight x) (varLocalHeight y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc varLocalHeight (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := by linarith

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold varLocalHeight
  rw [this]

/-- 给出 varLocalHeight x 的上界。 -/
theorem finrankBound_47 (x y : 𝓞 F) (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := by
  classical
  have hMaxEqLeMaxLeft_4 : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prodEqNorm y
  have hN1 := absNormBound y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have hrestA : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (normLeHouse (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              comapEqMul]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (normLeHouse _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' hrestA (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hMaxEqLeMaxLeft_4)) (heightLeFinrank_4 _ hB key)
  have hd1Aux : 1 ≤ finrank ℚ F := Module.finrank_pos
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc varLocalHeight x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hd1Aux,
            Nat.cast_one]
        rfl

theorem finrankNonneg_2 (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ logNorm x ∧ logNorm x ≤ finrank ℚ F * varLocalHeight x := by
  have h1 := absNormBound x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (normLeFinrank x)⟩
  unfold logNorm intHt
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem mulEqAdd_61 (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : logNorm (x * y) =
    logNorm x + logNorm y := by
  have h1 := absNormBound x hx
  have h2 := absNormBound y hy
  unfold logNorm
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    heightLeFinrank_4 _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have hNeA : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, comapEqMul]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := hNeA
  have hgeAux : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := normLeHouse (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold varLocalHeight intHt
  rw [le_antisymm hle' hgeAux]

theorem finrankEq_54 (n : ℤ) : logNorm (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold logNorm
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end NormEqProdEmbeddingsHxyTheory

theorem finrankBoundFinrankNonneg : MaxDerivationCond := by
  intro F _ _ x y
  exact ⟨NormEqProdEmbeddingsHxyTheory.mulLeAdd_4 x y, NormEqProdEmbeddingsHxyTheory.addLeMax_9 x y, NormEqProdEmbeddingsHxyTheory.houseCanonicalEmbeddingEq x,
      valueNonneg_7 x,
    fun hy => NormEqProdEmbeddingsHxyTheory.finrankBound_47 x y hy, fun hx => NormEqProdEmbeddingsHxyTheory.finrankNonneg_2 x hx,
    fun hx hy => NormEqProdEmbeddingsHxyTheory.mulEqAdd_61 x y hx hy,
    fun n => ⟨NormEqProdEmbeddingsHxyTheory.arithmeticEqLog n, NormEqProdEmbeddingsHxyTheory.finrankEq_54 n⟩⟩

end Arithmetic.F
end
end

/- P.M79669 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

section DvdNotDvdNotUnit
variable {F : Type} [Field F] [NumberField F]

theorem normFinrankEqLog (x : 𝓞 F) : logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem idealEq_60 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem normFinrankEq {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [normFinrankEqLog, idealEq_60]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, normFinrankEqLog]

theorem rangeEqAdd_9 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sumLePow_8 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := rangeEqAdd_9 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have h6Aux : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem valueNonpos_20 (hL : MaxDerivationCond) : varLocalHeight (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [intHt]

theorem powLeMul_21 (hL : MaxDerivationCond) (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => simpa using valueNonpos_20 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem prodLeSum_4 (hL : MaxDerivationCond) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    varLocalHeight (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * varLocalHeight (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueNonpos_20 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, powLeMul_21 hL (u a) (k a)]

end DvdNotDvdNotUnit

end Arithmetic.F
end
end

/- P.M91635 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module

section aux
variable {K : Type} [Field K] [NumberField K]

private lemma valueNonneg_222 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _

private lemma oneBound_180 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r

/-- 用归纳法证明 w (y : K) ≤ max (w a) (w c) ^ n。 -/
private lemma maxBound_41 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using oneBound_180 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1))
        hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (valueNonneg_222 w _)
          (pow_nonneg (le_max_of_le_left (valueNonneg_222 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)

end aux

section aux2
variable {K : Type} [Field K] [NumberField K]

private lemma powEqIdeal_2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩

/-- 由双向不等式得到 max (w a) (w c) ^ n = w (g : K)。 -/
private lemma maxEq_40 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) :
    max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (valueNonneg_222 w _) (oneBound_180 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact maxBound_41 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)

end aux2

section aux3
variable {K : Type} [Field K] [NumberField K]

/-- 清除分母后证明左端表达式等于 |((Algebra.norm ℤ c : ℤ) : ℝ)|。 -/
private lemma finitePlaceEq_2 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := powEqIdeal_2 I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKImpl : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKImpl)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (valueNonneg_222 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKImpl, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, maxEq_40 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqImpl : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqImpl, ← map_pow (Algebra.norm ℚ) (c : K) n,
        ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKImpl)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  -- 清除分母，将等式或不等式化为整式运算。
  field_simp

end aux3

/-- 清除分母后证明条件 NumFieldFinrankCond_62。 -/
theorem finrankCastPos_2 : NumFieldFinrankCond_62 := by
  intro F _ _ a c hc
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : (finrank ℚ F : ℝ) * AbcStatement.ht ((a : F) / c) = Height.logHeight₁ ((a : F) / c) := by
    unfold AbcStatement.ht; field_simp
  have h2 : Height.logHeight₁ ((a : F) / c) = Real.log (Height.mulHeight₁ ((a : F) / c)) := rfl
  rw [h1, h2, NumberField.mulHeight₁_eq]
  have hinf : 0 < ∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
  have hLogEq_63 : Real.log (∏ v : InfinitePlace F, max (v ((a : F) / c)) 1 ^ v.mult) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w ((a : F) / c))) := by
    rw [Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hCEq_3 : c ∈ Ideal.span {a, c} := Ideal.subset_span (by simp)
  have hI : Ideal.span {a, c} ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  have hIdealEqPosOfNeZero_2 : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, c}) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)))
  have hNBound_5 : 0 < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
  have hFinitePlaceEq_5 : (∏ᶠ w : FinitePlace F, max (w ((a : F) / c)) 1) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| / (Ideal.absNorm (Ideal.span {a, c}) : ℝ) := by
    rw [eq_div_iff hIdealEqPosOfNeZero_2.ne']; exact finitePlaceEq_2 a c hc
  rw [Real.log_mul hinf.ne' (by rw [hFinitePlaceEq_5]; exact (div_pos hNBound_5 hIdealEqPosOfNeZero_2).ne'), hFinitePlaceEq_5,
    Real.log_div hNBound_5.ne' hIdealEqPosOfNeZero_2.ne', hLogEq_63]
  unfold logNorm
  ring

end Arithmetic.F
end
end

/- P.M82907 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField UniqueFactorizationMonoid
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex idlInc down)

namespace ProdMultisetCountCountPosTheory

theorem idealInclusionEq_17 {r v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧
    down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem idealInclusionEq_14 {r v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem idealInclusionLeV {r v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r

theorem mulLeIdealInclusion {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * down r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def idealAux_22 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
    P ^ down r ((normalizedFactors I).count P)

theorem normalizedFactorsPos {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem idealNeZero_2 {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

omit [DecidableEq (Ideal (𝓞 F))] in
theorem logEq_74 (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem normalizedFactorsEqI {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem idealEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, idealAux_22 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (idlInc r ((normalizedFactors I).count P)) * down r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => idlInc r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [idealAux_22, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem logEqNormalizedFactors (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with idlInc r ((normalizedFactors I).count P) = j,
        (down r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [idealAux_22]
  exact logEq_74 _ _ fun P hP => idealNeZero_2 (Finset.mem_filter.1 hP).1

end ProdMultisetCountCountPosTheory

open ProdMultisetCountCountPosTheory in
/-- 逐步推得条件 PrimePowerGroupingBound。 -/
theorem group_prime_powers_with_radical_bound : PrimePowerGroupingBound := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨idealAux_22 r I, ?_, ?_⟩
  · rw [idealEqNormalizedFactors]
    conv_rhs => rw [← normalizedFactorsEqI hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (idealInclusionLeV (normalizedFactorsPos hP))
  · have hLogEqArith : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← normalizedFactorsEqI hI]
      exact logEq_74 _ _ fun P hP => idealNeZero_2 hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (idealAux_22 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (idlInc r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((down r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [logEqNormalizedFactors, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => idlInc r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, hLogEqArith, uniqueFactorMonoidAux, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := mulLeIdealInclusion hr1 (normalizedFactorsPos hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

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
def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.E

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits MvPolynomial modularCard
open APF.PPM (sm6 UFRep)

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
def ComputableMonotoneCond_3 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ DepCardCond_2 F
def RulesSumCond (T : FinRules) (len : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

end Arithmetic.E
end
end

/- P.M47063 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM.WCP MvPolynomial NumberField modularCard
open APF.PPM (sm6 relativeFinrank)

abbrev WittVectorSubfieldCarrier (p : ℕ) [Fact p.Prime] : Type := WittVector p (ResGeo.PFC p)

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  intHt (Algebra.norm ℤ x) / Module.finrank ℚ F

def TotalDegreeCoeffCond {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * varLocalHeight (ρ.coeff a) ≤ J

def submodSubfield_6 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  null (φ := Unit) p (ResGeo.PFC p) n k
    (fun i => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
    fun j _ => grpOver p _ _ (X (u j)) ^ g j

def SubmodSubfieldSubfieldCond (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ submodSubfield_6 p n k ρ u g τ γ s, ev (ResGeo.PFC p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
  (n s k Q : ℕ) (J : ℝ)

def MvPolyEvalCond_30 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ)
      (M : 𝓞 F),
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) →
    M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmodSubfieldSubfieldCond p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def ArithAllDegreesFormCond_6 : Prop := MvPolyEvalCond_30 F ι κ n s k Q J fun u => u ≠ 0

def HouseCond : Prop := MvPolyEvalCond_30 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def NormFinrankPrimeCond_2 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤
        g j * (logNorm (w j) / J)) →
    M ≠ 0 → logNorm M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, TotalDegreeCoeffCond k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittVectorSubfieldCarrier p, (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
          SubmodSubfieldSubfieldCond p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittVectorSubfieldCarrier p)
def submodSubfield_13 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (y z) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def evalSubmodSubfield (x x' : sm6 (IhCases ι V)) : ℝ :=
  relativeFinrank (x.eval (submodSubfield_13 p dep N y)) (x'.eval (submodSubfield_13 p dep N y)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : FinRules)

structure AdmLogSmallMachineData (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) :
    Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧
      Q * (varLocalHeight (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * logNorm (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J

variable (F) in
def NormFinrankPrimeCond_3 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → logNorm M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, AdmLogSmallMachineData T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → WittVectorSubfieldCarrier p,
        (∀ v l, (q : WittVectorSubfieldCarrier p) ^ e v l * y' v l =
            (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.RulesSumCond T (evalSubmodSubfield p T.dep N y') (fun v l => logNorm (y v l) / J) (1 / T.k)
end Machine

def RulesCond (T : FinRules) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def NumFieldRulesCondCond (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : FinRules) (J : ℝ), T.ArBd → RulesCond T →
      (∀ l, T.τ l ≤ 1) →
    sizeMvPoly (B T.k) F ≤ J → NormFinrankPrimeCond_3 F T (B T.k) J

end Arithmetic.AllDegreesForm

namespace Arithmetic.AllDegreesForm
def arithmeticAllDegreesForm_9 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)

end Arithmetic.AllDegreesForm
end
end

/- P.M38318 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

def MatrixIntermediateFieldCond_3 : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → arTuple4 l M ≤ arTuple4 l' M') ∧
  ∀ l M, arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)

end Arithmetic.ConstTuple
end
end

/- P.M02966 -/
section

end
