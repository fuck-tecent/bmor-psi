import Mathlib

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.Complex -/
section
noncomputable section
namespace Arithmetic.FourTermSeventhPowers
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def logLeNatAbs (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def primrecSucc (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure IsHomogeneousSubalgebraCondition {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure DualNumberInProof (D : Derivation K F F) where
  finsuppStrictBound : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : finsuppStrictBound p < 1
  hPrimrecSuccEqZero : ∀ g, primrecSucc (finsuppStrictBound g) = 0
  size : ∀ d g, logLeNatAbs (w d g) = logLeNatAbs (finsuppStrictBound g)
  const : ∀ d (c : K), primrecSucc (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, finsuppStrictBound g = finsuppStrictBound (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | primrecSucc (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, primrecSucc (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, finsuppStrictBound (g - algebraMap K F c) < 1
  subgroupEquivIdentity : IsHomogeneousSubalgebraCondition p finsuppStrictBound δ0
  ap : ∀ d, IsHomogeneousSubalgebraCondition p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, finsuppStrictBound (δ d g - δ0 g - φ * D g) ≤ finsuppStrictBound p * finsuppStrictBound g

variable {p K F} {D : Derivation K F F}

def DualNumberInProof.AlgOfSizeQuotOfSizeCondition (S : DualNumberInProof p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.finsuppStrictBound (Polynomial.aeval s P) =
      P.support.sup fun n => S.finsuppStrictBound (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.finsuppStrictBound (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.finsuppStrictBound g

def DualNumberInProof.LeadInlCarrier (S : DualNumberInProof p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ primrecSucc (S.w d g)

def DualNumberInProof.AddSubgroupRealCondition (S : DualNumberInProof p K F D) (algebraMapIff : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, logLeNatAbs (u g) = 0) ∧ (∀ c : K, primrecSucc (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ primrecSucc (u g) → n ≤ primrecSucc (u (D g))) ∧ n - 1 ≤ primrecSucc (u (D g)) - primrecSucc (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ algebraMapIff, primrecSucc (S.w d g) = primrecSucc (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (algebraMapIff : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).LeadInlCarrier base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).AddSubgroupRealCondition (algebraMapIff ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ algebraMapIff ((S e.1).δ e.2), primrecSucc ((S e'.1).w e'.2 g) = -primrecSucc ((S e.1).w e.2 g) ∧
      logLeNatAbs ((S e'.1).w e'.2 g) = logLeNatAbs ((S e.1).w e.2 g) - len * primrecSucc ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.SubalgebraIdealCondition_2 {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex p K F D base algebraMapIff)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  mvPolynomialDistinct : ∀ x, (C.S x).AlgOfSizeQuotOfSizeCondition
  top : (C.S C.root).AddSubgroupRealCondition (algebraMapIff ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  edgeInProof_3 : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ primrecSucc ((C.S x).w d g))

def univImage (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def PrimePadicAlgClCondition : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def IsAlgClosedCharZeroCondition : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (algebraMapIff : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (algebraMapIff δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base algebraMapIff,
      Nonempty (C.SubalgebraIdealCondition_2 (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def UniformCondition : Prop := PrimePadicAlgClCondition → IsAlgClosedCharZeroCondition

def PrimeIsAlgClosedCondition_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → IsHomogeneousSubalgebraCondition p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def PrimeCharZeroCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → IsHomogeneousSubalgebraCondition p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def ZetaCondition : Prop := PrimeIsAlgClosedCondition_12 ∧ PrimeCharZeroCondition

end Arithmetic.FourTermSeventhPowers
end
end

/- Source module PadicValuationGraphs.Place -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def PlaceImpl (u : Valuation F Γ) : Prop := (∀ g, logLeNatAbs (u g) = 0) ∧ ∀ c : K, primrecSucc (u (algebraMap K F c)) = 0

variable {K}
structure PairSpaceCondition (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, PlaceImpl K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, PlaceImpl K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def generatorsCondition (p : ℕ) (K : Type) [Field K] [Algebra K F] (algebraMapIff : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ algebraMapIff, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def MeasureSubgroupEquivCondition (S : DualNumberInProof p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.finsuppStrictBound (primrecSucc (S.w d g) * algebraMap K F c) ≤ S.finsuppStrictBound (D g / g) ∧
  ∀ κ : K, S.finsuppStrictBound (D g / g - algebraMap K F κ) < S.finsuppStrictBound (algebraMap K F κ) →
    S.finsuppStrictBound (primrecSucc (S.w d g) * algebraMap K F c) = S.finsuppStrictBound (algebraMap K F κ)

structure Core {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex p K F D base algebraMapIff) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  toFunInvFun : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ MeasureSubgroupEquivCondition (C.S e.1) e.2 ∧ ∃ b, e.2 = toFunInvFun e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, PlaceImpl K u → (∃ g ∈ base, primrecSucc (u g) ≠ 0) →
    ∃ x d, generatorsCondition p K (algebraMapIff ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure NumberFieldSmoothCurveCondition_2 (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
def MaxCondition_5 : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : (PadicAlgCl p))‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : (PadicAlgCl p))‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : (PadicAlgCl p))‖

variable {p}
def subalgebraInProof (c a : (PadicAlgCl p)) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def IntegralIdentityLogCondition (c a ρ : (PadicAlgCl p)) : Prop := (subalgebraInProof c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure submoduleInProof_22 (D : Derivation (PadicAlgCl p) F F) (z : F) (c : (PadicAlgCl p)) where
  v : (PadicAlgCl p) → (PadicAlgCl p) → Valuation F Γ
  u : (PadicAlgCl p) → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, primrecSucc (v a ρ g) = 0
  norm : ∀ a ρ (t : (PadicAlgCl p)), logLeNatAbs (v a ρ ((algebraMap (PadicAlgCl p) F) t)) = Real.log ‖t‖
  algebraicIndependentIdentity : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∀ P : (PadicAlgCl p)[X],
    v a ρ (aeval ((z - (algebraMap (PadicAlgCl p) F) a) / (algebraMap (PadicAlgCl p) F) ρ) P) = P.support.sup fun n => v a ρ ((algebraMap (PadicAlgCl p) F) (P.coeff n))
  statement_eq_proof_type : ∀ a ρ b σ, IntegralIdentityLogCondition c a ρ → IntegralIdentityLogCondition c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, subalgebraInProof c a → PlaceImpl (PadicAlgCl p) (u a) ∧ primrecSucc (u a (z - (algebraMap (PadicAlgCl p) F) a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : (PadicAlgCl p)[X], (∀ a ρ, IntegralIdentityLogCondition c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, subalgebraInProof c a → ∃ t : (PadicAlgCl p), ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - (algebraMap (PadicAlgCl p) F) t) < 1
  dense : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∀ g (t : (PadicAlgCl p)), t ≠ 0 → ∃ P Q : (PadicAlgCl p)[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ ((algebraMap (PadicAlgCl p) F) t)
  evalBoundInProof : ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∀ g, v a ρ (D g * (algebraMap (PadicAlgCl p) F) ρ) ≤ v a ρ g * v a ρ (D z)

structure EtaleCoordinates (D : Derivation (PadicAlgCl p) F F) (z : F) (c : (PadicAlgCl p)) extends submoduleInProof_22 D z c where
  δ : (PadicAlgCl p) → F → F
  ap : ∀ a ρ, IntegralIdentityLogCondition c a ρ → IsHomogeneousSubalgebraCondition p (v a ρ) (δ a)
  coeffEqSupport : ∀ a (t : (PadicAlgCl p)), δ a ((algebraMap (PadicAlgCl p) F) t) = (algebraMap (PadicAlgCl p) F) (t * l t)
  compat : ∀ a b ρ, IntegralIdentityLogCondition c a ρ → IntegralIdentityLogCondition c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  fueterPolyaConjectureStatement : ∀ a b g, subalgebraInProof c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, subalgebraInProof c a → u a (δ a g) ≤ u a g ∧ ∀ t : (PadicAlgCl p), t ≠ 0 → u a (g - (algebraMap (PadicAlgCl p) F) t) < 1 →
    ∃ t' : (PadicAlgCl p), u a (δ a g - (algebraMap (PadicAlgCl p) F) t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : (PadicAlgCl p))‖ * ‖t‖

variable {l}
def EtaleCoordinates.Germ {D : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : EtaleCoordinates l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, IntegralIdentityLogCondition c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      logLeNatAbs (H.v 0 ρ g) = logLeNatAbs (w g) + primrecSucc (w g) * Real.log ‖if b then ρ else c / ρ‖

def EtaleCoordinates.EtaleCoordinatesCondition_4 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : EtaleCoordinates l D z c) : Prop :=
  ∃ κ : (PadicAlgCl p), κ ≠ 0 ∧ ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (D z / ((algebraMap (PadicAlgCl p) F) κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure GenIndexLocRedData (D : Derivation (PadicAlgCl p) F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof p (PadicAlgCl p) F D
  I : Type
  z : I → F
  c : I → (PadicAlgCl p)
  H : ∀ i, EtaleCoordinates l D (z i) (c i)
  polynomialInProof : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective polynomialInProof
  gEqInl : ∀ i b, (b = false → c i ≠ 0) → ∃ e, polynomialInProof e = (i, b)
  germ : ∀ e, (H (polynomialInProof e).1).Germ (polynomialInProof e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (polynomialInProof e).1).δ 0
  dirInProof : ∀ i, (H i).EtaleCoordinatesCondition_4
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (polynomialInProof ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (polynomialInProof ⟨y, d⟩).1 = (polynomialInProof ⟨y', d'⟩).1) root x
  mvPolynomialLeFinrank : ∀ g : F, {i | ∃ a, subalgebraInProof (c i) a ∧ primrecSucc ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, PlaceImpl (PadicAlgCl p) u → (∃ g, primrecSucc (u g) ≠ 0) → ∃ i a, subalgebraInProof (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure CharZeroMvPolynomialCondition_2 (z : F) (c : (PadicAlgCl p)) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p)) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental (PadicAlgCl p) z
  gen : (PadicAlgCl p)⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, (algebraMap (PadicAlgCl p) F) c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C ((algebraMap (PadicAlgCl p) F) c / z), X] Φ : F[X]).natDegree = Module.finrank (PadicAlgCl p)⟮z⟯ F

def detLog (z : F) (c : (PadicAlgCl p)) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, (algebraMap (PadicAlgCl p) F) c / z, η] A / MvPolynomial.aeval ![z, (algebraMap (PadicAlgCl p) F) c / z, η] B}

structure submoduleInProof_22.SignIdentityWittVectorCondition {D : Derivation (PadicAlgCl p) F F} {z : F} {c : (PadicAlgCl p)} (H : submoduleInProof_22 D z c) (η : F) : Prop where
  small : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ η < 1
  value : ∀ a, subalgebraInProof c a → ∃ t : (PadicAlgCl p), ‖t‖ < 1 ∧ H.u a (η - (algebraMap (PadicAlgCl p) F) t) < 1
  only : ∀ a u (t : (PadicAlgCl p)), subalgebraInProof c a → PlaceImpl (PadicAlgCl p) u → u (z - (algebraMap (PadicAlgCl p) F) a) < 1 → ‖t‖ < 1 → u (η - (algebraMap (PadicAlgCl p) F) t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def SubElimCondition (z : F) (c : (PadicAlgCl p)) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : (PadicAlgCl p)[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ detLog z c η ∧ aeval z P / (g * aeval z Q) ∈ detLog z c η
def lamInProof (α : (PadicAlgCl p)) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end Arithmetic.PadicValuationGraphs
end
end

/- Source module PadicValuationGraphs.SeventhPowerValuationData -/
section
noncomputable section
namespace Arithmetic.FourTermSeventhPowers
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure SubMatrixRelEqCases (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  atTopAlgebraMap : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def coordinateWronskian (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def deletedCoordinateMinor (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def lastPairSeventhPowerSum (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def submoduleSymbol (δ : F → F) (a : Fin 4 → F) : F :=
  lastPairSeventhPowerSum a * symbol D δ (lastPairSeventhPowerSum a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def polynomialInProof_46 (a : Fin 4 → F) : F := coordinateWronskian D a 2 3 ^ 5 * (coordinateWronskian D a 1 2 ^ 7 + coordinateWronskian D a 1 3 ^ 7) / a 1 ^ 24
def toFunInvFun (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def existsFrameFlat (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def maxCoordinateValuation : Γ := Finset.univ.sup fun i => w (a i)
def maxWronskianRatio : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) / maxCoordinateValuation w a ^ 2
def pairedWronskianRatio : Γ := max (w (coordinateWronskian D a 0 1)) (w (coordinateWronskian D a 2 3)) / maxCoordinateValuation w a ^ 2
def smallerPairValuationRatio : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / maxCoordinateValuation w a
def maxMinorValuationRatio : Γ := (Finset.univ.sup fun k => w (deletedCoordinateMinor D a (δ ∘ a) k)) / maxCoordinateValuation w a ^ 3
def maxNonnegative : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (submoduleSymbol D δ a) * maxCoordinateValuation w a ^ 3
  else w (deletedCoordinateMinor D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a then 2 else 0)) / maxCoordinateValuation w a ^ 3
def maxNonnegative_2 : Γ := max (max ((maxWronskianRatio D w a * pairedWronskianRatio D w a) ^ 12)
    ((w (lastPairSeventhPowerSum a) / maxCoordinateValuation w a ^ 7 * maxWronskianRatio D w a ^ 2) ^ 12 / smallerPairValuationRatio w a ^ 59))
  (max (smallerPairValuationRatio w a ^ 11 * maxWronskianRatio D w a ^ 10 * maxNonnegative D w δ a ^ 14) (smallerPairValuationRatio w a * maxNonnegative D w δ a ^ 24))
def dEqAdd : Γ :=
  if h : ∃ i, pairedWronskianRatio D w (toFunInvFun i a) < maxWronskianRatio D w a then maxNonnegative_2 D w δ (toFunInvFun h.choose a)
  else max (maxWronskianRatio D w a) (maxMinorValuationRatio D w δ a) ^ 24
def residueEqZero : Γ := ((∏ i, pairedWronskianRatio D w (toFunInvFun i a)) / maxWronskianRatio D w a) ^ 12

def algebraMapIdentity : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = coordinateWronskian D a i j}
def rangeEqTop : List F := List.ofFn a ++ List.ofFn (deletedCoordinateMinor D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (coordinateWronskian D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [lastPairSeventhPowerSum (toFunInvFun i a), submoduleSymbol D δ (toFunInvFun i a), polynomialInProof_46 D (toFunInvFun i a), polynomialInProof_46 D (existsFrameFlat (toFunInvFun i a))]
def algebraMapIff : Set F := univImage 400 (rangeEqTop D δ a)

def arithmeticInProof_224 {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := arithmeticInProof_224 (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  deletedCoordinateMinor D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def algebraMapLeMul {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def NumberFieldFractionalIdealCondition_3 : Prop := ∀ k, w (a k) = maxCoordinateValuation w a → ∀ i j,
  w ((algebraMapLeMul (sig D δ a k)).adjugate i j) < (maxWronskianRatio D w a * maxCoordinateValuation w a) ^ 2

end Arithmetic.FourTermSeventhPowers
end
end

/- Source module PadicValuationGraphs.IsCurveFunctionField -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

section SectionsConesFramesSeparatesData
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def regularDifferentials : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def functionFieldGenus : ℕ := finrank k (regularDifferentials k K)
def pointsImpl : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def TranscendentalAevalCondition (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def MordellImpl : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → functionFieldGenus F K = g → (pointsImpl F K).encard ≤ B
def CharZeroTrdegCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → TranscendentalAevalCondition f t y → functionFieldGenus k K = (f.natDegree - 1) / 2
def CastPosDefCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + functionFieldGenus k K = n * finrank k⟮t⟯ K + 1
def ModelIntermediateFieldCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end SectionsConesFramesSeparatesData

def NumberFieldMvPolynomialCondition_9 (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ pointsImpl k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def SquarefreeNatDegreeCondition (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ TranscendentalAevalCondition f t y
def BinaryPolynomialNatDegreeCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  functionFieldGenus k L ≤ 1 → (pointsImpl k L).Nonempty → SquarefreeNatDegreeCondition k L
def TopologicalSpaceNcardCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  ∀ g : L, g ≠ 0 → {O ∈ pointsImpl k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def DepTauCardDepData : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, CharZeroMvPolynomialCondition_2 z c η Φ → ∃ H : submoduleInProof_22 D z c, H.SignIdentityWittVectorCondition η
def OverSubmoduleCondition : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, CharZeroMvPolynomialCondition_2 z c η Φ → ∀ H : submoduleInProof_22 D z c, H.SignIdentityWittVectorCondition η → SubElimCondition z c η
def SpaceAnalyticAtCondition : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, MaxCondition_5 p l → CharZeroMvPolynomialCondition_2 z c η Φ → ∀ H : submoduleInProof_22 D z c, H.SignIdentityWittVectorCondition η →
  ∀ a ρ, IntegralIdentityLogCondition c a ρ → ∃ δ : F → F, IsHomogeneousSubalgebraCondition p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def MatrixLinearIndependentCondition : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, MaxCondition_5 p l → CharZeroMvPolynomialCondition_2 z c η Φ → D z ≠ 0 →
  ∃ H : EtaleCoordinates l D z c, H.tosubmoduleInProof_22.SignIdentityWittVectorCondition η ∧ SubElimCondition z c η
def RestrictIsOpenBaseSecData : Prop := Over fun p _ F _ _ D => ∀ l z c (H : EtaleCoordinates l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ IsHomogeneousSubalgebraCondition p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, logLeNatAbs (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def OverValuationCondition_4 : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', CharZeroMvPolynomialCondition_2 z (0 : PadicAlgCl p) η Φ →
  SubElimCondition z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, primrecSucc (w g) = 0) → (∀ t : PadicAlgCl p, logLeNatAbs (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ detLog z (0 : PadicAlgCl p) η, w g ≤ 1) → IsHomogeneousSubalgebraCondition p w δ → IsHomogeneousSubalgebraCondition p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def OverValuationConditionCondition : Prop := Over fun _ _ _ _ _ D => ∀ α x y, NumberFieldSmoothCurveCondition_2 D α x y → α ^ 3 ≠ 27 → PairSpaceCondition D
def ValuationCondition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (GenIndexLocRedData l D)
def OrderOfFinInfCondition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → 1 < ‖α‖ → Nonempty (GenIndexLocRedData l D)
def SubgroupSubalgebraCondition (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (algebraMapIff : (F → F) → Set F), base.Finite → (∀ δ, (algebraMapIff δ).Finite) →
    ∃ C : Complex p K F D base algebraMapIff, Nonempty (Core C)
def CardCondition_21 : Prop := Over fun p _ _ _ _ D => ∀ l, PairSpaceCondition D → GenIndexLocRedData l D → SubgroupSubalgebraCondition p D
def PrimePadicAlgClCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, lamInProof α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def AbsoluteValueCastCondition (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → TranscendentalAevalCondition f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ pointsImpl k L, ∃ u, PlaceImpl (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def ModelInProof : Prop := AbsoluteValueCastCondition fun _ _ _ _ _ D => ∃ α x y, lamInProof α ∧ NumberFieldSmoothCurveCondition_2 D α x y
def FilterCondition_3 : Prop := AbsoluteValueCastCondition fun p _ _ _ _ D => PairSpaceCondition D ∧ SubgroupSubalgebraCondition p D
def MvPolynomialPolynomialConstBallData : Prop := NumberFieldMvPolynomialCondition_9 SquarefreeNatDegreeCondition

def GermCondition : Prop := DepTauCardDepData → OverSubmoduleCondition → SpaceAnalyticAtCondition → MatrixLinearIndependentCondition
def BaseValuationConditionCondition : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → ValuationCondition
def CardConditionCondition_14 : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → OrderOfFinInfCondition
def RegularModelCondition : Prop := PrimePadicAlgClCondition_2 → ModelInProof
def ModelValuationConditionCondition : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → ValuationCondition → OrderOfFinInfCondition → CardCondition_21 → FilterCondition_3
def TaylorExpansionCondition_3 : Prop := CastPosDefCondition → CharZeroTrdegCondition → BinaryPolynomialNatDegreeCondition
def MordellCondition : Prop := ModelIntermediateFieldCondition → NumberFieldMvPolynomialCondition_9 fun _ _ _ _ _ => True
def AddSubmonoidProjectiveVarieties_5 : Prop := (NumberFieldMvPolynomialCondition_9 fun _ _ _ _ _ => True) → MordellImpl → BinaryPolynomialNatDegreeCondition → MvPolynomialPolynomialConstBallData

theorem neZeroEval (h0 : PrimePadicAlgClCondition) (h1 : DepTauCardDepData) (h2 : OverSubmoduleCondition) (h3 : SpaceAnalyticAtCondition) (h4 : GermCondition) (h5 : RestrictIsOpenBaseSecData) (h6Impl : OverValuationCondition_4)
    (h7 : OverValuationConditionCondition) (h8Impl : BaseValuationConditionCondition) (h9Impl : CardConditionCondition_14) (h10Impl : CardCondition_21) (h11Impl : PrimePadicAlgClCondition_2) (h12 : RegularModelCondition) (h13 : ModelValuationConditionCondition) : FilterCondition_3 :=
  h13 h0 (h12 h11Impl) h7 (h8Impl (h4 h1 h2 h3) h5 h6Impl h7) (h9Impl (h4 h1 h2 h3) h5 h6Impl h7) h10Impl

theorem mvPolynomialIff_13 (i1Impl : ModelIntermediateFieldCondition) (i2Impl : MordellImpl) (i3Impl : CastPosDefCondition) (i4Impl : CharZeroTrdegCondition) (h1 : TaylorExpansionCondition_3) (h2 : MordellCondition)
    (h3 : AddSubmonoidProjectiveVarieties_5) : MvPolynomialPolynomialConstBallData := h3 (h2 i1Impl) i2Impl (h1 i3Impl i4Impl)

end Arithmetic.PadicValuationGraphs
end
end

/- Source module PadicValuationGraphs.Nonnegative -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def MaxCondition_4 (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure BoundMaxOfFnData : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def subringIdentity (g : F) : F := D g / g
def jjImpl (g h : F) : F := symbol D δ g h / 2
def natDegreeIdentity (g h : F) : F :=
  jjImpl D δ g h ^ 2 + q g / g ^ 2 * subringIdentity D h ^ 2 + q h / h ^ 2 * subringIdentity D g ^ 2 + subringIdentity D g * subringIdentity D h
def size (g h : F) : Γ := max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
def prodMemF : F := natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3)
def gam_3 : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * natDegreeIdentity D δ q U b + b * subringIdentity D U * (subringIdentity D b - subringIdentity D U)) / (1 + b) ^ 2
def gam : F := subringIdentity D (u 0 / u 1) + subringIdentity D (u 2 / u 3)

structure SubMatrixRelEqCases : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  atTopAlgebraMap : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation w u ^ 2
def maxWronskianRatio : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def pairedWronskianRatio : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def matrixIdentityEqToP : Γ := w ((∏ i, u i) * jjImpl D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordinateValuation w u ^ 4
def nonnegativeMaxNonnegative : F := (u 0 + u 1) * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def CondSuccCondition : Prop := pairedWronskianRatio D w u < maxWronskianRatio D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def maxNonnegative : Γ := if CondSuccCondition D w u then w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7) * maxCoordinateValuation w u ^ 3
  else if w (u 0) = maxCoordinateValuation w u then matrixIdentityEqToP D w δ u else matrixIdentityEqToP D w δ (existsFrameFlat u)
def maxNonnegative_2 : Γ := max (max ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
    (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7))
  (max ((smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8) (maxNonnegative D w δ u ^ 14))
def NonnegativeMaxNonnegativeCondition : Prop := ∃ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u
def dEqAdd : Γ := if h : NonnegativeMaxNonnegativeCondition D w u then maxNonnegative_2 D w δ (toFunInvFun h.choose u)
  else max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def GamEquivCondition (E : F) : Prop := (CondSuccCondition D w u ∧ E = gam_3 D δ q u / u 0) ∨ ((∀ i, ¬ CondSuccCondition D w (toFunInvFun i u)) ∧
  ((w (u 0) = maxCoordinateValuation w u ∧ E = prodMemF D δ q u / u 0) ∨ (w (u 0) < maxCoordinateValuation w u ∧ w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u ∧
    E = u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2)))
def isUnitIffEval (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def SubmoduleCondition : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E < dEqAdd D w δ u
def ArithmeticLevelSevenCondition : Prop := ∀ i j, w (u i + u j) < maxCoordinateValuation w u

def algebraMapIdentity : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def rangeEqTop : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => subringIdentity D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => jjImpl D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => nonnegativeMaxNonnegative D δ (toFunInvFun i u)
def algebraMapIff : Set F := univImage 400 (rangeEqTop D δ u)

def normedFieldEqNorm (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2
  then isUnitIffEval w (u ∘ h.choose.1) h.choose.2 else 0
def gamEquiv : List F := [gam_3 D δ q u, prodMemF D δ q u,
  u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2,
  u 0 * subringIdentity D (u 0 / u 3) ^ 7 - u 1 * subringIdentity D (u 1 / u 3) ^ 7]
def univImageUniv : Set F := univImage 400 (rangeEqTop D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ))
def valuationIdentity (i : Fin 4) : ℤ := primrecSucc (w (u i)) - primrecSucc (maxCoordinateValuation w u)

end Arithmetic.LevelSeven
end
end

/- Source module DirectionalValuations.SrcEdge -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Arithmetic.FourTermSeventhPowers

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
def GenIndexLocRedData.AtTopMeasureCondition : Prop := ∀ i, ∃ η Φ, CharZeroMvPolynomialCondition_2 (A.z i) (A.c i) η Φ ∧ (A.H i).tosubmoduleInProof_22.SignIdentityWittVectorCondition η ∧ SubElimCondition (A.z i) (A.c i) η
def GenIndexLocRedData.SubmoduleMatrixCondition_3 (s : A.I × (PadicAlgCl p)) (w : Valuation F Γ) : Prop := (subalgebraInProof (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (primrecSucc (w (A.z s.1 - (algebraMap (PadicAlgCl p) F) s.2))) ∧
  ∀ g h, (∀ ρ, IntegralIdentityLogCondition (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def GenIndexLocRedData.drop (s : A.I × (PadicAlgCl p)) (w : Valuation F Γ) : ℤ := primrecSucc (w (A.z s.1 - (algebraMap (PadicAlgCl p) F) s.2)) - primrecSucc (w (D (A.z s.1)))
def GenIndexLocRedData.HyperbolicNumberFieldCondition (base : Set F) (s : A.I × (PadicAlgCl p)) (w : Valuation F Γ) : Prop := ∃ P : Set (PadicAlgCl p),
  (∀ b ∈ P, subalgebraInProof (A.c s.1) b ∧ ∀ g ∈ base, primrecSucc ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ primrecSucc (w g)
def GenIndexLocRedData.PlacePrimrecSuccCondition_2 (T : Set F) (s : A.I × (PadicAlgCl p)) (w : Valuation F Γ) : Prop := subalgebraInProof (A.c s.1) s.2 ∧ ∀ g ∈ T,
  primrecSucc (w g) = primrecSucc ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : (PadicAlgCl p), t ≠ 0 → (A.H s.1).u s.2 (g - (algebraMap (PadicAlgCl p) F) t) < 1 → w g = w ((algebraMap (PadicAlgCl p) F) t)

structure InjInjectiveCatData (base : Set F) (T : A.I × (PadicAlgCl p) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof p (PadicAlgCl p) F D
  src : (Σ x, (S x).Dir) → A.I × (PadicAlgCl p)
  mvPolynomialEqLam : ∀ e, A.SubmoduleMatrixCondition_3 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.HyperbolicNumberFieldCondition base (src e) ((S e.1).w e.2) ∨
    A.PlacePrimrecSuccCondition_2 (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), primrecSucc ((S e'.1).w e'.2 g) = -primrecSucc ((S e.1).w e.2 g) ∧
      logLeNatAbs ((S e'.1).w e'.2 g) = logLeNatAbs ((S e.1).w e.2 g) - len * primrecSucc ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  toFunInvFun : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ MeasureSubgroupEquivCondition (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = toFunInvFun e.1 b)
  subCard : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, subalgebraInProof (A.c i) a → (∃ g ∈ base, primrecSucc ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.PlacePrimrecSuccCondition_2 (T (i, a)) (i, a) ((S e.1).w e.2)
end

def OverBaseCondition : Prop := Over fun _ _ _ _ _ D => ∀ l (A : GenIndexLocRedData l D), PairSpaceCondition D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (InjInjectiveCatData A base T)
def OverMaxConditionCondition_2 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : GenIndexLocRedData l D, A.AtTopMeasureCondition
def OverMaxConditionCondition : Prop := Over fun p _ _ _ _ D => ∀ l α x y, MaxCondition_5 p l → NumberFieldSmoothCurveCondition_2 D α x y → 1 < ‖α‖ →
  ∃ A : GenIndexLocRedData l D, A.AtTopMeasureCondition
def CardConditionCondition_32 : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → OverMaxConditionCondition_2
def CardConditionCondition_36 : Prop := MatrixLinearIndependentCondition → RestrictIsOpenBaseSecData → OverValuationCondition_4 → OverValuationConditionCondition → OverMaxConditionCondition
def CardConditionEndConditionCondition : Prop := OverBaseCondition → CardCondition_21

theorem arithmeticInProof_336 (h : CardConditionCondition_32) : BaseValuationConditionCondition := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem arithmeticInProof_269 (h : CardConditionCondition_36) : CardConditionCondition_14 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end Arithmetic.PadicValuationGraphs
end
end

/- Source module PadicValuationGraphs.EighthPowerValuationData -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure SubMatrixRelEqCases (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  atTopAlgebraMap : ∀ i j, i ≠ j → coordinateWronskian D a i j ≠ 0

def evalEqZero_3 (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def resultantIffRoots (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then existsFrameFlat a else a
def equivPermLam (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], existsFrameFlat a, ![a 3, a 2, a 1, a 0]] k
def eighthPowerDifference (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := coordinateWronskian D a 3 1 / (a 1 * a 3)
def essFiniteTypeEqTrdeg (a : Fin 4 → F) : F := lam D a ^ 2 * eighthPowerDifference a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def scaledDifferentialMinor (k : Fin 4) : F := 4 * deletedCoordinateMinor D a (δ ∘ a) k
def equivPermLam_2 : F := eighthPowerDifference a * lam D a * symbol D δ (eighthPowerDifference a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def equivPerm_6 : F := (scaledDifferentialMinor D δ a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) / a 0 ^ 7
def equivPerm_8 : F := (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
  coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)) / a 2 ^ 14

def firstPairValuationRatio : Γ := max (w (a 0)) (w (a 1)) / maxCoordinateValuation w a
def eighthPowerGapRatio : Γ := w (eighthPowerDifference a) / maxCoordinateValuation w a ^ 8
def firstWronskianRatio : Γ := w (coordinateWronskian D a 0 1) / maxCoordinateValuation w a ^ 2
def scaledMinorValuationRatio (k : Fin 4) : Γ := w (scaledDifferentialMinor D δ a k) / maxCoordinateValuation w a ^ 3
def maxScaledMinorRatio : Γ := Finset.univ.sup (scaledMinorValuationRatio D w δ a)
def ToMultisetCondition : Prop := if firstPairValuationRatio w a < 1 then firstWronskianRatio D w a < firstPairValuationRatio w a * maxWronskianRatio D w a ∧ scaledMinorValuationRatio D w δ a 2 < firstPairValuationRatio w a * maxWronskianRatio D w a
  else firstPairValuationRatio w (existsFrameFlat a) = 1 ∧ eighthPowerGapRatio w a < 1 ∧ pairedWronskianRatio D w a < maxWronskianRatio D w a ∧ maxScaledMinorRatio D w δ a < maxWronskianRatio D w a
def weightedWronskianRatio : Γ := maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2 / (firstPairValuationRatio w a ^ 4 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8))
def maxNonnegative_3 : Γ := max (max ((pairedWronskianRatio D w a * maxWronskianRatio D w a) ^ 2) (weightedWronskianRatio D w a))
  (if eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8 then w (equivPermLam_2 D δ a) ^ 2 else 0)
def derivativeInProof_2 : Γ := maxCoordinateValuation w a * if w (a 0) = maxCoordinateValuation w a then w (equivPerm_6 D δ a)
  else if w (a 2) = maxCoordinateValuation w a then w (equivPerm_8 D δ a) else w (equivPerm_8 D δ ![a 0, a 2, a 1, a 3])
def univSup_4 : Γ := Finset.univ.sup fun k => derivativeInProof_2 D w δ (equivPermLam k a)
def maxNonnegativeNonnegative : Γ := if maxNonnegative_3 D w δ a ≤ (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2 then pairedWronskianRatio D w a * maxWronskianRatio D w a
  else univSup_4 D w δ a
def inlIdentityInr : Γ := maxWronskianRatio D w a / smallerPairValuationRatio w a
def CondSuccCondition : Prop := eighthPowerGapRatio w a < w 4 * smallerPairValuationRatio w a ^ 8
def MaxNonnegativeFullCondition (X : Γ) : Prop := ∃ s, ToMultisetCondition D w δ (resultantIffRoots s a) ∧ maxNonnegative_3 D w δ (resultantIffRoots s a) = X ^ 2 ∧
  maxNonnegativeNonnegative D w δ (resultantIffRoots s a) ≤ w 2 * X
def FullImpl (X : Γ) : Prop := MaxNonnegativeFullCondition D w δ a X ∧ (eighthPowerGapRatio w a = smallerPairValuationRatio w a ^ 8 ∨ w (equivPermLam_2 D δ a) = X)

variable (ζ : F)
def subMemSubmodule (q : Fin 3 × Bool) : Fin 4 → F := resultantIffRoots q.2 (evalEqZero_3 ζ q.1 a)
def xi2 : Γ := if h : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) then maxNonnegative_3 D w δ (subMemSubmodule a ζ h.choose)
  else if h : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 then
    max (firstWronskianRatio D w (subMemSubmodule a ζ h.choose) * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ (subMemSubmodule a ζ h.choose) 2 ^ 2) ^ 2
  else max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 4
def padicIntIffValuation : Γ := if h : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) then maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ h.choose)
  else if h : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 then univSup_4 D w δ (subMemSubmodule a ζ h.choose) else univSup_4 D w δ a
def PostCarrier (X : Γ) : Prop := (¬ ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q)) ∧ xi2 D w δ a ζ = X ^ 2 ∧ padicIntIffValuation D w δ a ζ ≤ w 2 * X

def algebraMapIdentity : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = coordinateWronskian D a i j}
def rangeEqTop : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (coordinateWronskian D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := equivPermLam k (evalEqZero_3 ζ i a)
    [eighthPowerDifference b, equivPermLam_2 D δ b, equivPerm_6 D δ b, equivPerm_8 D δ b, equivPerm_8 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (scaledDifferentialMinor D δ b)
def algebraMapIff : Set F := univImage 200 (rangeEqTop D δ a ζ)

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.Local -/
section
noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

def OddUnivCondition : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def NumberFieldHeightOneSpectrum_29 : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def MatrixAlgCondition : Prop := ∃ i j, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a ∧ ∀ c : K, ¬ S.finsuppStrictBound (a j / a i - algebraMap K F c) < 1
def NumberFieldFinrankCondition_5 : Prop := X ≠ 0 ∧ primrecSucc X = 0 ∧ xi2 D S.finsuppStrictBound S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, xi2 D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := NumberFieldFinrankCondition_5 S a ζ X ∧ xi2 D S.finsuppStrictBound S.δ0 a ζ = X ^ 2 ∧ padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ ≤ S.finsuppStrictBound 2 * X ∧
  ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ primrecSucc X = 0 ∧ FullImpl D S.finsuppStrictBound S.δ0 a X ∧ ∀ d, FullImpl D (S.w d) (S.δ d) a X
def EtaleCoordinatesCondition_4 (L : Γ) : Prop := inlIdentityInr D S.finsuppStrictBound a = L ∧ (∀ d, inlIdentityInr D (S.w d) a = L) ∧
  (S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1) → S.finsuppStrictBound (a 2) = S.finsuppStrictBound (a 3) →
    ∃ κ : K, S.finsuppStrictBound (lam D a - algebraMap K F κ) < S.finsuppStrictBound (algebraMap K F κ))
def PrimrecSuccPlaceCondition (d : S.Dir) : Prop := CondSuccCondition (S.w d) a ∧ primrecSucc (firstPairValuationRatio (S.w d) a) < 0
def PlaceMaxCondition (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, PlaceImpl K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = maxCoordinateValuation u a
end

def ForAllDataInProof (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    DualNumberInProof 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → SubMatrixRelEqCases D a → P S a (algebraMap K F z) X

def ValuationSubmonoidCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * maxCoordinateValuation w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def ForAllDataValCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ _ => xi2 D S.finsuppStrictBound S.δ0 a ζ ≠ 0 ∧ ∀ d,
  xi2 D (S.w d) (S.δ d) a ζ ≠ 0 ∧ logLeNatAbs (xi2 D (S.w d) (S.δ d) a ζ) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a ζ) ∧
  ∀ i, (∃ s, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ (i, s))) → ∃ s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ →
  ζ ^ 8 = -1 → SubMatrixRelEqCases D a → ∀ q, SubMatrixRelEqCases D (subMemSubmodule a ζ q) ∧ (ToMultisetCondition D w δ (subMemSubmodule a ζ q) →
    xi2 D w δ a ζ = maxNonnegative_3 D w δ (subMemSubmodule a ζ q) ∧ padicIntIffValuation D w δ a ζ = maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ q) ∧
    ∀ q', ToMultisetCondition D w δ (subMemSubmodule a ζ q') → q'.1 = q.1)
def ForAllDataMaxCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => NumberFieldFinrankCondition_5 S a ζ X → ∀ d,
  logLeNatAbs (max (padicIntIffValuation D (S.w d) (S.δ d) a ζ) (S.finsuppStrictBound 2 * X)) = logLeNatAbs (max (padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ) (S.finsuppStrictBound 2 * X))
def ForAllDataCondition_5 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => NumberFieldFinrankCondition_5 S a ζ X → S.finsuppStrictBound 2 * X < padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ →
  (∀ d, padicIntIffValuation D (S.w d) (S.δ d) a ζ ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ) →
  ¬ MatrixAlgCondition S a ∧ ∀ d, padicIntIffValuation D (S.w d) (S.δ d) a ζ = padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ
def ForAllDataValuationIdentityCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, algebraMapIdentity D a ⊆ B → S.LeadInlCarrier B d →
  0 ≤ primrecSucc (xi2 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ primrecSucc (padicIntIffValuation D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ algebraMapIdentity D a, primrecSucc (S.w d g) = 0
def SubmonoidEndPlaceCondition : Prop := ForAllDataInProof fun {K _} _ _ _ {D} S a ζ _ => PlaceMaxCondition K a → ∀ d n, 0 ≤ n →
  S.AddSubgroupRealCondition (algebraMapIff D (S.δ d) a ζ) n d → 0 ≤ primrecSucc (xi2 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ primrecSucc (padicIntIffValuation D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ primrecSucc (maxWronskianRatio D (S.w d) a) ∧ ∀ q, primrecSucc (firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q)) = 0 ∧ 0 ≤ primrecSucc (pairedWronskianRatio D (S.w d) (subMemSubmodule a ζ q)) ∧
    0 ≤ primrecSucc (eighthPowerGapRatio (S.w d) (subMemSubmodule a ζ q))
def SubmonoidEndCondition_2 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → SubMatrixRelEqCases D a →
  (∀ g ∈ algebraMapIff D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => xi2 D v δ a ζ, fun v => padicIntIffValuation D v δ a ζ, fun v => maxWronskianRatio D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ algebraMapIff D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (ToMultisetCondition D w δ (subMemSubmodule a ζ q) ↔ ToMultisetCondition D w' δ (subMemSubmodule a ζ q)) ∧ (CondSuccCondition w (subMemSubmodule a ζ q) ↔ CondSuccCondition w' (subMemSubmodule a ζ q)) ∧
    ∀ f ∈ ({fun v => firstPairValuationRatio v (subMemSubmodule a ζ q), fun v => smallerPairValuationRatio v (subMemSubmodule a ζ q), fun v => pairedWronskianRatio D v (subMemSubmodule a ζ q),
      fun v => eighthPowerGapRatio v (subMemSubmodule a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ univImage 20 (rangeEqTop D δ a ζ), f w = w g ∧ f w' = w' g
def SubalgebraPrimeSpectrumCondition_2 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → PostCarrier D S.finsuppStrictBound S.δ0 a ζ X →
  ∀ d, PostCarrier D (S.w d) (S.δ d) a ζ X
def ForAllDataTopCondition_2 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 ζ i a) X → Flat S (evalEqZero_3 ζ i a) X
def ForAllDataTopCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 ζ i a) X → ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 ζ i a) X → ¬ MatrixAlgCondition S a ∧
  (∀ d, ¬ FullImpl D (S.w d) (S.δ d) (evalEqZero_3 ζ i a) X) ∧
  ((∀ d, xi2 D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 ζ i a) * maxWronskianRatio D (S.w d) a)) →
    ∀ d, xi2 D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 ζ i a) * maxWronskianRatio D (S.w d) a) = 0)
def ForAllDataFlatCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, inlIdentityInr D (S.w d) a ≤ inlIdentityInr D S.finsuppStrictBound a) → EtaleCoordinatesCondition_4 S a (inlIdentityInr D S.finsuppStrictBound a)
def ValuationBoundUltrafilterCarrier : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → EtaleCoordinatesCondition_4 S a L →
  (CondSuccCondition S.finsuppStrictBound a → S.finsuppStrictBound (essFiniteTypeEqTrdeg D a) < X ∨ ∀ d, S.w d (essFiniteTypeEqTrdeg D a) = X) ∧
  (X < S.finsuppStrictBound 2 * L ^ 2 → smallerPairValuationRatio S.finsuppStrictBound a = 1 → CondSuccCondition S.finsuppStrictBound a ∧ (MatrixAlgCondition S a → S.finsuppStrictBound (essFiniteTypeEqTrdeg D a) < X ∧
    (∃ d, firstPairValuationRatio (S.w d) a < 1) ∧ ∃ d, firstPairValuationRatio (S.w d) (existsFrameFlat a) < 1))
def AddSubgroupSubmoduleCondition : Prop := ForAllDataInProof fun S a _ X => ∀ L, Flat S a X → EtaleCoordinatesCondition_4 S a L →
  Flat S (existsFrameFlat a) X ∧ EtaleCoordinatesCondition_4 S (existsFrameFlat a) L
def IsAlgClosedCharZeroCondition_11 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → EtaleCoordinatesCondition_4 S a L → firstPairValuationRatio S.finsuppStrictBound a < 1 →
  ¬ CondSuccCondition S.finsuppStrictBound a → CondSuccCondition (S.w d0) a → X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2 ∧
  ((∃ d, PrimrecSuccPlaceCondition S a d ∧ S.w d (essFiniteTypeEqTrdeg D a) = X) ∨
    (∃ d d', d ≠ d' ∧ PrimrecSuccPlaceCondition S a d ∧ PrimrecSuccPlaceCondition S a d') ∧ ∀ d, primrecSucc (eighthPowerGapRatio (S.w d) a) = 0)
def ArithmeticCarrier_5 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → EtaleCoordinatesCondition_4 S a L →
  X < S.finsuppStrictBound 2 * L ^ 2 → smallerPairValuationRatio S.finsuppStrictBound a = 1 → MeasureSubgroupEquivCondition S d1 → 0 < primrecSucc (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → primrecSucc (S.w d (a 1 / a 3)) = 0) → (∀ d, pairedWronskianRatio D (S.w d) a ≤ pairedWronskianRatio D S.finsuppStrictBound a) →
  eighthPowerGapRatio S.finsuppStrictBound a ≤ S.finsuppStrictBound 16 ∧ (primrecSucc (eighthPowerGapRatio (S.w d1) a) ≤ 2 * primrecSucc (S.w d1 (a 1 / a 3)) ∨
    primrecSucc (eighthPowerGapRatio (S.w d2) a) ≤ 2 * primrecSucc (S.w d1 (a 1 / a 3)))
def ValuationSubringCondition : Prop := ForAllDataInProof fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.finsuppStrictBound (A ^ 8 - 1) = S.finsuppStrictBound 8 → (∀ d, d ≠ d1 → 0 ≤ primrecSucc (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ primrecSucc (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ primrecSucc (S.w d2 (A ^ 8 - 1)) → False
def PlacePrimrecSuccCondition_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := PlaceImpl K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def PointImpl : Prop := ForAllDataInProof fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → PlacePrimrecSuccCondition_3 D a u →
  generatorsCondition 2 K (algebraMapIff D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ PostCarrier D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, FullImpl D (S.w d) (S.δ d) (evalEqZero_3 ζ i a) X → X < S.w d 2 * inlIdentityInr D (S.w d) (evalEqZero_3 ζ i a) ^ 2

def SubmonoidEndCondition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → DualNumberInProof 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)),
    z ^ 8 = -1 → SubMatrixRelEqCases D a → PlaceMaxCondition K a → algebraMapIdentity D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def TopPermConditionCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D _} S a ζ => (∃ x, MatrixAlgCondition (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, xi2 D (S x).finsuppStrictBound (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def PermCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, PostCarrier D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (evalEqZero_3 ζ i a) X ∧ EtaleCoordinatesCondition_4 (S x) (evalEqZero_3 ζ i a) L)
def SubWordMatrixWordData : Prop := SubmonoidEndCondition fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (evalEqZero_3 ζ i a) X ∧ EtaleCoordinatesCondition_4 (S x) (evalEqZero_3 ζ i a) L) →
  ∀ x, (S x).finsuppStrictBound 2 * L ^ 2 ≤ X
def FrameGenusCondition : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), PairSpaceCondition D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, coordinateWronskian D a i j ≠ 0) →
  (∀ i j, i ≠ j → coordinateWronskian D a i j ≠ 0) ∧ PlaceMaxCondition K a ∧ ∀ u, PlaceImpl K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def CharZeroDerivationCondition_12 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), IsCurveFunctionField k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), PairSpaceCondition D ∧ PlaceImpl k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def LocalImpl : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), PairSpaceCondition D → SubgroupSubalgebraCondition 2 D → SubMatrixRelEqCases D a → ¬ PlacePrimrecSuccCondition_3 D a u

def submoduleInProof_22 (P : Prop) : Prop := ValuationSubmonoidCondition → Choice → ForAllDataValCondition → P
def ChoicePermConditionCondition : Prop := ForAllDataValCondition → ForAllDataMaxCondition → ForAllDataCondition_5 → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition
def PlaceMaxPermConditionCondition : Prop := Choice → ForAllDataValCondition → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition → SubalgebraPrimeSpectrumCondition_2 → ForAllDataTopCondition_2 →
  ForAllDataTopCondition → ForAllDataFlatCondition → PermCondition
def ChoicePermConditionCondition_2 : Prop := Choice → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition → ValuationBoundUltrafilterCarrier → AddSubgroupSubmoduleCondition → IsAlgClosedCharZeroCondition_11 → ArithmeticCarrier_5 → ValuationSubringCondition → SubWordMatrixWordData
def AbcStatementRelativeInequalityAt : Prop := FrameGenusCondition → PermCondition → SubWordMatrixWordData → PointImpl → LocalImpl
def FilterConditionLocalCondition : Prop := MvPolynomialPolynomialConstBallData → FilterCondition_3 → TopologicalSpaceNcardCondition → FrameGenusCondition → CharZeroDerivationCondition_12 → LocalImpl → OddUnivCondition
def ChoiceCondition : Prop := ValuationSubmonoidCondition → Choice
def AlgPlaceMaxCondition : Prop := ValuationSubmonoidCondition → Choice → ForAllDataValCondition
def ArithmeticCondition_280 : Prop := OddUnivCondition → NumberFieldHeightOneSpectrum_29

theorem subgroupDecayLog_2 (e1 : MvPolynomialPolynomialConstBallData) (e2 : FilterCondition_3) (e3Impl : TopologicalSpaceNcardCondition) (r : ValuationSubmonoidCondition) (c : ChoiceCondition)
    (t : AlgPlaceMaxCondition) (h1 : submoduleInProof_22 ForAllDataMaxCondition) (h2 : submoduleInProof_22 ForAllDataCondition_5) (h3 : ForAllDataValuationIdentityCondition) (h4 : SubmonoidEndPlaceCondition) (h5 : SubmonoidEndCondition_2)
    (h6Impl : submoduleInProof_22 SubalgebraPrimeSpectrumCondition_2) (h7 : submoduleInProof_22 ForAllDataTopCondition_2) (h8Impl : submoduleInProof_22 ForAllDataTopCondition) (h9Impl : submoduleInProof_22 ForAllDataFlatCondition) (h10Impl : submoduleInProof_22 ValuationBoundUltrafilterCarrier)
    (depInProof_131 : AddSubgroupSubmoduleCondition) (h11Impl : submoduleInProof_22 IsAlgClosedCharZeroCondition_11) (h12 : submoduleInProof_22 ArithmeticCarrier_5) (h13 : ValuationSubringCondition) (depCondition_6 : submoduleInProof_22 PointImpl) (g1 : ChoicePermConditionCondition) (g2 : PlaceMaxPermConditionCondition)
    (continuousLinearMapInProof : ChoicePermConditionCondition_2) (subgroupInProof_2 : FrameGenusCondition) (decayLog : CharZeroDerivationCondition_12) (liftExistsNatGe : AbcStatementRelativeInequalityAt) (impLieMem : FilterConditionLocalCondition) : OddUnivCondition :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  impLieMem e1 e2 e3Impl subgroupInProof_2 decayLog (liftExistsNatGe subgroupInProof_2 (g2 c t h3 h4 h5 e (h6Impl r c t) (h7 r c t) (h8Impl r c t) (h9Impl r c t))
    (continuousLinearMapInProof c h3 h4 h5 e (h10Impl r c t) depInProof_131 (h11Impl r c t) (h12 r c t) h13) (depCondition_6 r c t))

end Arithmetic.FourTermEighthPowers
end
end

/- Source module PadicValuationGraphs.BaseConditionCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)

def FieldCharZeroCharZeroQuotData (t : F) : Prop := MaxCondition_4 S.finsuppStrictBound t ∧ ∀ g, S.finsuppStrictBound (D g * t) ≤ S.finsuppStrictBound g * S.finsuppStrictBound (D t)
def PrimrecSuccBaseCondition (X : Set S.Dir) : Prop := ∃ t, FieldCharZeroCharZeroQuotData S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t) →
  ∀ d, primrecSucc (S.w d g) - 1 ≤ primrecSucc (S.w d (D g)) ∧ (0 ≤ primrecSucc (S.w d g) → 0 ≤ primrecSucc (S.w d (D g))) ∧
    (d ∈ X → primrecSucc (S.w d g) ≤ primrecSucc (S.w d (D g)))
def SubalgebraBaseCondition (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ primrecSucc (S.w d g)
def ValuationPlaceCondition (q : F → F) (algebraMapIff : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, PlaceImpl K v ∧ (∃ t, primrecSucc (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ algebraMapIff, primrecSucc (S.w d g) = primrecSucc (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure ValuationEvalCondition (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, BoundMaxOfFnData ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ SubalgebraBaseCondition (S x) (q x d) base d ∨
    ValuationPlaceCondition (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), primrecSucc ((S e'.1).w e'.2 g) = -primrecSucc ((S e.1).w e.2 g) ∧
      logLeNatAbs ((S e'.1).w e'.2 g) = logLeNatAbs ((S e.1).w e.2 g) - len * primrecSucc ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  evalInProof_2 : ∀ x, Set (S x).Dir
  height : V → ℕ
  levelSeven : ∀ x, PrimrecSuccBaseCondition (S x) (evalInProof_2 x)
  side : ∀ e e', Edge e e' → e.2 ∈ evalInProof_2 e.1 ∨ (evalInProof_2 e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, PlaceImpl K v → (∃ g ∈ base, primrecSucc (v g) ≠ 0) →
    ∃ x d, generatorsCondition 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def BaseCondition_3 : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (ValuationEvalCondition D base T)

def BaseConditionCondition : Prop := AbsoluteValueCastCondition fun p _ _ _ _ D => p = 2 → PairSpaceCondition D ∧ BaseCondition_3 D

end Arithmetic.LevelSeven
end
end

/- Source module DirectionalValuations.ChoiceCondition -/
section
namespace Arithmetic.FourTermEighthPowers
open Arithmetic.PadicValuationGraphs

def ChoiceCondition_2 : Prop := Choice → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition → ValuationBoundUltrafilterCarrier → AddSubgroupSubmoduleCondition → IsAlgClosedCharZeroCondition_11 → SubWordMatrixWordData

theorem localInProof_10 (r : ValuationSubmonoidCondition) (c : ChoiceCondition) (t : AlgPlaceMaxCondition) (h1 : submoduleInProof_22 ForAllDataMaxCondition) (h2 : submoduleInProof_22 ForAllDataCondition_5) (h3 : ForAllDataValuationIdentityCondition)
    (h4 : SubmonoidEndPlaceCondition) (h5 : SubmonoidEndCondition_2) (h6Impl : submoduleInProof_22 SubalgebraPrimeSpectrumCondition_2) (h7 : submoduleInProof_22 ForAllDataTopCondition_2) (h8Impl : submoduleInProof_22 ForAllDataTopCondition) (h9Impl : submoduleInProof_22 ForAllDataFlatCondition)
    (h10Impl : submoduleInProof_22 ValuationBoundUltrafilterCarrier) (depInProof_131 : AddSubgroupSubmoduleCondition) (h11Impl : submoduleInProof_22 IsAlgClosedCharZeroCondition_11) (depCondition_6 : submoduleInProof_22 PointImpl) (g1 : ChoicePermConditionCondition) (g2 : PlaceMaxPermConditionCondition)
    (continuousLinearMapInProof : ChoiceCondition_2) (subgroupInProof_2 : FrameGenusCondition) (liftExistsNatGe : AbcStatementRelativeInequalityAt) : LocalImpl :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  liftExistsNatGe subgroupInProof_2 (g2 c t h3 h4 h5 e (h6Impl r c t) (h7 r c t) (h8Impl r c t) (h9Impl r c t))
    (continuousLinearMapInProof c h3 h4 h5 e (h10Impl r c t) depInProof_131 (h11Impl r c t)) (depCondition_6 r c t)

end Arithmetic.FourTermEighthPowers
end

/- Source module DirectionalValuations.OverOdd -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def ClsPrimesCondition (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def SubmoduleConditionDetCondition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : submoduleInProof_22 D z c), CharZeroMvPolynomialCondition_2 z c η Φ → H.SignIdentityWittVectorCondition η →
  SubElimCondition z c η → ∀ a, subalgebraInProof c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, IntegralIdentityLogCondition c a ρ → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (subalgebraInProof c a → ClsPrimesCondition (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, subalgebraInProof c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def AevalIdentityCondition_3 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → Odd (primrecSucc (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → ClsPrimesCondition t A B C w → BoundMaxOfFnData w δ (lift t A B C δ)
def OverBaseConditionCondition : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : GenIndexLocRedData l D), A.AtTopMeasureCondition → PairSpaceCondition D → BaseCondition_3 D

def ModelCondition_14 : Prop := OverBaseCondition → SubmoduleConditionDetCondition → AevalIdentityCondition_3 → OverBaseConditionCondition
def ModelCondition_12 : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → OverBaseConditionCondition → BaseConditionCondition

end Arithmetic.LevelSeven
end
end

/- Source module TwoAdicResidueFields.Spec -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
def InfDetFinDimData (w : Valuation F Γ) : Prop := ∀ c c' : K, w ((algebraMap K F) c) ≤ w ((algebraMap K F) c') ↔ ‖c‖ ≤ ‖c'‖
def valuationInProof (t : F) : Set (Valuation F Γ) :=
  {w | InfDetFinDimData K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w ((algebraMap K F) (P.coeff n))}
def placeMax (t : F) (k : ℕ) : Set F := {g | ∀ u, PlaceImpl K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ valuationInProof K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w ((algebraMap K F) c)
def LtImpl (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def mvPolynomialInProof_3 (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def SubringOrderExponentTestData (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (algebraMapIff : (F → F) → Set F), base.Finite → (∀ δ, (algebraMapIff δ).Finite) →
    ∃ C : Complex 2 K F D base algebraMapIff, Nonempty (Core C) ∧ (∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅ ∧ InfDetFinDimData K (C.S x).finsuppStrictBound) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ valuationInProof K (g / h), ∃ x, (C.S x).finsuppStrictBound.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ algebraMapIff ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - (algebraMap K F) c) < 1 → (C.S e'.1).w e'.2 (g - (algebraMap K F) c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof 2 K F D
  algebraicIndependentIdentity : ∀ x, (S x).finsuppStrictBound ∈ valuationInProof K t
  gEqInl : ∀ w ∈ valuationInProof K t, ∃ x, (S x).finsuppStrictBound.IsEquiv w
  levelSeven : ∀ x, LevelSeven.PrimrecSuccBaseCondition (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.ValuationCondition (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - (algebraMap K F) c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - (algebraMap K F) c) < 1
def Frame.SignIdentityWittVectorCondition (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ placeMax K t s.1 → Le K t s.2 1 → Φ.ValuationCondition s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ placeMax K t k → 0 ≤ r → Le K t g r → PlaceImpl K u → u (t - (algebraMap K F) b) < 1 → ‖b‖ ≤ 1 →
    u (g - (algebraMap K F) c) < 1 → ‖c‖ ≤ r
  comapIdentity_2 : ∀ k g, g ∈ placeMax K t k → ¬ LtImpl K t g 1 → ∃ (u : Valuation F Γ) (b c : K), PlaceImpl K u ∧ u (t - (algebraMap K F) b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - (algebraMap K F) c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ placeMax K t k → (∀ i, f i ∈ placeMax K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, LtImpl K t (∑ i, (algebraMap K F) (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      LtImpl K t ((g - ∑ i, (algebraMap K F) (c i) * f i) / (algebraMap K F) π - ∑ i, (algebraMap K F) (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def siImpl : F := a 2 - 1
def indepConditionFlow : F := a 0 - a 1
def natDegreeEqEval (i j : Fin 4) : F := coordinateWronskian D a j i / (algebraMap K F) la
def eeImpl : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure IndepCondition : Prop where
  flow : PairSpaceCondition D
  aevalEqAlgebraMap : IsCurveFunctionField K F
  bindEqAdd : FourTermEighthPowers.SubMatrixRelEqCases D a
  filterInProof_10 : FourTermEighthPowers.PlaceMaxCondition K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (natDegreeEqEval D a la i j) 1
  speed : LtImpl K (a 1) (natDegreeEqEval D a la 0 2 - a 0 * a 2) 1
def SubReadSurjReadData : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (y0Impl y1Impl : F), G.Finite → mvPolynomialInProof_3 (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (siImpl a) μ → Le K (a 1) (indepConditionFlow a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → y0Impl ∈ placeMax K (a 1) 3 → y1Impl ∈ placeMax K (a 1) 3 →
  Le K (a 1) ((algebraMap K F) κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.SignIdentityWittVectorCondition G ∧ ∃ y y', Φ.ValuationCondition 3 y ∧ Φ.ValuationCondition 3 y' ∧ ∀ x, (Φ.S x).finsuppStrictBound
    (((algebraMap K F) κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / (algebraMap K F) π - a 1 ^ 7 * y x - y' x) < 1
def IntermediateFieldValMaskMaskData : Prop := IndepCondition D a la ∧ Spec K (a 1) ∧ SubReadSurjReadData D a la

variable (K)
def StepSubmoduleSystemCondition (v : K) : Prop :=
  LtImpl K (a 1) (siImpl a - (algebraMap K F) v * (1 + a 1)) ‖v‖ ∧ LtImpl K (a 1) (indepConditionFlow a - (algebraMap K F) v * (1 + a 1)) ‖v‖
def FilterCondition : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ StepSubmoduleSystemCondition K a v
def NormedAddCommGroupInnerProduct : Prop := LtImpl K (a 1) (siImpl a) 1 ∧ LtImpl K (a 1) (indepConditionFlow a) 1
def AtTopHQCondition : Prop := ∃ (u : Valuation F Γ) (c : K), PlaceImpl K u ∧ u (a 0) < 1 ∧ u (a 1 - (algebraMap K F) c) < 1 ∧ mvPolynomialInProof_3 (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def DisjointSubgroupEquivCondition : Prop := Le K (a 1) (siImpl a) (mvPolynomialInProof_3 (1 / 4)) ∧ Le K (a 1) (indepConditionFlow a) (mvPolynomialInProof_3 (1 / 4))
def ForAllDataSubmoduleCondition : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ siImpl a = (algebraMap K F) v₁ * a 1 + (algebraMap K F) v₂ + (algebraMap K F) ρ * s ∧ LtImpl K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (indepConditionFlow a - siImpl a) ‖ρ‖
def arithmeticAbelianHeights_3 (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + (algebraMap K F) k * y ^ 2 - (algebraMap K F) c * z) r
def CondSuccCondition (r : ℝ) : Prop := arithmeticAbelianHeights_3 K (a 1) (a 0) (a 1) (a 2) r ∧ arithmeticAbelianHeights_3 K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def PrimeAlgebraicNumbersPadicAlgClMul : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ StepSubmoduleSystemCondition K a v) ∧ (∃ s, LtImpl K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - (algebraMap K F) k * a 1 ^ 8 - (algebraMap K F) k') (mvPolynomialInProof_3 (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (natDegreeEqEval D a la 0 2 - (algebraMap K F) k * a 0 * a 2) (mvPolynomialInProof_3 (3 / 2))

def BoxCondition_2 {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def algebraMapIff {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.ChoiceOne -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def UnivGcdCondition_22 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, c i ≠ 0) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite

def ForAllDataInProof (P : ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → K → Prop) :
    Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (la : K), ‖(2 : K)‖ = 1 / 2 → P K F D a la

def ForAllDataBoxConditionCondition : Prop := ForAllDataInProof fun K F _ _ _ D a _ => PairSpaceCondition D → IsCurveFunctionField K F → SubringOrderExponentTestData D → FourTermEighthPowers.SubMatrixRelEqCases D a → BoxCondition_2 (algebraMapIff a)
def PadicAlgClCharZeroCondition : Prop := AbsoluteValueCastCondition fun p _ F _ _ D => p = 2 → PairSpaceCondition D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ SubringOrderExponentTestData D
def ComplexCarrier : Prop := ∀ (R : Type) [Field R] [CharZero R],
  {u : Fin 4 → ℚ | u 0 = 1 ∧ (∀ i, u i ≠ 0) ∧ BoxCondition_2 fun i => (u i : R)}.Finite

def ForAllDataTranscendentalCondition : Prop := ForAllDataInProof fun K F _ _ _ _ a _ => IsCurveFunctionField K F → Transcendental K (a 1) → Spec K (a 1)
def OverPadicAlgClCondition : Prop := Over fun p _ F _ _ D => p = 2 → ∀ l (A : GenIndexLocRedData l D), A.AtTopMeasureCondition → PairSpaceCondition D →
  IsCurveFunctionField (PadicAlgCl p) F → SubringOrderExponentTestData D
def ForAllDataIndepConditionCondition : Prop := ForAllDataInProof fun _ _ _ _ _ D a la => SubringOrderExponentTestData D → IndepCondition D a la → SubReadSurjReadData D a la
def GenusBoxCondition : Prop := ForAllDataInProof fun K F _ _ _ D a ζ => ζ ^ 8 = -1 → PairSpaceCondition D → IsCurveFunctionField K F → SubringOrderExponentTestData D → FourTermEighthPowers.SubMatrixRelEqCases D a →
  ∃ i la, let b := FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a; let b' := fun j => b j / b 3
    IndepCondition D b' la ∧ (FilterCondition K b' ∨ NormedAddCommGroupInnerProduct K b' ∧ AtTopHQCondition K b')
def One : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → FilterCondition K a ∨ NormedAddCommGroupInnerProduct K a → ¬ DisjointSubgroupEquivCondition K a → ForAllDataSubmoduleCondition K a
def ForAllDataFlatCondition : Prop := ForAllDataInProof fun K F _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → ∀ (v j k k' : K) (m : ℝ), 0 < m → ‖v‖ < 1 → ‖j‖ ≤ ‖v‖ →
  LtImpl K (a 1) (siImpl a ^ 2 + algebraMap K F j * siImpl a - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  LtImpl K (a 1) (indepConditionFlow a ^ 2 + algebraMap K F j * indepConditionFlow a * a 1 - (algebraMap K F v * (1 + a 1)) ^ 2) (‖v‖ ^ 2) →
  Le K (a 1) (natDegreeEqEval D a la 0 1 - algebraMap K F k * a 0 * a 1) m → Le K (a 1) (natDegreeEqEval D a la 2 3 - algebraMap K F k' * a 2) m →
  v ≠ 0 → ∃ c : K, Le K (a 1) (natDegreeEqEval D a la 0 2 - algebraMap K F c * a 0 * a 2) (m / ‖v‖)
def KeepKeepData : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → ForAllDataSubmoduleCondition K a →
  PrimeAlgebraicNumbersPadicAlgClMul D a la ∧ arithmeticAbelianHeights_3 K (a 1) (a 0) (a 1) (a 2) (mvPolynomialInProof_3 (1 / 2))
def SubIffFamCondition_2 : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → AtTopHQCondition K a → ¬ DisjointSubgroupEquivCondition K a
def SubDegLowFlagData : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → CondSuccCondition K a (mvPolynomialInProof_3 (1 / 2)) →
  ∃ r < mvPolynomialInProof_3 (1 / 2), CondSuccCondition K a r
def CharZeroIntermediateFieldCondition_2 : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → ∀ r < mvPolynomialInProof_3 (1 / 2), CondSuccCondition K a r →
  CondSuccCondition K a (mvPolynomialInProof_3 (7 / 4))
def LatticeIndexCardCarrierCoordinate : Prop := ForAllDataInProof fun K _ _ _ _ D a la => IntermediateFieldValMaskMaskData D a la → PrimeAlgebraicNumbersPadicAlgClMul D a la → CondSuccCondition K a (mvPolynomialInProof_3 (7 / 4)) → BoxCondition_2 (algebraMapIff a)

def LevelSevenModelCondition : Prop := ForAllDataTranscendentalCondition → OverBaseCondition → LevelSeven.SubmoduleConditionDetCondition → OverPadicAlgClCondition
def ModelInterConditionCondition : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → OverPadicAlgClCondition → PadicAlgClCharZeroCondition
def InterCondition : Prop := FourTermEighthPowers.ValuationSubmonoidCondition → FourTermEighthPowers.Choice → FourTermEighthPowers.ForAllDataValCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.PermCondition → FourTermEighthPowers.SubWordMatrixWordData → GenusBoxCondition
def ArithmeticLevelSevenCondition_2 : Prop := ForAllDataFlatCondition → KeepKeepData
def ProConditionAvoidsCentersCondition_2 : Prop := ForAllDataFlatCondition → SubIffFamCondition_2
def OneCondition_3 : Prop := ForAllDataTranscendentalCondition → ForAllDataIndepConditionCondition → GenusBoxCondition → One → KeepKeepData → SubIffFamCondition_2 → SubDegLowFlagData → CharZeroIntermediateFieldCondition_2 → LatticeIndexCardCarrierCoordinate → ForAllDataBoxConditionCondition
def ComplexCarrierCondition : Prop := MvPolynomialPolynomialConstBallData → PadicAlgClCharZeroCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.CharZeroDerivationCondition_12 → ForAllDataBoxConditionCondition → ComplexCarrier → UnivGcdCondition_22

theorem arithmeticInProof_235 (r : FourTermEighthPowers.ValuationSubmonoidCondition) (c : FourTermEighthPowers.Choice) (t : FourTermEighthPowers.ForAllDataValCondition) (w : FourTermEighthPowers.FrameGenusCondition) (p : FourTermEighthPowers.PermCondition)
    (y : FourTermEighthPowers.SubWordMatrixWordData) (h1 : ForAllDataTranscendentalCondition) (h2 : ForAllDataIndepConditionCondition) (h3 : InterCondition) (h4 : One) (h5 : ForAllDataFlatCondition) (h6Impl : ArithmeticLevelSevenCondition_2)
    (h7 : ProConditionAvoidsCentersCondition_2) (h8Impl : SubDegLowFlagData) (h9Impl : CharZeroIntermediateFieldCondition_2) (h10Impl : LatticeIndexCardCarrierCoordinate) (h11Impl : OneCondition_3) : ForAllDataBoxConditionCondition :=
  h11Impl h1 h2 (h3 r c t w p y) h4 (h6Impl h5) (h7 h5) h8Impl h9Impl h10Impl

end Arithmetic.TwoAdicEighthPowers
end
end

theorem octic_map_nonzero {K L F : Type*} [GroupWithZero K] [MulZeroOneClass L] [Nontrivial L]
    [FunLike F K L] [MonoidWithZeroHomClass F K L] (f : F) {a : K} : f a ≠ 0 ↔ a ≠ 0 := map_ne_zero f
