import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.SchanuelTensorPrice2

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Basic.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X : Type} [Field K]

/- Site s can read the label j of a piece of ∑ tⱼ: the pieces
are locally disjoint. (As in Tensor.Flat.Profile.Block.) -/
def Reads {J : Type} (L : Layout S X) (t : J → X → K) (s : S) : Prop :=
  ∀ j k x y, t j x ≠ 0 → t k y ≠ 0 → L.rel s x y → j = k

/- Append label legs at the sites b(i). -/
abbrev stamp {J I : Type} [Finite X] [Fintype J] [Finite I]
    (L : Layout S X) (t : J → X → K) (b : I → S) : Raw K S :=
  Raw.of (L.prod (Layout.shared b J)) (∑ j,
    tmul (t j) (fun y => if y = fun _ => j then 1 else 0))

/- Spectral point. For finite nonempty S. Direct sums via any choice
of separated blocks in coordinates. -/
structure IsPoint (f : Obj K S → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  zero : f 0 = 0
  one : f 1 = 1
  res {x y} : x.Res y → f y ≤ f x
  mul (x y) : f (x*y) = f x * f y
  direct {J X : Type} [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    f (Raw.of L (∑ j, t j)).obj = ∑ j, f (Raw.of L (t j)).obj

def Point (K S : Type) [Field K] := {f : Obj K S → ℝ // IsPoint f}

instance : TopologicalSpace (Point K S) := by unfold Point; infer_instance
instance : CoeFun (Point K S) (fun _ => Obj K S → ℝ) := ⟨Subtype.val⟩

/- Scaled price on finite sites (logs in bits). -/
def Scaled (p : Obj K S → ℝ) : Prop :=
  (∀ x, p x = 0) ∨
  ∃ φ : Point K S, ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * Real.logb 2 (φ x)

def IsRates (p : Obj K S → ℝ) : Prop :=
  ∀ s : Finset S, Scaled (fun x => p (Obj.map (Subtype.val : s → S) x))

/- A spectral space is a metric space with such rates, d = dist. -/
def Rates (K S : Type) [Field K] := {p : Obj K S → ℝ // IsRates p}

instance : TopologicalSpace (Rates K S) := by unfold Rates; infer_instance
instance : CoeFun (Rates K S) (fun _ => Obj K S → ℝ) := ⟨Subtype.val⟩

def Rates.d (p : Rates K S) (a b : S) : ℝ :=
  p (Raw.edge K a b (Fin 2)).obj

def Rates.width (p : Rates K S) {I : Type} [Finite I] (g : I → S) : ℝ :=
  p (Raw.label K g (Fin 2)).obj

/- Positive homogeneity under dilation. -/
def ConeRates [SMul ℝ S] (p : Obj K S → ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x, p (Obj.map (r • ·) x) = r * p x

/- Soft max law for a function on tensors, expressed in exponential
coordinates (e.g., ρ = exp(price) if using nats). Scale 0 includes empty max = 0. -/
def SoftEq {J : Type} [Fintype J] (w y : ℝ) (x : J → ℝ) : Prop :=
  if 0 < w then y ^ w⁻¹ = ∑ j, x j ^ w⁻¹
  else ∀ b : ℝ, y ≤ b ↔ 0 ≤ b ∧ ∀ j, x j ≤ b

/- Plane price minimality and homogeneity. On a modular
price in bits. The minimality test does *not* require homogeneity
of the dominated price. -/
structure FloorPrice (p : Price K Plane) : Prop where
  d : p.d = dist
  cone : ConeRates (p : Obj K Plane → ℝ)
  least (q : Price K Plane) (hq : q.d = dist) (h : ∀ x, q x ≤ p x) : q = p

def cash (p : Obj K S → ℝ) (x : Obj K S) : ℝ := if x = 0 then 0 else Real.exp (p x)

/- Exact prices on the plane. Nonzero scalar
invariance already follows from restriction-monotonicity. -/
structure Exact (p : Obj K Plane → ℝ) : Prop where
  zero : p 0 = 0
  res {x y} : x.Res y → y ≠ 0 → p y ≤ p x
  cone : ConeRates p
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  direct {J X : Type} [Fintype J] [Finite X]
    (s : Finset Plane) (hs : s.Nonempty)
    (L : Layout Plane X) (hL : L.supp ⊆ s) (t : J → X → K)
    (h : ∀ a ∈ s, Reads L t a) :
    SoftEq (Flat.width s) (cash p (Raw.of L (∑ j, t j)).obj)
      (fun j => cash p (Raw.of L (t j)).obj)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Singleton.lean -/
section

/- # Singleton convention

Adapted from TensorPrice/Labels, colocation and empty sites. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

lemma res_lone {K S : Type} [Field K] [Subsingleton S]
    {x : Obj K S} (hx : x ≠ 0) (y : Obj K S) :
    x.Res y := by
  obtain ⟨r,rfl⟩ := y.exists_rep
  rcases isEmpty_or_nonempty S with _ | ⟨⟨a⟩⟩
  · by_cases hz : r.obj = 0
    · rw [hz]; exact .zero x
    obtain ⟨i,_⟩ := r.exists_ne hz
    exact .pure hx ((r.lay.pure_const (r.val i)).congr (fun _ =>
      congrArg r.val (r.lay.separate (by simp))))
  · have h : r.lay.At a r.val :=
      fun _ _ e => congrArg r.val (r.lay.separate (fun b => Subsingleton.elim a b ▸ e))
    exact .pure hx h.pure

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Layout.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor

variable {S X Y K : Type}

structure Factors (K : Type) (L : Layout S X) where
  entry : S → X → K
  at_leg (s : S) : L.At s (entry s)

variable {L : Layout S X} {M : Layout S Y}

/- Their product. -/
def Factors.val [Fintype S] [CommMonoid K] (f : Factors K L) (x : X) : K :=
  ∏ s, f.entry s x

def Factors.map {K' : Type} (f : Factors K L) (g : K → K') : Factors K' L where
  entry s x := g (f.entry s x)
  at_leg s := (f.at_leg s).then_apply g

/- One matrix per site. -/
abbrev LegMaps (K : Type) (L : Layout S X) (M : Layout S Y) :=
  Factors K (L.prod M)

/- Applying matrices: restriction X→Y. -/
def send [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) (y : Y) :=
  ∑ x, t x * f.val (x,y)

/- Giving the coordinate presentation. -/
def Frame (L : Layout S X) {A : S → Type} (e : X → ∀ s, A s) : Prop :=
  Function.Bijective e ∧ ∀ s x x', L.rel s x x' ↔ e x s = e x' s

/- One leg at each site. -/
abbrev cart (A : S → Type) := Layout.pi (fun s => Layout.atom s (A s))

class ArrayLaws : Prop where
  cartesian {S : Type} (A : S → Type) : Frame (cart A) id

  available {S X : Type} [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e

  product {S X Y : Type} {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s} :
    Frame L e → Frame M f → Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s))

  pi {S I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s)

  group {S T X : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val)

  /- Relabeling, when the alphabets are determined. -/
  relabel {S X Y : Type} [Nonempty X] {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}
    (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s

  /- Local factors = matrices (or vectors).
  Can even control a predicate on all entries (including over empty joint formats). -/
  entry {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z)
    (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s)
  from_leg {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) (v : A s → K) : L.At s (fun x => v (e x s))

  pure {S X K : Type} [Fintype S] [Nonempty S] [CommMonoid K]
    (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val

  res {S X Y K : Type} [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t

  /- Support = nontrivial sites, when alphabets are determined. -/
  supp {S X : Type} [Nonempty X] {L : Layout S X}
    {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s)
  finite {S X : Type} [Finite X] (L : Layout S X) : L.supp.Finite

  /- Crossing to specified site subset; map back to insert unit legs. -/
  onSet {S X : Type} (L : Layout S X) (D : Set S) (hd : D.Nonempty)
    (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val

  pure_map {S T X K : Type} [Nonempty S] [CommMonoid K] {f : S → T}
    (hf : Function.Injective f) (L : Layout S X) (t : X → K) :
    (L.map f).Pure t ↔ L.Pure t

  res_map {S T X Y K : Type} [Nonempty S] [CommSemiring K] {f : S → T}
    (hf : Function.Injective f)
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    (L.map f).Res t (M.map f) u ↔ L.Res t M u

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Semiring.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

def mutualSetoid (K S : Type) [Field K] : Setoid (Obj K S) where
  r x y := x.Res y ∧ y.Res x
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, And.symm,
    fun h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

def TensorClass (K S : Type) [Field K] := Quotient (mutualSetoid K S)

def tensorClass : Obj K S → TensorClass K S := Quotient.mk _

section Disjoint

/- The literal direct sum on coordinate arrays:
alphabet at each site the tagged disjoint union of alphabets.
Data `block`: the special case with tags all j. -/

variable {J : Type} (A : J → S → Type)

def embedBlock (j : J) (x : ∀ s, A j s) : ∀ s, Σ j, A j s :=
  fun s => ⟨j, x s⟩

def block (j : J) (t : (∀ s, A j s) → K) :
    (∀ s, Σ j, A j s) → K :=
  Function.extend (embedBlock A j) t 0

end Disjoint

/- Blocking distinct summands gives readable pieces; padding a summand
doesn't change its token. -/
structure ReadingRules (K S : Type) [Field K] [Finite S] : Prop where
  embed {J : Type} (A : J → S → Type) (j : J) (t : (∀ s, A j s) → K) :
    (∀ x, block A j t (embedBlock A j x) = t x) ∧
    (∀ y ∉ Set.range (embedBlock A j), block A j t y = 0)
  pad {J : Type} [Finite J] (A : J → S → Type) [∀ j s, Finite (A j s)]
    (j : J) (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj
  reads {J : Type} (A : J → S → Type) (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s
  exists_rep {J : Type} [Finite J] (x : J → TensorClass K S) :
    ∃ (X : Type) (_ : Finite X) (L : Layout S X) (t : J → X → K),
      (∀ s, Reads L t s) ∧ ∀ j, tensorClass (Raw.of L (t j)).obj = x j

/- Zero, unit, direct sums and products are the semiring operations. -/
structure TensorClassOps (K S : Type) [Field K] [Finite S] [CommSemiring (TensorClass K S)] : Prop where
  zero : tensorClass 0 = (0 : TensorClass K S)
  one : tensorClass 1 = (1 : TensorClass K S)
  mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y
  direct {J X : Type} [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (_ : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj
  diag (A : Type) [Fintype A] :
    tensorClass (Raw.label K id A).obj = (Fintype.card A : TensorClass K S)

  copies (x : Obj K S) (n : ℕ) :
    tensorClass ((Raw.label K id (Fin n)).obj * x) = n • tensorClass x

open scoped NNReal

/- Spectrum equivalence formulated by evaluations;
pointwise on all tokens is pointwise on all representatives. -/
class SemiringSpectrum : Prop where
  reading (K S : Type) [Field K] [Finite S] [Nonempty S] : ReadingRules K S
  exists_semiring (K S : Type) [Field K] [Finite S] [Nonempty S] :
    ∃ _ : CommSemiring (TensorClass K S), TensorClassOps K S
  spectrum {K S : Type} [Field K] [Finite S] [Nonempty S]
    [CommSemiring (TensorClass K S)] (_ : TensorClassOps K S) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x)

def tensorRank [Finite S] (x : Obj K S) : ℕ :=
  sInf {n | (Raw.label K id (Fin n)).obj.Res x}

/- Rank characterization & bound. -/
structure RankRules (K S : Type) [Field K] [Finite S] : Prop where
  zero : tensorRank (0 : Obj K S) = 0
  res (x : Obj K S) (n : ℕ) :
    tensorRank x ≤ n ↔ (Raw.label K id (Fin n)).obj.Res x
  decomp {X : Type} [Finite X] (L : Layout S X) (t : X → K) (n : ℕ) :
    tensorRank (Raw.of L t).obj ≤ n ↔
      ∃ a : Fin n → X → K, t = ∑ i, a i ∧ ∀ i, L.Pure (a i)
  bounds (φ : Point K S) (x) : (x ≠ 0 → 1 ≤ φ x) ∧ φ x ≤ tensorRank x
  pure (φ : Point K S) {X : Type} [Finite X] (L : Layout S X)
    (t : X → K) (_ : L.Pure t) (_ : t ≠ 0) :
    φ (Raw.of L t).obj = 1

def RankBounds : Prop :=
  ∀ (K S : Type) [Field K] [Finite S] [Nonempty S], RankRules K S

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Coordinates.lean -/
section

/- # Layout dictionary checked

We use the leg, support, locality and restriction calculus of the
tensor library throughout. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Function

variable {S T X Y K : Type} {L : Layout S X} {M : Layout S Y}
  {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}

theorem Frame.make (hs : Surjective e)
    (hr : ∀ s x x', L.rel s x x' ↔ e x s = e x' s) : Frame L e :=
  ⟨⟨fun _ _ h => L.separate fun s => (hr s ..).mpr (congrFun h s),hs⟩,hr⟩

namespace Frame

theorem cartesian (A : S → Type) : Frame (cart A) id := by
  refine make surjective_id (fun s x y => ⟨fun h => h s rfl,?_⟩)
  rintro h _ rfl
  exact h

theorem available [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e := by
  cases isEmpty_or_nonempty X
  · refine ⟨fun _ => X, fun x _ => x, fun _ => inferInstance, make ?_ ?_⟩
    · exact fun g => isEmptyElim (g (Classical.arbitrary _))
    · exact fun _ x => isEmptyElim x
  · exact ⟨_, L.legEquiv, fun _ => inferInstance, L.legEquiv.bijective,
      fun s x y => (L.coord_eq_iff s x y).symm⟩

theorem product (he : Frame L e) (hf : Frame M f) :
    Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s)) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => (g s).1
    obtain ⟨y,hy⟩ := hf.1.2 fun s => (g s).2
    exact ⟨(x,y), funext fun s => Prod.ext (congrFun hx s) (congrFun hy s)⟩
  · simp [he.2,hf.2]

theorem pi {I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s) := by
  apply make
  · intro g
    choose x hx using fun i => (he i).1.2 fun s => g s i
    exact ⟨x, funext fun s => funext fun i => congrFun (hx i) s⟩
  · intro s x y
    simp only [Layout.rel_pi, (he _).2, funext_iff]

theorem group (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val) := by
  apply make
  · intro g
    obtain ⟨x,hx⟩ := he.1.2 fun s => g (f s) ⟨s,rfl⟩
    refine ⟨x, funext fun t => funext ?_⟩
    rintro ⟨s,rfl⟩
    exact congrFun hx s
  · simp [he.2, funext_iff]

theorem from_leg (he : Frame L e) (s : S) (v : A s → K) :
    L.At s (fun x => v (e x s)) :=
  fun _ _ h => congrArg _ ((he.2 s ..).mp h)

theorem onto [Nonempty X] (he : Frame L e) (s : S) :
    Surjective (fun x => e x s) := by
  classical
  intro i
  obtain ⟨x,h⟩ := he.1.2 (update (e (Classical.arbitrary X)) s i)
  exact ⟨x, by simp [h]⟩

theorem entry (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z) (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s) := by
  constructor
  · rintro ⟨hu,hp⟩
    cases isEmpty_or_nonempty X
    · exact ⟨fun _ => z, fun _ => hz, fun x => isEmptyElim x⟩
    · choose lift hl using he.onto s
      exact ⟨u ∘ lift, fun _ => hp _, fun x =>
        hu _ _ ((he.2 s ..).mpr (hl _).symm)⟩
  · rintro ⟨v,hp,hv⟩
    rw [funext hv]
    exact ⟨he.from_leg s v, fun _ => hp _⟩

theorem supp [Nonempty X] (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s) := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [he.2] at h
    exact ⟨_,_,h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨x,rfl⟩ := he.onto s a
    obtain ⟨y,rfl⟩ := he.onto s b
    exact ⟨x,y, fun h' => h ((he.2 s x y).mp h')⟩

theorem relabel [Nonempty X] (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s := by
  constructor
  · intro hg s
    have : Nonempty Y := ⟨g (Classical.arbitrary X)⟩
    obtain ⟨h,-,hh⟩ := (he.entry (f (Classical.arbitrary Y) s) s (fun _ => True) trivial
      (fun x => f (g x) s)).mp ⟨(hf.from_leg s id).pull hg, fun _ => trivial⟩
    refine ⟨Equiv.ofBijective h ⟨?_,?_⟩, fun x => (hh x).symm⟩
    · intro a b
      obtain ⟨x,rfl⟩ := he.onto s a
      obtain ⟨y,rfl⟩ := he.onto s b
      change h (e x s) = h (e y s) → e x s = e y s
      rw [← hh,← hh,← hf.2,← he.2,hg.rel_iff g.injective]
      exact id
    · intro a
      obtain ⟨y,rfl⟩ := hf.onto s a
      obtain ⟨x,rfl⟩ := g.surjective y
      exact ⟨_,(hh x).symm⟩
  · intro H s x y hxy
    obtain ⟨h,hh⟩ := H s
    rw [hf.2,← hh,← hh,(he.2 s ..).mp hxy]

end Frame

theorem Factors.pure [Fintype S] [CommMonoid K] (f : Factors K L) :
    L.Pure f.val := Layout.pure_prod (fun s _ => (f.at_leg s).pure)

theorem LegMaps.res [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) : L.Res t M (send f t) :=
  Layout.res_kernel t f.pure

theorem pure_factors [Fintype S] [Nonempty S] [CommMonoid K] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val := by
  constructor
  · intro h
    obtain ⟨f,hf,h⟩ := h.factor_all
    exact ⟨⟨f,hf⟩,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.pure

theorem res_legMaps [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t := by
  constructor
  · intro h
    obtain ⟨k,hk,h⟩ := (L.res_iff M ..).mp h
    obtain ⟨f,rfl⟩ := (pure_factors _ k).mp hk
    exact ⟨f,funext h⟩
  · rintro ⟨f,rfl⟩
    exact f.res t

theorem layout_on (L : Layout S X) (D : Set S) (hd : D.Nonempty) (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val := by
  classical
  let g : S → D := fun s => if hs : s ∈ D then ⟨s,hs⟩ else ⟨hd.choose, hd.choose_spec⟩
  refine ⟨L.map g,?_⟩
  rw [← Layout.map_comp, L.map_congr (g := id), L.map_id]
  intro s hs
  simp [g, h hs]

/- Array dictionary, unconditional. -/
theorem arrayLaws : ArrayLaws where
  cartesian := Frame.cartesian
  available := Frame.available
  product := Frame.product
  pi := Frame.pi
  group := Frame.group
  relabel := Frame.relabel
  entry := Frame.entry
  from_leg := Frame.from_leg
  pure := pure_factors
  res := res_legMaps
  supp := Frame.supp
  finite L := L.finite_supp
  onSet := layout_on
  pure_map hf L t := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g
  res_map hf L M t u := by
    obtain ⟨g,hg⟩ := hf.hasLeftInverse
    refine ⟨fun h => ?_, fun h => h.map _⟩
    simpa only [← Layout.map_comp,hg.id,Layout.map_id] using h.map g

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Support.lean -/
section

/- # Support calculus for TensorPrice objects

We use the TensorPrice library and its layout support calculus. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {S T K X : Type} [Field K]

theorem obj_inj {f : S → T} (hf : Function.Injective f) :
    Function.Injective (Obj.map (K := K) f) := by
  rintro x y h
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [Raw.obj_eq]
  rw [← Raw.map_obj, ← Raw.map_obj, Raw.obj_eq] at h
  rcases h with ⟨e,he,h⟩|h
  · refine .inl ⟨e, fun i x y hxy => ?_, h⟩
    rw [← s.lay.rel_map_of_injective f hf]
    exact he _ ((r.lay.rel_map_of_injective f hf i x y).mpr hxy)
  · exact .inr h

theorem obj_range (f : S → T) (x : Obj K T) :
    x ∈ Set.range (Obj.map f) ↔ x.supp ⊆ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Obj.supp_map]
    exact Set.image_subset_range ..
  intro h
  cases isEmpty_or_nonempty S
  · by_cases hx : x = 0
    · exact ⟨0,(map_zero _).trans hx.symm⟩
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [Obj.supp_obj hx] at h
    have : Subsingleton r.X :=
      Layout.subsingleton_of_supp (L := r.lay)
        (Set.eq_empty_of_forall_notMem fun i hi => isEmptyElim (h hi).choose)
    refine ⟨(Raw.of (.subsingle S r.X) r.val).obj, ?_⟩
    rw [← Raw.map_obj, Raw.obj_eq]
    refine .inl ⟨Equiv.refl _, ?_, fun _ => rfl⟩
    intro i a b _
    rw [Subsingleton.elim (α := r.X) b a]
    exact r.lay.refl _ _
  · refine ⟨Obj.map (Function.invFun f) x, ?_⟩
    rw [Obj.map_map, Obj.map_congr (g := id), Obj.map_id]
    intro y hy
    exact Function.invFun_eq (h hy)

/- Literal Cartesian representatives including the empty site set. -/
theorem obj_cart [Finite S] (x : Obj K S) :
    ∃ (A : S → Type) (_ : ∀ s, Finite (A s)) (t : (∀ s, A s) → K),
      x = (Raw.of (cart A) t).obj := by
  by_cases hx : x = 0
  · exact ⟨fun _ => Unit, fun _ => inferInstance, 0, hx.trans (Raw.obj_zero.mpr rfl).symm⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  have : Nonempty r.X := (Raw.exists_ne hx).nonempty
  refine ⟨_,fun _ => inferInstance,r.val ∘ r.lay.legEquiv.symm, ?_⟩
  rw [Raw.obj_eq]
  exact .inl ⟨_,r.lay.local_legEquiv, fun i =>
    congrArg r.val (r.lay.legEquiv.symm_apply_apply i).symm⟩

theorem obj_finite (x : Obj K S) :
    ∃ (s : Finset S) (y : Obj K s), Obj.map (Subtype.val : s → S) y = x := by
  refine ⟨x.finite_supp.toFinset,(obj_range _ _).mpr ?_⟩
  simp

/- Compatible values glue (cf. `GlueValues`). -/
theorem glue_obj {V : Type*} (p : (s : Finset S) → Obj K s → V) :
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → V, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x) := by
  classical
  constructor
  · intro h
    have well (s t : Finset S) (x : Obj K s) (y : Obj K t)
        (he : Obj.map (Subtype.val : s → S) x = Obj.map (Subtype.val : t → S) y) :
        p s x = p t y := by
      rw [← h s (s ∪ t) Finset.subset_union_left, ← h t (s ∪ t) Finset.subset_union_right]
      apply congrArg
      apply obj_inj Subtype.val_injective
      rw [Obj.map_map, Obj.map_map]
      exact he
    choose s y hy using fun x : Obj K S => obj_finite x
    refine ⟨fun x => p _ (y x), fun t z => well _ _ _ _ (hy _), ?_⟩
    intro q hq
    exact funext fun x => (congrArg q (hy x).symm).trans (hq _ _)
  · rintro ⟨_,h,-⟩ s t hst x
    rw [← h,← h,Obj.map_map]
    rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Blocks.lean -/
section

/- # Separation into blocks

Continuing the multiplexing and padding techniques of
Tensor/Flat/Profile (`Block.extract` etc.), Tensor/Flat/Laws.
Also compare the tensor semiring in OAI/LinearAlgebra/SpectralBooks
(a different formalism). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X Y : Type} [Field K] {L : Layout S X} {M : Layout S Y}

lemma tensorClass_onto : Function.Surjective (tensorClass : Obj K S → _) := Quotient.mk_surjective

lemma tensorClass_eq {x y : Obj K S} : tensorClass x = tensorClass y ↔ x.Res y ∧ y.Res x :=
  ⟨Quotient.exact, @Quotient.sound _ (mutualSetoid K S) _ _⟩

/- Zero padding. Adapted from `pad_price` in Tensor/Flat/Laws. -/
lemma tensorClass_embed [Finite X] [Finite Y] {e : X → Y} (he : L.Local M e)
    (hi : Function.Injective e)
    {t : X → K} {u : Y → K} (hp : ∀ x, u (e x) = t x)
    (hz : ∀ y ∉ Set.range e, u y = 0) :
    tensorClass (Raw.of L t).obj = tensorClass (Raw.of M u).obj := by
  classical
  let := Fintype.ofFinite X
  refine tensorClass_eq.mpr ⟨Obj.res_obj.mpr ?_, Obj.res_obj.mpr ?_⟩
  · change L.Res t M u
    rw [Layout.res_iff]
    refine ⟨_,Layout.pure_eq (he.comp (L.local_fst M)) (L.local_snd M), fun y => ?_⟩
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy
      simp [hp,hi.eq_iff]
    · rw [hz y hy]
      have hn (x : X) : e x ≠ y := fun h => hy ⟨x,h⟩
      simp [hn]
  · change M.Res u L t
    rw [← funext hp]
    exact Layout.res_pull _ he

section Disjoint
variable (A : J → S → Type) (j : J)

lemma embedBlock_inj : Function.Injective (embedBlock A j) := by
  intro x y h
  funext s
  simpa [embedBlock] using congrFun h s

lemma embedBlock_local : (cart _).Local (cart _) (embedBlock A j) := by
  intro s x y h i he
  simp [embedBlock,h i he]

lemma block_embed (t : (∀ s, A j s) → K) (x) :
    block A j t (embedBlock A j x) = t x :=
  (embedBlock_inj A j).extend_apply ..

lemma block_zero (t : (∀ s, A j s) → K) (y) (hy : y ∉ Set.range (embedBlock A j)) :
    block A j t y = 0 := Function.extend_apply' _ _ _ hy

lemma tensorClass_block [Finite J] [Finite S] [∀ j s, Finite (A j s)] (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj :=
  (tensorClass_embed (embedBlock_local A j) (embedBlock_inj A j) (block_embed A j t)
    (block_zero A j t)).symm

lemma block_site (t : (∀ s, A j s) → K) {x} (h : block A j t x ≠ 0) (s : S) :
    (x s).fst = j := by
  by_cases hx : x ∈ Set.range (embedBlock A j)
  · obtain ⟨_,rfl⟩ := hx
    rfl
  exact (h (block_zero A j t x hx)).elim

lemma reads_block (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s := by
  intro i j x y hx hy e
  exact (block_site A i _ hx s).symm.trans
    ((congrArg Sigma.fst (e s rfl)).trans (block_site A j _ hy s))

end Disjoint

lemma readingRules (K S : Type) [Field K] [Finite S] : ReadingRules K S where
  embed _ _ _ := ⟨block_embed _ _ _,block_zero _ _ _⟩
  pad A _ j t := tensorClass_block A j t
  reads := reads_block
  exists_rep x := by
    choose z hz using fun j => tensorClass_onto (x j)
    choose A hfin u hu using fun j => obj_cart (z j)
    refine ⟨_,inferInstance,cart _,_,reads_block A u, fun j => ?_⟩
    rw [tensorClass_block,← hu,hz]

/- ## Multiplexing -/

lemma Reads.decode [Nonempty J] {t : J → X → K} {s : S} (h : Reads L t s) :
    ∃ d : X → J, L.At s d ∧ ∀ j x, t j x ≠ 0 → d x = j := by
  classical
  have (i : L.Leg s) : ∃ j : J, ∀ k x, t k x ≠ 0 → L.coord s x = i → j = k := by
    by_cases hi : ∃ k x, t k x ≠ 0 ∧ L.coord s x = i
    · obtain ⟨j,y,hj,rfl⟩ := hi
      exact ⟨j,fun k x hx e => h j k y x hj hx ((L.coord_eq_iff ..).mp e.symm)⟩
    exact ⟨Classical.arbitrary _,fun k x hx e => (hi ⟨k,x,hx,e⟩).elim⟩
  choose d hd using this
  exact ⟨_,(L.at_coord s).then_apply d, fun j x hx => hd _ j x hx rfl⟩

section
variable [Fintype S] [Fintype X] [Fintype J]

lemma send_sum (f : LegMaps K L M) (t : J → X → K) :
    send f (∑ j, t j) = ∑ j, send f (t j) := by
  funext y
  simp only [send, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma send_congr {f g : LegMaps K L M} (t : X → K)
    (h : ∀ s x y, t x ≠ 0 → f.entry s (x,y) = g.entry s (x,y)) :
    send f t = send g t := by
  funext y
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : t x = 0
  · simp [hx]
  exact congrArg _ (Finset.prod_congr rfl (fun s _ => h s x y hx))

lemma multiplex [Nonempty J] (t : J → X → K) (h : ∀ s, Reads L t s)
    (f : J → LegMaps K L M) :
    ∃ g : LegMaps K L M,
      (∀ s z, ∃ j, g.entry s z = (f j).entry s z) ∧
      send g (∑ j, t j) = ∑ j, send (f j) (t j) := by
  choose d hd hr using fun s => (h s).decode
  let g : LegMaps K L M := {
    entry := fun s z => (f (d s z.1)).entry s z
    at_leg := by
      intro s z w e
      dsimp only
      rw [hd s _ _ e.1]
      exact (f _).at_leg _ _ _ e
  }
  refine ⟨g, fun _ _ => ⟨_,rfl⟩,?_⟩
  rw [send_sum]
  refine Finset.sum_congr rfl fun j _ => send_congr _ fun s x y hx => ?_
  simp [g,hr s j x hx]

end

lemma reads_res [Finite S] [Nonempty S] [Finite X] [Fintype J]
    (t : J → X → K) (h : ∀ s, Reads L t s) (u : Y → K) :
    L.Res (∑ j, t j) M u ↔
      ∃ v : J → Y → K, (∀ j, L.Res (t j) M (v j)) ∧ ∑ j, v j = u := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite S
  simp only [res_legMaps]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_, fun _ => ⟨f,rfl⟩,(send_sum f t).symm⟩
  · rintro ⟨v,hv,rfl⟩
    cases isEmpty_or_nonempty J
    · let g : LegMaps K L M := ⟨fun _ _ => 0,fun _ _ _ _ => rfl⟩
      exact ⟨g, by rw [send_sum]; simp⟩
    choose f hf using hv
    obtain ⟨g,_,hg⟩ := multiplex t h f
    exact ⟨g, by simp [hg,hf]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/DirectSum.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Pointwise

variable {K S J X Y : Type} [Field K]

namespace TensorClass

instance : LE (TensorClass K S) where
  le := Quotient.lift₂ (fun a b : Obj K S => b.Res a)
    (fun _ _ _ _ h g => propext ⟨fun f => g.2.trans (f.trans h.1),fun f => g.1.trans (f.trans h.2)⟩)

lemma tensorClass_le {x y : Obj K S} : tensorClass x ≤ tensorClass y ↔ y.Res x := Iff.rfl

instance : PartialOrder (TensorClass K S) where
  le_refl x := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    exact tensorClass_le.mpr (.refl _)
  le_trans x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    simp only [tensorClass_le]
    exact fun f g => g.trans f
  le_antisymm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact fun f g => tensorClass_eq.mpr ⟨tensorClass_le.mp g,tensorClass_le.mp f⟩

scoped instance : Zero (TensorClass K S) := ⟨tensorClass 0⟩
scoped instance : One (TensorClass K S) := ⟨tensorClass 1⟩
scoped instance : Mul (TensorClass K S) where
  mul := Quotient.lift₂ (fun a b : Obj K S => tensorClass (a*b))
    (fun _ _ _ _ f g => tensorClass_eq.mpr ⟨f.1.mul g.1,f.2.mul g.2⟩)

lemma tensorClass_zero : tensorClass 0 = (0 : TensorClass K S) := rfl
lemma tensorClass_one : tensorClass 1 = (1 : TensorClass K S) := rfl
lemma tensorClass_mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y := rfl

scoped instance : CommMonoidWithZero (TensorClass K S) where
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    obtain ⟨z,rfl⟩ := tensorClass_onto z
    exact congrArg tensorClass (mul_assoc x y z)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact congrArg tensorClass (mul_comm x y)
  one_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (one_mul x)
  mul_one x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_one x)
  zero_mul x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (zero_mul x)
  mul_zero x := by obtain ⟨x,rfl⟩ := tensorClass_onto x; exact congrArg tensorClass (mul_zero x)

def mapTensorClass : Obj K S →*₀ TensorClass K S where
  toFun := tensorClass
  map_zero' := tensorClass_zero
  map_one' := tensorClass_one
  map_mul' := tensorClass_mul

lemma tensorClass_pow (x : Obj K S) (n : ℕ) : tensorClass (x^n) = tensorClass x ^ n :=
  map_pow mapTensorClass x n

lemma tensorClass_eq_zero {x : Obj K S} : tensorClass x = 0 ↔ x = 0 :=
  ⟨fun e => by
    by_contra hx
    exact ((tensorClass_eq.mp (show tensorClass x = tensorClass 0 from e)).2.ne hx) rfl, fun e => e ▸ rfl⟩

lemma nonneg (x : TensorClass K S) : 0 ≤ x := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  exact tensorClass_le.mpr (.zero _)

/- All restrictions to layout M. -/
def down [Finite Y] (M : Layout S Y) (x : TensorClass K S) : Set (Y → K) :=
  {u | tensorClass (Raw.of M u).obj ≤ x}

lemma le_iff_down {x y : TensorClass K S} :
    x ≤ y ↔ ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M x ⊆ down M y := by
  constructor
  · intro h _ _ M u hu
    exact le_trans (show tensorClass (Raw.of M u).obj ≤ x from hu) h
  · intro h
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact h r.lay (show r.val ∈ down r.lay (tensorClass r.obj) from le_refl (tensorClass r.obj))

lemma ext_down {x y : TensorClass K S} (h : ∀ {Y : Type} [Finite Y] (M : Layout S Y),
    down M x = down M y) : x = y :=
  le_antisymm (le_iff_down.mpr fun M => (h M).subset) (le_iff_down.mpr fun M => (h M).symm.subset)

lemma down_zero [Finite Y] (M : Layout S Y) : down M 0 = (0 : Set (Y → K)) := by
  ext u
  change tensorClass (Raw.of M u).obj ≤ 0 ↔ u = 0
  have z (x : TensorClass K S) : x ≤ 0 ↔ x = 0 := ⟨fun h => le_antisymm h (nonneg _),le_of_eq⟩
  rw [z,tensorClass_eq_zero,Raw.obj_zero]

variable [Finite S] [Nonempty S]

lemma down_reads [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) [Finite Y] (M : Layout S Y) :
    down M (tensorClass (Raw.of L (∑ j, t j)).obj) =
      ∑ j, down M (tensorClass (Raw.of L (t j)).obj) := by
  ext u
  rw [Set.mem_fintype_sum]
  simp only [down, Set.mem_ofPred_eq, tensorClass_le, Obj.res_obj, exists_prop]
  exact reads_res t h _

lemma exists_add (x y : TensorClass K S) :
    ∃ z, ∀ {Y : Type} [Finite Y] (M : Layout S Y), down M z = down M x + down M y := by
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep (cond · x y)
  exact ⟨tensorClass (Raw.of L (∑ j, t j)).obj, fun M => by
    rw [down_reads L t h M,Fintype.sum_bool,ht,ht]; rfl⟩

scoped instance : Add (TensorClass K S) := ⟨fun x y => (exists_add x y).choose⟩

lemma down_add [Finite Y] (M : Layout S Y) (x y : TensorClass K S) :
    down M (x+y) = down M x + down M y := (exists_add x y).choose_spec _

scoped instance : AddCommMonoid (TensorClass K S) := {
  nsmul := nsmulRec, add_assoc _ _ _ := ext_down fun _ => by simp [down_add, add_assoc],
  zero_add _ := ext_down fun _ => by simp [down_add, down_zero], add_zero _ :=
    ext_down fun _ => by simp [down_add, down_zero], add_comm _ _ :=
    ext_down fun _ => by simp [down_add, add_comm] }

scoped instance : IsOrderedAddMonoid (TensorClass K S) :=
  { add_le_add_left x y h z := le_iff_down.mpr fun M => by
      rw [down_add, down_add]
      exact Set.add_subset_add (le_iff_down.mp h M) Set.Subset.rfl }

lemma down_sum [Finite Y] (M : Layout S Y) [Fintype J] (f : J → TensorClass K S) :
    down M (∑ j, f j) = ∑ j, down M (f j) :=
  map_sum (⟨⟨down M,down_zero M⟩,down_add M⟩ : TensorClass K S →+ _) ..

lemma direct [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj :=
  ext_down fun _ => by rw [down_sum, down_reads L t h]

private lemma distribute (x : TensorClass K S) [Fintype J] (f : J → TensorClass K S) :
    x * (∑ j, f j) = ∑ j, x * f j := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep f
  simp only [← ht, ← tensorClass_mul]
  rw [← direct L t h,← tensorClass_mul]
  change tensorClass (Raw.of (r.lay.prod L) (tmul r.val (∑ j, t j))).obj =
    ∑ j, tensorClass (Raw.of (r.lay.prod L) (tmul r.val (t j))).obj
  rw [show tmul r.val (∑ j, t j) = ∑ j, tmul r.val (t j) by funext; simp [Finset.mul_sum]]
  apply direct
  intro s i j x y hx hy e
  exact h s i j x.2 y.2 (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) e.2

lemma distrib (x y z : TensorClass K S) :
    x * (y+z) = x*y + x*z := by
  simpa using distribute x (cond · y z)

scoped instance : CommSemiring (TensorClass K S) where
  left_distrib := distrib
  right_distrib x y z := by rw [mul_comm, distrib, mul_comm z x, mul_comm z y]

end TensorClass

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Spectrum.lean -/
section

/- # Spectral points and the semiring -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S I X : Type} [Field K]

/- Expanding shared labels in coordinates. -/
lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

namespace TensorClass

lemma pure_iff [Finite X] (L : Layout S X) (t : X → K) :
    L.Pure t ↔ tensorClass (Raw.of L t).obj ≤ 1 := by
  rw [← tensorClass_one, tensorClass_le,← Raw.one_obj]
  exact ⟨Obj.Res.pure (r := Raw.of L t) one_ne_zero, fun h =>
    Layout.Pure.res (Layout.pure_const _ _) (Obj.res_obj.mp h)⟩

lemma one_le {x : Obj K S} (h : x ≠ 0) : 1 ≤ tensorClass x :=
  tensorClass_le.mpr (.one h)

lemma pure_tensorClass [Finite X] (L : Layout S X) (t : X → K) (ht : L.Pure t) (hne : t ≠ 0) :
    tensorClass (Raw.of L t).obj = 1 :=
  le_antisymm ((pure_iff ..).mp ht) (one_le (Raw.obj_ne.mpr hne))

variable [Finite S] [Nonempty S]

/- Shared on all sites = direct sum of units.
Compare Tensor/Flat/Profile's block price. -/
lemma diag (K S X : Type) [Field K] [Finite S] [Nonempty S] [Fintype X] :
    tensorClass (Raw.label K id X).obj = (Fintype.card X : TensorClass K S) := by
  classical
  let t (x : X) (y : S → X) : K := if y = fun _ => x then 1 else 0
  have hr (s : S) : Reads (cart _) t s := by
    intro i j x y hx hy e
    simp [t] at hx hy
    subst x; subst y
    exact e s rfl
  have ht (x) : tensorClass (Raw.of (cart _) (t x)).obj = (1 : TensorClass K S) := by
    apply pure_tensorClass
    · exact Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ _)
    · intro e
      simpa [t] using congrFun e (fun _ => x)
  change tensorClass (Raw.of (cart _) (shared S X K)).obj = _
  rw [show shared S X K = ∑ x, t x from shared_expansion ..,direct _ _ hr]
  simp [ht]

lemma diag_fin (n : ℕ) :
    tensorClass (Raw.label K id (Fin n)).obj = (n : TensorClass K S) := by
  rw [diag,Fintype.card_fin]

theorem ops : TensorClassOps K S where
  zero := tensorClass_zero
  one := tensorClass_one
  mul := tensorClass_mul
  direct := direct
  diag X _ := diag K S X
  copies x n := by rw [tensorClass_mul,diag_fin,nsmul_eq_mul]

end TensorClass

open scoped NNReal

theorem point_iff [Finite S] [Nonempty S] [CommSemiring (TensorClass K S)] (ops : TensorClassOps K S)
    (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x) := by
  constructor
  · intro h
    let v : TensorClass K S → ℝ≥0 := Quotient.lift (fun x => ⟨f x,h.nonneg _⟩)
      fun _ _ e => Subtype.ext (le_antisymm (h.res e.2) (h.res e.1))
    let g : TensorClass K S →+* ℝ≥0 := {
      toFun := v
      map_zero' := by rw [← ops.zero]; exact Subtype.ext h.zero
      map_one' := by rw [← ops.one]; exact Subtype.ext h.one
      map_mul' := by
        intro x y
        obtain ⟨x,rfl⟩ := tensorClass_onto x
        obtain ⟨y,rfl⟩ := tensorClass_onto y
        rw [← ops.mul]
        exact Subtype.ext (h.mul x y)
      map_add' := by
        intro x y
        obtain ⟨X,_,L,t,hr,ht⟩ := (readingRules K S).exists_rep (cond · x y)
        change v (cond true x y + cond false x y) =
          v (cond true x y) + v (cond false x y)
        rw [← ht,← ht,← show tensorClass (Raw.of L (∑ j, t j)).obj = _ from
          (ops.direct L t hr).trans (Fintype.sum_bool _)]
        exact Subtype.ext ((h.direct L t hr).trans (Fintype.sum_bool _))
    }
    exact ⟨g,fun _ => rfl,fun _ _ e => h.res e⟩
  · rintro ⟨g,hg,hm⟩
    exact {
      nonneg := fun x => by rw [hg]; exact (g _).prop
      zero := by simp [hg,ops.zero]
      one := by simp [hg,ops.one]
      mul := fun _ _ => by simp [hg,ops.mul]
      res := by intro x y e; rw [hg,hg]; exact hm _ _ e
      direct := by
        intro J X _ _ L t h
        simp [hg,ops.direct L t h]
    }

theorem semiringSpectrum : SemiringSpectrum where
  reading K S _ _ _ := readingRules K S
  exists_semiring _ _ _ _ _ := ⟨_,TensorClass.ops⟩
  spectrum := point_iff

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Rank.lean -/
section

/- # Bounding by rank

Uses `Raw.format` of the tensor price shared-label calculus. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X : Type} [Field K]

open TensorClass

namespace Point

variable (φ : Point K S)

lemma res {x y} (h : x.Res y) : φ y ≤ φ x := φ.2.res h

def toMonoid : Obj K S →*₀ ℝ where
  toFun := φ
  map_mul' := φ.2.mul
  map_zero' := φ.2.zero
  map_one' := φ.2.one

lemma mul (x y) : φ (x*y) = φ x * φ y := φ.2.mul x y

lemma pow (x) (n : ℕ) : φ (x^n) = φ x ^ n := map_pow φ.toMonoid x n

lemma nonneg (x) : 0 ≤ φ x := φ.2.nonneg x

lemma one_le {x} (h : x ≠ 0) : 1 ≤ φ x := by rw [← φ.2.one]; exact φ.res (.one h)

lemma pos {x} (h : x ≠ 0) : 0 < φ x := lt_of_lt_of_le zero_lt_one (φ.one_le h)

variable [Finite S] [Nonempty S]

lemma exists_value : ∃ f : TensorClass K S →+* ℝ, (∀ x, f (tensorClass x) = φ x) := by
  obtain ⟨g,h,_⟩ := (point_iff TensorClass.ops _).mp φ.2
  exact ⟨NNReal.toRealHom.comp g, fun x => (h x).symm⟩

def value : TensorClass K S →+* ℝ := φ.exists_value.choose

lemma value_tensorClass (x) : φ.value (tensorClass x) = φ x := φ.exists_value.choose_spec _

lemma monotone : Monotone φ.value := by
  intro x y
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  rw [value_tensorClass,value_tensorClass,tensorClass_le]
  exact φ.res

lemma diag (X : Type) [Fintype X] :
    φ (Raw.label K id X).obj = Fintype.card X := by
  rw [← value_tensorClass,TensorClass.diag,map_natCast]

lemma bit : φ (coin K S) = 2 := by
  rw [coin, φ.diag]; norm_num

end Point

variable [Finite S] [Nonempty S]

lemma tensorClass_le_sum [Finite X] (L : Layout S X) (t : X → K) [Fintype J] (x : J → TensorClass K S) :
    tensorClass (Raw.of L t).obj ≤ ∑ j, x j ↔
      ∃ u : J → X → K, t = ∑ j, u j ∧ ∀ j, tensorClass (Raw.of L (u j)).obj ≤ x j := by
  open scoped Pointwise in
    change t ∈ down L (∑ j, x j) ↔ _
  rw [down_sum, Set.mem_fintype_sum]
  exact exists_congr fun u => by rw [exists_prop, and_comm, eq_comm]; rfl

lemma tensorClass_le_card {x : TensorClass K S} (m n : ℕ) (h : m ≤ n) (hx : x ≤ m) : x ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_trans hx (le_add_of_nonneg_right (TensorClass.nonneg _))

lemma exists_nat_bound (x : TensorClass K S) : ∃ n : ℕ, x ≤ n := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact ⟨0, by rw [z, tensorClass_zero,Nat.cast_zero]⟩
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := (Raw.exists_ne z).nonempty
  refine ⟨Fintype.card r.X, ?_⟩
  rw [← diag,tensorClass_le]
  exact r.format id (by simp)

lemma rank_iff (x : Obj K S) (n : ℕ) : tensorRank x ≤ n ↔ tensorClass x ≤ n := by
  simp only [tensorRank,← tensorClass_le,diag_fin]
  have ne : {n : ℕ | tensorClass x ≤ n}.Nonempty := exists_nat_bound (tensorClass x)
  exact ⟨fun h => tensorClass_le_card _ _ h (Nat.sInf_mem ne), fun h => Nat.sInf_le h⟩

lemma Point.le_rank (φ : Point K S) (x) : φ x ≤ tensorRank x := by
  simpa only [Point.value_tensorClass,map_natCast] using φ.monotone ((rank_iff x _).mp le_rfl)

theorem rankBounds : RankBounds := by
  intro K S _ _ _
  exact {
    zero := Nat.eq_zero_of_le_zero ((rank_iff ..).mpr (by rw [tensorClass_zero,Nat.cast_zero]))
    res := fun x n => by rw [rank_iff,← tensorClass_le,diag_fin]
    decomp := by
      intro X _ L t n
      simpa only [rank_iff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_one, pure_iff] using tensorClass_le_sum L t (fun _ : Fin n => 1)
    bounds := fun φ x => ⟨φ.one_le,φ.le_rank x⟩
    pure := by
      intro φ X _ L t ht hne
      rw [← Point.value_tensorClass, pure_tensorClass L t ht hne,map_one]
  }

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Compactness.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

namespace Point

open Topology

variable {K S : Type} [Field K]

lemma continuous_eval (x) : Continuous (fun p : Point K S => p x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Point K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  by
    have hv : Continuous (fun a => (f a).val) := continuous_pi h
    exact hv.subtype_mk (fun a => (f a).property)

instance : T2Space (Point K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPoint p})

lemma closed : IsClosed {p : Obj K S → ℝ | IsPoint p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  have aux (E : Set _) (hc : IsClosed E) (hs : {p | IsPoint p} ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (e _) continuous_const) (fun _ g => g.zero)
    one := aux {p | p 1 = 1} (isClosed_eq (e _) continuous_const) (fun _ g => g.one)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (e _)) (fun _ g => g.nonneg _)
    mul := fun x y =>
      aux {p | p (x*y) = p x * p y}
        (isClosed_eq (e _) ((e x).mul (e y))) (fun _ g => g.mul _ _)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x} (isClosed_le (e y) (e x)) (fun _ g => g.res hxy)
    direct := fun L t hr =>
      aux {p | p (Raw.of L (∑ j, t j)).obj = ∑ j, p (Raw.of L (t j)).obj}
        (isClosed_eq (e _) (continuous_finsetSum _ (fun _ _ => e _)))
        (fun _ g => g.direct L t hr)
  }

lemma compact [Finite S] [Nonempty S] : IsCompact {p : Obj K S → ℝ | IsPoint p} :=
  (isCompact_univ_pi fun x => isCompact_Icc (a := (0 : ℝ)) (b := tensorRank x))
    |>.of_isClosed_subset closed fun p hp _ _ =>
      ⟨hp.nonneg _,(show Point K S from ⟨p,hp⟩).le_rank _⟩

instance [Finite S] [Nonempty S] : CompactSpace (Point K S) := isCompact_iff_compactSpace.mp compact

end Point

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Comparison.lean -/
section

/- # Spectral comparison and uniform approximation -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/- Proposition 3.1: compactness, strict comparison, and equality
of all possible joint evaluations after scalar extension. -/
class Spectral : Prop where
  compact (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    CompactSpace (Point K S)

  strict {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n)

  extension {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x

class PointApprox : Prop where
  approx {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (f : Point K S → ℝ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
      ∀ φ : Point K S, |(Real.logb 2 (φ x) - Real.logb 2 (φ y)) / m - f φ| ≤ ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/CompactApprox.lean -/
section

/- # Log approximation on compact subsets

In addition to PointApprox for the whole spectrum in bits,
any compact subset and logs in nats. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/- Uniform density on any compact subset. -/
def CompactApprox : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (s : Set (Point K S)), IsCompact s →
    ∀ (f : s → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
        ∀ φ : s, |(Real.log (φ.val x) - Real.log (φ.val y)) / m - f φ| ≤ ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/LogApprox.lean -/
section

/- # Log approximation

Apply Stone–Weierstrass to the algebra spanned by evaluations of spectral points. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

open TensorClass

namespace LogApprox

variable {K S : Type} [Field K] {A : Type*} (v : A → Point K S)

def Approximable (f : A → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x y : Obj K S, x ≠ 0 ∧ y ≠ 0 ∧
    ∀ a, |Real.log (v a x) - Real.log (v a y) - f a| ≤ ε

lemma add {f g : A → ℝ} (hf : Approximable v f) (hg : Approximable v g) : Approximable v (f+g) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ (half_pos he)
  obtain ⟨x',y',hx',hy',h'⟩ := hg _ (half_pos he)
  refine ⟨_,_,mul_ne_zero hx hx',mul_ne_zero hy hy', fun a => ?_⟩
  rw [Point.mul,Point.mul,Real.log_mul ((v a).pos hx).ne' ((v a).pos hx').ne',
    Real.log_mul ((v a).pos hy).ne' ((v a).pos hy').ne',Pi.add_apply]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h a),abs_le.mp (h' a)]

lemma neg {f : A → ℝ} (hf : Approximable v f) : Approximable v (-f) := by
  intro ε he
  obtain ⟨x,y,hx,hy,h⟩ := hf _ he
  exact ⟨y,x,hy,hx,fun a => by rw [Pi.neg_apply,← abs_neg]; convert h a using 2; ring⟩

private lemma error (B c : ℝ) (hc : 0 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ ∀ t : ℝ, 0 ≤ t → t ≤ B →
      |(m * Real.log (n+t) - m * Real.log n) - c*t| ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (((c*B)+1)*B/ε))
  have hn := (max_lt_iff.mp h).1
  let m := ⌊c*n⌋₊
  refine ⟨n,m,by exact_mod_cast hn, fun t ht hb => ?_⟩
  have hp := add_pos_of_pos_of_nonneg hn ht
  rw [← mul_sub,abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    calc
      _ ≤ (m : ℝ) * (t/n) := by
        rw [← Real.log_div hp.ne' hn.ne']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.log_le_sub_one_of_pos (div_pos hp hn)).trans ?_
        field_simp
        linarith
      _ ≤ (c*n) * (t/n) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hc hn.le)) (by positivity)
      _ ≤ _ := by field_simp; linarith
  · have lo : (m : ℝ) * (t/(n+t)) ≤ m * (Real.log (n+t) - Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have q := Real.log_le_sub_one_of_pos (div_pos hn hp)
      rw [Real.log_div hn.ne' hp.ne'] at q
      have : n / (n+t) + t / (n+t) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [this,q]
    refine (sub_le_sub_left lo _).trans ?_
    have H : (c*(n+t) - (m:ℝ))*t ≤ (n+t)*ε := calc
      _ ≤ ((c*B)+1)*t := mul_le_mul_of_nonneg_right (by
        linarith only [show c*n < (m:ℝ)+1 from Nat.lt_floor_add_one _,
          mul_le_mul_of_nonneg_left hb hc]) ht
      _ ≤ ((c*B)+1)*B := by
        have := ht.trans hb
        gcongr
      _ ≤ _ := ((div_lt_iff₀ he).mp (max_lt_iff.mp h).2).le.trans (by gcongr; linarith)
    field_simp
    linarith only [H]

variable [Finite S] [Nonempty S]

lemma basic_nn (x : Obj K S) (c : ℝ) (hc : 0 ≤ c) : Approximable v (fun a => c * v a x) := by
  intro ε he
  obtain ⟨n,m,hn,h⟩ := error (tensorRank x) c hc ε he
  have : NeZero n := ⟨hn.ne'⟩
  let y : Obj K S := (Raw.label K id (Fin n)).obj
  have hy : y ≠ 0 := Raw.label_ne _ _ _
  obtain ⟨z,hz⟩ := tensorClass_onto (tensorClass y + tensorClass x)
  have hz' : z ≠ 0 :=
    (tensorClass_le.mp (show tensorClass y ≤ tensorClass z by rw [hz]; exact le_add_of_nonneg_right (TensorClass.nonneg _))).ne hy
  refine ⟨_,_,pow_ne_zero m hz',pow_ne_zero m hy, fun a => ?_⟩
  have vy : (v a) y = n := by rw [← Point.value_tensorClass,diag_fin,map_natCast]
  rw [Point.pow,Point.pow,vy,← Point.value_tensorClass,hz,map_add,Point.value_tensorClass,vy,Point.value_tensorClass,
    Real.log_pow,Real.log_pow]
  exact h _ ((v a).nonneg _) ((v a).le_rank _)

lemma basic (x : Obj K S) (c : ℝ) : Approximable v (fun a => c * v a x) := by
  rcases le_total 0 c with h | h
  · exact basic_nn _ _ _ h
  · convert neg v (basic_nn v x _ (neg_nonneg.mpr h)) using 1
    ext; simp

lemma zero : Approximable v 0 := by
  convert basic v 1 0 using 1
  ext; simp

theorem all [TopologicalSpace A] [CompactSpace A]
    (hv : Continuous v) (hi : Function.Injective v)
    (f : A → ℝ) (hf : Continuous f) : Approximable v f := by
  let eval : Obj K S →* C(A,ℝ) := {
    toFun := fun x => ⟨fun a => v a x,(Point.continuous_eval x).comp hv⟩
    map_one' := ContinuousMap.ext fun a => (v a).2.one
    map_mul' := fun x y => ContinuousMap.ext fun a => (v a).mul x y
  }
  let B := Algebra.adjoin ℝ (MonoidHom.mrange eval : Set C(A,ℝ))
  have sep : B.SeparatesPoints := by
    intro a b hab
    obtain ⟨x,hx⟩ : ∃ x, v a x ≠ v b x := by
      by_contra! he
      exact hab (hi (Subtype.ext (funext he)))
    exact ⟨_,⟨eval x,Algebra.subset_adjoin ⟨x,rfl⟩,rfl⟩,hx⟩
  have ok (g) (hg : g ∈ B.toSubmodule) : ∀ c : ℝ, Approximable v (⇑(c • g)) := by
    rw [Algebra.adjoin_eq_span,Submonoid.closure_eq] at hg
    induction hg using Submodule.span_induction with
    | mem _ hx => obtain ⟨x,rfl⟩ := hx; exact basic v x
    | zero => intro c; rw [smul_zero]; exact zero v
    | add x y _ _ ix iy => intro c; rw [smul_add]; exact add v (ix c) (iy c)
    | smul r x _ ix => intro c; rw [smul_smul]; exact ix _
  intro ε he
  obtain ⟨⟨g,hg⟩,h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      B sep f hf _ (half_pos he)
  obtain ⟨x,y,hx,hy,hxy⟩ := (show Approximable v g from one_smul ℝ g ▸ ok g hg 1) _ (half_pos he)
  refine ⟨x,y,hx,hy,fun a => ?_⟩
  have : |g a - f a| < ε/2 := h a
  exact (abs_sub_le _ (g a) _).trans
    ((add_le_add (hxy a) this.le).trans (add_halves _).le)

/- A closed subset is detected just by two-object comparisons. -/
theorem detect (φ : Point K S) (s : Set (Point K S)) (hs : IsClosed s)
    (h : ∀ (x y : Obj K S), x ≠ 0 → y ≠ 0 →
      (∀ ψ ∈ s, (ψ : Point K S) x ≤ ψ y) → φ x ≤ φ y) :
    φ ∈ s := by
  by_contra hφ
  obtain ⟨f,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed hs isClosed_singleton
    (Set.disjoint_singleton_right.mpr hφ)
  obtain ⟨x,y,hx,hy,k⟩ := all id continuous_id Function.injective_id
    (fun ψ => f ψ - 1/2) (f.continuous.sub continuous_const) (1/4) (by norm_num)
  simp only [id_eq,abs_le] at k
  have e := h x y hx hy (fun ψ hψ =>
    (Real.log_le_log_iff (ψ.pos hx) (ψ.pos hy)).mp
      (by linarith only [k ψ, show f ψ = 0 from h₀ hψ]))
  linarith only [k φ, show f φ = 1 from h₁ rfl, Real.log_le_log (φ.pos hx) e]

end LogApprox

theorem compactLogApprox : CompactApprox := by
  intro K S _ _ _ s hs f hf ε he
  let := isCompact_iff_compactSpace.mp hs
  obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all _ continuous_subtype_val Subtype.val_injective f hf ε he
  exact ⟨x,y,1,hx,hy,Nat.one_pos,fun a => by simpa using h a⟩

theorem pointLogApprox : PointApprox where
  approx f hf ε he := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨x,y,hx,hy,h⟩ := LogApprox.all id continuous_id Function.injective_id
      _ (hf.mul (continuous_const (y := Real.log 2))) _ (mul_pos he hl)
    refine ⟨x,y,1,hx,hy,Nat.one_pos, fun a => ?_⟩
    rw [Nat.cast_one,div_one,Real.logb,Real.logb,← sub_div,div_sub' hl.ne',
      abs_div,abs_of_pos hl,div_le_iff₀ hl,mul_comm (Real.log _)]
    exact h a

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/FullWidth.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S X I J : Type} [Field K]

namespace Full

open TensorClass Filter

variable (p : Price K S)

def value : TensorClass K S →*₀ ℝ where
  toFun := Quotient.lift p.ρ fun _ _ h => le_antisymm (p.ρ_res h.2) (p.ρ_res h.1)
  map_one' := p.ρ_one
  map_zero' := p.ρ_zero
  map_mul' := by
    intro x y
    obtain ⟨x,rfl⟩ := tensorClass_onto x
    obtain ⟨y,rfl⟩ := tensorClass_onto y
    exact p.ρ_mul x y

lemma value_tensorClass (x) : value p (tensorClass x) = p.ρ x := rfl

lemma mono : Monotone (value p) := by
  intro x y h
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  exact p.ρ_res (tensorClass_le.mp h)

lemma nn (x) : 0 ≤ value p x := (map_zero (value p)).symm.le.trans (mono p (TensorClass.nonneg x))

lemma remove_linear {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a^n ≤ (n+1) * b^n) : a ≤ b := by
  by_contra! ba
  have ha := hb.trans_lt ba
  have h₁ := div_nonneg hb ha.le
  have h₂ := (div_lt_one ha).mpr ba
  obtain ⟨n, hn⟩ := (((tendsto_pow_const_mul_const_pow_of_lt_one 1 h₁ h₂).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) + 0 < 1))).exists
  rw [pow_one, ← add_one_mul, div_pow, ← mul_div_assoc, div_lt_one (pow_pos ha n)] at hn
  exact hn.not_ge (h n)

variable [Finite S] [Nonempty S]

lemma sandwich (hp : p.width id = 1) [Fintype J] [Nonempty J] (x : J → TensorClass K S) :
    value p (∑ j, x j) ≤ Fintype.card J * ∑ j, value p (x j) ∧
    ∑ j, value p (x j) ≤ Fintype.card J * value p (∑ j, x j) := by
  constructor
  · obtain ⟨X,_,L,t,h,ht⟩ := (readingRules K S).exists_rep x
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [hp,one_mul,rpow_bits,mul_comm,← value_tensorClass,← value_tensorClass,direct L t h] at hj
    simp only [ht] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ => nn p _) (Finset.mem_univ j)) (by positivity))
  · rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun _ hj =>
      mono p (Finset.single_le_sum (fun _ _ => TensorClass.nonneg _) hj))

lemma nat (hp : p.width id = 1) (n : ℕ) : value p n = n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← diag_fin,value_tensorClass,p.ρ_of (Raw.label_ne _ _ _),p.label,hp,one_mul,
      rpow_bits,Fintype.card_fin]

lemma add (hp : p.width id = 1) (x y : TensorClass K S) :
    value p (x+y) = value p x + value p y := by
  have pair (n : ℕ) :
      value p (x+y)^n ≤ (n+1) * (value p x + value p y)^n ∧
      (value p x + value p y)^n ≤ (n+1) * value p (x+y)^n := by
    rw [← map_pow,add_pow,add_pow,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    simpa only [map_mul,map_pow,nat p hp,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using
      sandwich p hp (fun i : Fin (n+1) => x^i.val * y^(n-i.val) * (n.choose i.val : TensorClass K S))
  exact le_antisymm
    (remove_linear (add_nonneg (nn p _) (nn p _)) fun n => (pair n).1)
    (remove_linear (nn p _) fun n => (pair n).2)

lemma isPoint (hp : p.width id = 1) : IsPoint p.ρ where
  zero := p.ρ_zero
  one := p.ρ_one
  nonneg := p.nonneg_ρ
  mul := p.ρ_mul
  res := p.ρ_res
  direct L t h := by
    simp only [← value_tensorClass,direct L t h]
    exact map_sum (⟨⟨value p,map_zero _⟩,add p hp⟩ : TensorClass K S →+ ℝ) ..

end Full

namespace Full

variable (p : Price K S)

lemma log (x) : Real.logb 2 (p.ρ x) = p x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [p.ρ_of hx,Real.logb_rpow (by norm_num) (by norm_num)]

lemma scale (r : ℝ) (hr : 0 < r) (x) :
    (p.scale r hr.le).ρ x = p.ρ x ^ r := by
  by_cases hx : x = 0
  · simp [hx,Real.zero_rpow hr.ne']
  rw [Price.ρ_of _ hx,p.ρ_of hx, Price.scale_apply,mul_comm,
    Real.rpow_mul (by positivity)]

lemma pull {I : Type} (f : I → S) (x : Obj K I) :
    (p.pull f).ρ x = p.ρ (Obj.map f x) := by
  simp [Price.ρ,Obj.map_eq_zero]

section

variable [Finite S]

lemma collapsed (hw : p.width id = 0) (x) : p x = 0 := by
  obtain ⟨n,hn⟩ := (coin_large x).exists
  refine le_antisymm ((p.res hn).trans ?_) (p.nonneg x)
  rw [Price.pow,show p (coin K S) = 0 from hw,mul_zero]

def normalized (hw : 0 < p.width id) :=
  p.scale _ (inv_pos.mpr hw).le

lemma norm_width (hw) : (normalized p hw).width id = 1 :=
  inv_mul_cancel₀ hw.ne'

lemma norm_un (hw) (x) :
    p.width id * normalized p hw x = p x :=
  mul_inv_cancel_left₀ hw.ne' _

lemma scaled : Scaled (p : Obj K S → ℝ) := by
  cases isEmpty_or_nonempty S
  · exact Or.inl p.empty_sites
  rcases (p.width_nonneg id).eq_or_lt with hw | hw
  · exact Or.inl (collapsed p hw.symm)
  · refine Or.inr ⟨⟨_,isPoint _ (norm_width p hw)⟩,_,hw, fun x => ?_⟩
    rw [show Real.logb 2 _ = normalized p hw x from log _ x, norm_un]

open TensorClass in
lemma soft [Nonempty S] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (read : ∀ s, Reads L t s) :
    SoftEq (p.width id) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  unfold SoftEq
  split
  next hw =>
    simpa only [normalized,scale p _ (inv_pos.mpr hw)] using
      (isPoint _ (norm_width p hw)).direct L t read
  next h =>
    have z := le_antisymm (not_lt.mp h) (p.width_nonneg id)
    intro b
    constructor
    · exact fun e => ⟨(p.nonneg_ρ _).trans e,
        fun j => le_trans (p.ρ_res (tensorClass_le.mp (by
          rw [direct L t read]
          exact Finset.single_le_sum (fun i _ =>
            TensorClass.nonneg (tensorClass (Raw.of L (t i)).obj)) (Finset.mem_univ j)))) e⟩
    rintro ⟨hb,hb'⟩
    cases isEmpty_or_nonempty J
    · have hz : (Raw.of L (∑ j, t j)).obj = 0 :=
        Raw.obj_zero.mpr (show ∑ j, t j = 0 by simp)
      rwa [hz,p.ρ_zero]
    obtain ⟨j,hj⟩ := p.ρ_sum L t id (by simp)
    rw [z,zero_mul,Real.rpow_zero,mul_one] at hj
    exact hj.trans (hb' j)

end

lemma rates : IsRates (p : Obj K S → ℝ) :=
  fun _ => scaled (p.pull _)

lemma direct [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g) (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj) := by
  let ι : Set.range g → S := Subtype.val
  let f := Function.invFun ι
  have hf : Function.LeftInverse f ι := Function.leftInverse_invFun Subtype.val_injective
  have hl : (L.map f).map ι = L := by
    rw [← Layout.map_comp]
    refine (L.map_congr ?_).trans L.map_id
    exact fun x hx => congrArg ι (hf ⟨x,supp hx⟩)
  have hr (a) : Reads (L.map f) t a := by
    have ha : Reads L t (ι a) := by
      obtain ⟨i,hi⟩ := a.2
      rw [show ι a = g i from hi.symm]
      exact read i
    exact fun j k x y hx hy e => ha j k x y hx hy (e _ (hf a))
  have e (u) : (p.pull ι).ρ (Raw.of (L.map f) u).obj = p.ρ (Raw.of L u).obj := by
    rw [pull]
    change p.ρ (Raw.of ((L.map f).map ι) u).obj = _
    rw [hl]
  have w : p.width ι = p.width g :=
    le_antisymm (p.width_mono (by simp [ι]; exact Set.Subset.rfl)) (p.width_mono (by simp [ι]; exact Set.Subset.rfl))
  simpa only [e,Price.width_pull,Function.comp_id,w] using soft (p.pull ι) _ _ hr

end Full

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Normalization.lean -/
section

/- # Normalization

The pointwise price topology at fixed positive width is exactly the
spectrum topology. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def Point.atWidth {K S : Type} [Field K] (φ : Point K S) (w : ℝ)
    (x : Obj K S) : ℝ :=
  w * Real.logb 2 (φ x)

class WidthScale : Prop where
  of_point {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) ∧
      φ.atWidth w (Raw.label K id (Fin 2)).obj = w

  collapsed {K S : Type} [Field K] [Finite S]
    (p : Rates K S) (h : p.width id ≤ 0) :
    ∀ x, p x = 0

  homeo (K S : Type) [Field K] [Finite S] [Nontrivial S]
    {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x

  rho {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (p : Price K S) :
    IsPoint p.ρ ↔ p.width id = 1

  ordinary {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (h : ¬ NumberField K)
    (φ : Point K S) :
    ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  notNF (K : Type) [RCLike K] : ¬ NumberField K

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Basic.lean -/
section

/- # Logarithmic price bounds

For upper bounds, the log price of the zero tensor is treated as minus infinity. -/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

/- ## Testing log-price bounds -/

section
variable {K E X : Type} [Field K]

/- Tensor as priced object. -/
abbrev lot [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

/- Log price ≤ c. -/
def Fits (p : Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

/- Binary-selector width. -/
abbrev wid (p : Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

end

/- One coordinate leg per index, placed at the given site. -/
abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Estimates.lean -/
section

/- # Price bounds for sums and products -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y : Type} [Field K]
variable {s u : Finset S} {p : Price K S} {x y : Obj K S} {c d : ℝ}

section lot
variable [Finite X]

@[simp]
lemma lot_zero {L : Layout S X} {t : X → K} : lot L t = 0 ↔ t = 0 := Raw.obj_zero
lemma lot_ne {L : Layout S X} {t : X → K} : lot L t ≠ 0 ↔ t ≠ 0 := Raw.obj_ne

lemma lot_supp {L : Layout S X} {t : X → K} : (lot L t).supp ⊆ L.supp :=
  Obj.supp_obj_le _

lemma lot_prod [Finite Y] (L : Layout S X) (M : Layout S Y) (t : X → K) (v : Y → K) :
    lot (L.prod M) (tmul t v) = lot L t * lot M v := rfl

lemma lot_pi {D : I → Type} [Fintype I] [∀ i, Finite (D i)]
    (L : ∀ i, Layout S (D i)) (t : ∀ i, D i → K) :
    lot (Layout.pi L) (tpi t) = ∏ i, lot (L i) (t i) :=
  Raw.pi_obj (fun i => Raw.of (L i) (t i))

lemma lot_power (L : Layout S X) (t : X → K) (n : ℕ) :
    lot (L.pow n) (tpow t n) = lot L t ^ n :=
  (Raw.of L t).power_obj n

lemma lot_map (f : S → T) (L : Layout S X) (t : X → K) :
    lot (L.map f) t = Obj.map f (lot L t) := rfl

end lot

lemma pull_extend {i : S → T} (hi : Function.Injective i) [Nonempty S]
    (p : Price K S) : ∃ q : Price K T, q.pull i = p := by
  obtain ⟨f,h⟩ := hi.hasLeftInverse
  refine ⟨p.pull f, ?_⟩
  refine Price.ext fun _ => ?_
  rw [←Price.pull_comp, h.comp_eq_id, Price.pull_apply, Obj.map_id]

/- ## Width and distance -/

lemma wid_nonneg (p : Price K S) (s : Finset S) : 0 ≤ wid p s := p.width_nonneg _

lemma wid_mono (p : Price K S) (hs : s ⊆ u) : wid p s ≤ wid p u := by
  apply p.width_mono
  simpa using (show (s : Set S) ⊆ u from hs)

lemma width_value (p : Price K S) [Finite I] {g : I → S} {s : Finset S}
    (h : Set.range g = s) : p.width g = wid p s := by
  apply le_antisymm <;> apply p.width_mono <;> simp [h]

lemma wid_pair [DecidableEq S] (p : Price K S) (a b : S) : wid p {a,b} = p.d a b := by
  rw [Price.d, Raw.edge_label]
  exact (width_value p (by ext; simp [eq_comm])).symm

lemma d_self (p : Price K S) (a : S) : p.d a a = 0 := by
  have h := p.colocate (Raw.edge K a a (Fin 2)).obj a
  rw [← Raw.map_obj, Raw.map_edge] at h
  exact h

lemma wid_single (p : Price K S) (a : S) : wid p {a} = 0 := by
  simpa [d_self] using wid_pair p a a

lemma wid_empty (p : Price K S) : wid p ∅ = 0 := by
  cases isEmpty_or_nonempty S with
  | inl _ => exact p.empty_sites _
  | inr h =>
    obtain ⟨a⟩ := h
    exact (wid_nonneg p ∅).antisymm' <| (wid_mono p (Finset.empty_subset _)).trans
      (wid_single p a).le

/- ## Sums and products -/

lemma fits_self (p : Price K S) (x : Obj K S) : Fits p x (p x) := fun _ => le_rfl
lemma fits_zero (p : Price K S) (c : ℝ) : Fits p 0 c := fun h => (h rfl).elim

namespace Fits

lemma mono (h : Fits p x c) (he : c ≤ d) : Fits p x d := fun z => (h z).trans he

lemma res (h : Fits p x c) (g : x.Res y) : Fits p y c :=
  fun z => (p.res g).trans (h (g.ne z))

lemma mul (h : Fits p x c) (g : Fits p y d) : Fits p (x*y) (c+d) :=
  fun z => (p.mul_le x y).trans <| add_le_add (h (left_ne_zero_of_mul z))
    (g (right_ne_zero_of_mul z))

lemma cancel {y : Obj K S} (h : Fits p (x*y) c) (hy : y ≠ 0) :
    Fits p x (c - p y) :=
  fun z => le_sub_iff_add_le.mpr (p.mul z hy ▸ h (mul_ne_zero z hy))

lemma apply (h : Fits p x c) (he : 0 ≤ c) : p x ≤ c := by
  by_cases z : x = 0
  · simpa [z]
  · exact h z

lemma pow (h : Fits p x c) (n : ℕ) : Fits p (x^n) (n*c) := by
  intro z
  cases n with
  | zero => simp
  | succ n =>
    rw [p.pow]
    gcongr
    exact h (right_ne_zero_of_mul (pow_succ x n ▸ z))

lemma prod [Fintype I] {x : I → Obj K S} {c : I → ℝ}
    (h : ∀ i, Fits p (x i) (c i)) :
    Fits p (∏ i, x i) (∑ i, c i) :=
  fun z => (p.prod_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h i (Finset.prod_ne_zero_iff.mp z i hi))

lemma sum [Finite X] [Fintype I] {L : Layout S X} {t : I → X → K}
    (h : ∀ i, Fits p (lot L (t i)) c) (hL : L.supp ⊆ s) :
    Fits p (lot L (∑ i, t i)) (c + wid p s * bits I) := by
  intro z
  have : Nonempty I := by
    by_contra! hi
    simp at z
  obtain ⟨i,zi,g⟩ := p.sum_hit L t ((↑) : s → S) (by simpa) z
  exact g.trans (add_le_add_left (h i zi) _)

lemma scale (h : Fits p x c) (r) (hr : 0 ≤ r) : Fits (p.scale r hr) x (r*c) :=
  fun z => mul_le_mul_of_nonneg_left (h z) hr

lemma unscale {r} (hr : 0 < r) (h : Fits (p.scale r hr.le) x (r*c)) :
    Fits p x c :=
  fun z => le_of_mul_le_mul_left (h z) hr

end Fits

lemma fits_pull {f : S → T} {p : Price K T} :
    Fits (p.pull f) x c ↔ Fits p (Obj.map f x) c := by simp [Fits]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Packing.lean -/
section

/- # Restriction and transport of coordinate legs -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y Z : Type} [Field K]

namespace Copy

/- ## Working with Raw and Obj -/

section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}

lemma lot_equiv (e : X ≃ Y) (he : L.Local M e) (h : ∀ i, x i = y (e i)) :
    lot L x = lot M y := Raw.obj_eq.mpr (.inl ⟨e,he,h⟩)

lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

lemma res_mask {f : Y → X} (hf : M.Local L f) {m : Y → K}
    (hm : M.Pure m) (h : ∀ j, y j = x (f j) * m j) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull_mul x hf hm

lemma res_sum [Fintype Z] {N : Layout S Z}
    {f : Y × Z → X} (hf : (M.prod N).Local L f)
    (h : ∀ j, y j = ∑ z, x (f (j,z))) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  change L.Res x M _
  simpa only [mul_one] using Layout.res_pull_contract x hf ((M.prod N).pure_const 1)

end

/- Moving all coordinates. -/
lemma dep_relay [Finite X] [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i, X → Y i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (Y i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (Y i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

lemma Fits.relay [Finite X] [Fintype I] {D : I → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {p : Price K S} {r} {t : X → K} {L M : Layout S X} (h : Fits p (lot L t) r)
    (c : ∀ i, X → D i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    Fits p (lot M t) (r + ∑ i, p.d (a i) (b i) * bits (D i)) :=
  (h.mul (Fits.prod (fun _ _ => (p.edge ..).le))).res
    (dep_relay t _ _ c a b hold hnew hsep)

section legs
variable {D : I → Type}

lemma legs_at (x : I → S) (i : I) : (legs D x).At (x i) (fun u => u i) :=
  fun _ _ h => h i rfl

lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)

lemma legs_map (x : I → S) (f : S → T) :
    (legs D x).map f = legs D (f ∘ x) := by simp [legs]

lemma Fits.move [Fintype I] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {x : I → S} {p : Price K S} {r} {t : (∀ i, D i) → K}
    (h : Fits p (lot (legs D x) t) r) (y : I → S) :
    Fits p (lot (legs D y) t) (r + ∑ i, p.d (y i) (x i) * bits (D i)) :=
  h.relay _ y x (legs_at _) (legs_at _) (fun _ _ => funext)

end legs

end Copy

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Copy/Mask.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S X I : Type} [Field K]

-- A price for a zero-one mask
def PriceBound [Finite X] (p : Price K S) (L : Layout S X) (P : X → Prop) (c : ℝ) : Prop :=
  Fits p (lot L (fun x => if P x then (1 : K) else 0)) c

section
variable [Finite X] {p : Price K S} {L : Layout S X}

lemma pure_fits (p : Price K S) {t : X → K} (ht : L.Pure t) : Fits p (lot L t) 0 :=
  fun _ => (p.pure_cost (Raw.of L t) ht).le

lemma PriceBound.mono {P : X → Prop} {c d : ℝ} (h : PriceBound p L P c) (hcd : c ≤ d) :
    PriceBound p L P d := Fits.mono h hcd

lemma PriceBound.and {P Q : X → Prop} {c d : ℝ} (h : PriceBound p L P c) (g : PriceBound p L Q d) :
    PriceBound p L (fun x => P x ∧ Q x) (c+d) := by
  apply (Fits.mul h g).res
  rw [← lot_prod]
  apply res_pull (L.local_id.prod L.local_id)
  intro x
  by_cases hP : P x <;> simp [hP]

lemma PriceBound.all [Fintype I] {P : I → X → Prop} {c} (h : ∀ i, PriceBound p L (P i) c) :
    PriceBound p L (fun x => ∀ i, P i x) (Fintype.card I * c) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply (Fits.prod h).res
  rw [← lot_pi]
  apply res_pull (f := fun x i => x)
  · exact fun _ _ _ h _ => h
  intro x
  rw [tpi_apply]
  split
  next g => simp [g]
  next g =>
    obtain ⟨i,hi⟩ := not_forall.mp g
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end

-- local-exponential separability with a size bound
def Tally (L : Layout S X) (f : X → ℤ) (r : ℕ) : Prop :=
  (∀ K : Type, ∀ [Field K], ∀ z : K, z ≠ 0 → L.Pure (fun x => z ^ (f x))) ∧
  ∀ x, |f x| ≤ r

namespace Tally

variable {L : Layout S X} {f g : X → ℤ} {r s : ℕ}

lemma mono (h : Tally L f r) (hrs : r ≤ s) : Tally L f s :=
  ⟨h.1, fun x => (h.2 x).trans (by exact_mod_cast hrs)⟩

lemma site {a} (hf : L.At a f) (hr : ∀ x, |f x| ≤ r) : Tally L f r :=
  ⟨fun _ _ z _ => (hf.then_apply (z ^ ·)).pure, hr⟩

lemma add (hf : Tally L f r) (hg : Tally L g s) : Tally L (fun x => f x + g x) (r+s) :=
  ⟨fun _ _ _ hz => ((hf.1 _ _ hz).mul (hg.1 _ _ hz)).congr
    fun _ => (zpow_add₀ hz ..).symm, fun x => by
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hf.2 x) (hg.2 x))⟩

lemma sub (hf : Tally L f r) (hg : Tally L g s) : Tally L (fun x => f x - g x) (r+s) := by
  simp only [sub_eq_add_neg]
  refine hf.add ⟨fun _ _ z hz => ?_, by simpa only [abs_neg] using hg.2⟩
  simpa only [inv_zpow, zpow_neg] using hg.1 _ _ (inv_ne_zero hz)

lemma sum [Fintype I] {f : I → X → ℤ} (hf : ∀ i, Tally L (f i) r) :
    Tally L (fun x => ∑ i, f i x) (Fintype.card I * r) := by
  rw [← Finset.card_univ]
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact ⟨fun _ _ _ _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul]
    rw [add_comm _ r]
    exact (hf i).add ih

lemma badge [Finite X] [Infinite K] {u : Finset S} (hf : Tally L f r)
    (hL : L.supp ⊆ u) (p : Price K S) :
    PriceBound p L (fun x => f x = 0) (wid p u * bits (Fin (2*r+1))) := by
  let a : Fin (2*r+1) := ⟨r,by omega⟩
  let R := ({0} : Set K)ᶜ
  have : Infinite R := (Set.finite_singleton _).infinite_compl.to_subtype
  let e := Infinite.natEmbedding R
  let z (i : Fin (2*r+1)) : K := (e i).1
  let M := Matrix.vandermonde z
  have hM : M⁻¹ * M = 1 := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr
      (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)))

  let v (i : Fin (2*r+1)) (x : X) := M⁻¹ a i * (z i ^ (r + f x))
  have hp (i) : L.Pure (v i) := by
    have hz : z i ≠ 0 := (e i).2
    simp only [v, zpow_add₀ hz]
    exact (L.pure_const _).mul ((L.pure_const _).mul (hf.1 _ _ hz))
  have cost := Fits.sum (fun i => pure_fits p (hp i)) hL
  have hv : (∑ i, v i) = fun x => if f x = 0 then 1 else 0 := by
    ext x
    have hr := abs_le.mp (hf.2 x)
    let b : Fin (2*r+1) := ⟨(r + f x).toNat, by omega⟩
    have hb : (b.val : ℤ) = r + f x := by simp [b]; omega
    rw [Finset.sum_apply]
    simp only [v, ← hb, zpow_natCast]
    change (M⁻¹ * M) a b = _
    rw [hM, Matrix.one_apply]
    congr 1
    rw [Fin.ext_iff]
    change (r = b.val) = _
    exact propext (by omega)
  rw [hv, zero_add] at cost
  unfold PriceBound
  convert cost using 3
  congr

end Tally
/- ## The test -/

variable {A B J : Type}
abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)
abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))

lemma zero_variance {k : ℕ} [Fintype I] {g : Fin k → I → ℤ} {f : Fin k → ℤ}
    (h : (∑ d, ((∑ i, (g d i ^ 2 - f d ^ 2)) - 2*f d * ∑ i, (g d i - f d))) = 0) :
    ∀ d i, g d i = f d := by
  have : ∑ d, ∑ i, (g d i - f d)^2 = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  intro d i
  simpa [sub_eq_zero] using
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (this d (Finset.mem_univ _)) i (Finset.mem_univ _)

variable [Fintype A] [Fintype B]

section
variable (o : A) {k : ℕ} (v : J ↪ (Fin k → ℤ))

def test (x : Table A B J) : Prop :=
  let r i d := v (x.1 i) d
  let g j d := v (x.2.1 j) d
  let u i d := v (x.2.2 i) d
  (∀ d, (∑ j, (g j d - r o d)) - (∑ i, (u i d - u o d)) = 0) ∧
  (∑ d, ((∑ j, (g j d ^ 2 - r o d ^ 2)) -
      ∑ i, (2 * r i d * u i d - 2 * r o d * u o d))) = 0 ∧
  (∑ d, ∑ i, (u i d ^ 2 - u o d ^ 2)) = 0

lemma check (r : J) (g : B → J) (u : A → J) :
    test o v ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i' := by
  constructor
  · rintro ⟨hl, hm, hu⟩
    dsimp at hl hm hu
    simp only [sub_eq_zero] at hl
    have hg : ∀ d j, v (g j) d = v r d := by
      apply zero_variance
      simp_rw [hl, Finset.mul_sum, mul_sub]
      exact hm
    have he : ∀ d i, v (u i) d = v (u o) d := by
      apply zero_variance
      simpa [← hl,hg] using hu -- simp target also
    exact ⟨fun j => v.injective (funext fun d => hg d j),
      fun i l => v.injective <| funext fun d => (he d i).trans (he d l).symm⟩
  · rintro ⟨g0,u0⟩
    have h : u = fun _ => u o := funext fun _ => u0 _ _
    rw [h]
    simp [test,g0]

-- Width cost for an equation
omit [Fintype A] [Fintype B] in
lemma priced [Infinite K] [Finite X] {L : Layout S X}
    {s : Finset S} (hL : L.supp ⊆ s) (p : Price K S) (C h : ℕ) {f : X → ℤ}
    (hf : Tally L f (C * 2^h)) :
    PriceBound p L (fun x => f x = 0)
      (wid p s * (Real.logb 2 (2*C+1) + h)) := by
  apply (hf.badge hL p).mono
  apply mul_le_mul_of_nonneg_left _ (wid_nonneg ..)
  rw [bits_eq,Fintype.card_fin]
  push_cast
  have e : (h:ℝ) = Real.logb 2 (2^h) := by
    rw [Real.logb_pow,Real.logb_self_eq_one,mul_one]; norm_num
  rw [e,← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]

lemma account [Finite J] [Infinite K] (a : A → S) (b : B → S)
    (p : Price K S) (h : ℕ) (hv : ∀ j d, |v j d| ≤ 2 ^ h) :
    let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
    PriceBound p (sites a b J) (test o v)
      (p.width (Sum.elim a b) * ((k+2)*Real.logb 2 (2*C+1) + (k+4)*h)) := by
  intro C
  let s := Finset.univ.image (Sum.elim a b)
  let L := sites a b J
  have ha : (Layout.shared a J).supp ⊆ s :=
    legs_supp fun i => Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
  have hb : (Layout.shared b J).supp ⊆ s :=
    legs_supp fun i => Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
  have hL : L.supp ⊆ s := (Layout.supp_prod ..).trans (Set.union_subset ha
    ((Layout.supp_prod ..).trans (Set.union_subset hb ha)))
  rw [width_value p (s := s) (by simp [s])]
  let l := Real.logb 2 (2*C+1)
  let w := wid p s
  have cost : w * ((k+2)*l + (k+4)*h) =
      (Fintype.card (Fin k) : ℝ) * (w * (l+h)) +
      (w * (l + ((h+h : ℕ):ℝ)) + w * (l + ((h+h : ℕ):ℝ))) := by
    rw [Fintype.card_fin,Nat.cast_add]
    ring
  rw [cost]
  have r (i : A) : L.At (a i) (fun x => x.1 i) := fun _ _ e => e.1 i rfl
  have g (i : B) : L.At (b i) (fun x => x.2.1 i) := fun _ _ e => e.2.1 i rfl
  have u (i : A) : L.At (a i) (fun x => x.2.2 i) := fun _ _ e => e.2.2 i rfl
  have lin {s f} (d) (e : L.At s f) : Tally L (fun x => v (f x) d) (2^h) :=
    .site (e.then_apply (fun j => v j d)) (by push_cast; exact fun _ => hv ..)
  have quad {s f} (d) (e : L.At s f) : Tally L (fun x => v (f x) d ^ 2) (2^(h+h)) :=
    .site (e.then_apply (fun j => v j d ^ 2)) (fun x => by
      push_cast
      rw [pow_add, sq, abs_mul]
      gcongr <;> exact hv ..)
  have cross (i d) : Tally L (fun x => 2 * v (x.1 i) d * v (x.2.2 i) d) (2 * 2^(h+h)) :=
    .site (a := a i) (fun x y e => congrArg₂ (fun j l => 2 * v j d * v l d)
      (r i x y e) (u i x y e)) (fun x => by
      push_cast
      rw [mul_assoc, abs_mul, abs_mul, pow_add, abs_of_pos (by norm_num : (0:ℤ)<2)]
      gcongr <;> exact hv ..)
  unfold test
  refine PriceBound.and (.all fun d => priced hL p C h ?_) (.and
    (priced hL p C (h+h) ?_) (priced hL p C (h+h) ?_))
  · apply ((Tally.sum fun i => (lin d (g i)).sub (lin d (r o))).sub
      (Tally.sum fun i => (lin d (u i)).sub (lin d (u o)))).mono
    unfold C
    ring_nf
    omega
  · apply (Tally.sum fun d => (Tally.sum fun i => (quad d (g i)).sub (quad d (r o))).sub
      (Tally.sum fun i => (cross i d).sub (cross o d))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega
  · apply (Tally.sum fun d => Tally.sum fun i => (quad d (u i)).sub (quad d (u o))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega

end

lemma masks (K : Type) [Field K] [Infinite K]
    (a : A → S) (b : B → S) [Nonempty A] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (J : Type) [Fintype J] [Nonempty J], ∃ P : Table A B J → Prop,
      (∀ r g u, P ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i') ∧
      ∀ p : Price K S, PriceBound p (sites a b J) P
        (p.width (Sum.elim a b) * ((1+ε)*bits J + c)) := by
  obtain ⟨o⟩ := ‹Nonempty A›
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
  let l := Real.logb 2 (2*C+1)
  refine ⟨(k+2)*l + (k+4), fun J _ _ => ?_⟩
  let h := ⌈bits J / k⌉₊
  obtain ⟨e⟩ : Nonempty (J ↪ (Fin k → Fin (2^h))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have hk' : bits J ≤ ((h*k : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
    rw [bits_le_iff,Real.rpow_natCast] at hk'
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, ← pow_mul]
    exact_mod_cast hk'
  let v : J ↪ (Fin k → ℤ) :=
    ⟨fun x d => (e x d).val, fun x y hxy =>
      e.injective <| funext fun d => Fin.ext (Int.ofNat_inj.mp (congrFun hxy d))⟩
  refine ⟨_,check o v, fun p => ?_⟩
  have hv : ∀ j d, |v j d| ≤ 2^h := by
    intro j d
    change |((e j d).val:ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (e j d).isLt.le
  apply (account o v a b p h hv).mono
  apply mul_le_mul_of_nonneg_left _ (p.width_nonneg _)
  change (k+2)*l + _ ≤ _
  calc
    _ ≤ (k+2)*l + (k+4)*(bits J / k + 1) := by
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg J) pos.le)).le
    _ ≤ _ := by
      have hlin : (k+4:ℝ) / k ≤ 1+ε :=
        (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ hε).mp hk])
      simp only [div_eq_mul_inv] at hlin ⊢
      linarith only [mul_le_mul_of_nonneg_right hlin (bits_nonneg J)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Mask

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/CopyLaw.lean -/
section

/- # Copy cost, triangle, and dilations

Corollary 4.1, Lemma 4.3, and the prose on translations/dilations. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def CopyLaw : Prop :=
  ∀ {K S X J A : Type} [Field K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K) (a : A → S),
    (∀ i, Reads L t (a i)) →
    let h := p (Raw.of L (∑ j, t j)).obj
    (∀ {B : Type} [Finite B] (b : B → S),
      p (stamp L t b).obj ≤ h + (p.width (Sum.elim a b) - p.width a) * bits J) ∧
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 < w j → t j ≠ 0) →
      ∑ j, w j = 1 →
      p.width a * (-(∑ j, w j * Real.logb 2 (w j))) +
        ∑ j, w j * p (Raw.of L (t j)).obj ≤ h)

/- Lemma 4.3. -/
def TriangleWidthLaw : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S) (a : Fin 3 → S),
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)

open Filter Topology

/- The limit at infinity. We also record persistence of comparisons
that hold at every placement in the flat. -/
def DilationLaw : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist →
    (∀ (v : E) (x : Obj K E), p (Obj.map (· + v) x) = p x) ∧
    (∀ x : Obj K E, MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)) ∧
    ∃ q : Rates K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, ∀ r : ℝ, 0 < r → p (Obj.map (r • ·) x) / r ≤ q x) ∧
      (∀ x, p x ≤ q x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))) ∧
      (∀ {I : Type} (x y : Obj K I),
        (∀ f : I → E, p (Obj.map f x) ≤ p (Obj.map f y)) →
        ∀ f : I → E, q (Obj.map f x) ≤ q (Obj.map f y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Width.lean -/
section

/- # Normalized Gaussian mean width

Small definition module. Generalizes the existing `OAI.NumberTheory.Transcendence.Tensor.Flat.width`;
cf. also the existing `SpectralBooks.meanWidth` on nonempty configurations in
`OAI/LinearAlgebra/SpectralBooks/Width.lean`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open ProbabilityTheory
open scoped RealInnerProductSpace Classical

/- Gaussian mean width, normalized to return the length on a segment.
Returns zero also on the empty set. -/
noncomputable def W {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Finset E) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Placement.lean -/
section

/- # Sites and distances

Ordinary spectral functionals; prose of §3 and transport / width estimates.
Compare TensorPrice.Labels and also Tensor.Flat. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

def Rates.ρ (p : Rates K S) (x : Obj K S) : ℝ :=
  if x = 0 then 0 else 2 ^ p x

/- Tensor with a list of leg positions, in coordinates. -/
abbrev deployed [Finite I]
    (A : I → Type) [∀ i, Finite (A i)] (t : (∀ i, A i) → K)
    (f : I → S) : Obj K S :=
  (Raw.of (Layout.pi (fun i => Layout.atom (f i) (A i))) t).obj

/- Edges (a j,b j) meet every cut separating two vertices of f. -/
def Spans (f : I → S) (a b : J → S) : Prop :=
  ∀ c : Set S, (∀ j, a j ∈ c ↔ b j ∈ c) → ∀ i i', (f i ∈ c ↔ f i' ∈ c)

/- Restriction content; besides the cost estimates. -/
structure Wiring (K S : Type) [Field K] : Prop where
  tree {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b)
    (X : Type) [Finite X] [Nonempty X] :
    (∏ j, (Raw.edge K (a j) (b j) X).obj).Res (Raw.label K f X).obj

  pair {I : Type} [Finite I] (f : I → S) (i j : I)
    (X : Type) [Finite X] [Nonempty X] :
    (Raw.label K f X).obj.Res (Raw.edge K (f i) (f j) X).obj

  join (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    ((Raw.edge K a b X).obj * (Raw.edge K b c X).obj).Res
      (Raw.edge K a c X).obj

  moveIndex {X Y : Type} [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
    (x a * (Raw.edge K a b Y).obj).Res (x b)

/- Cost laws. -/
structure PlacementRules (p : Rates K S) : Prop where
  d_self (a) : p.d a a = 0
  d_comm (a b) : p.d a b = p.d b a
  d_nonneg (a b) : 0 ≤ p.d a b
  triangle (a b c) : p.d a c ≤ p.d a b + p.d b c
  width_mono {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) : p.width f ≤ p.width g
  label {I : Type} [Finite I] (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K f X).obj = p.width f * bits X
  wire (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X

  width_pair (a b : S) : p.width (cond · a b) = p.d a b
  width_ge {I : Type} [Finite I] (f : I → S) (i j : I) :
    p.d (f i) (f j) ≤ p.width f
  width_le {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j)

  move {I : Type} [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
    (t : (∀ i, A i) → K) (f g : I → S) :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i)

  sum {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f) (t : J → X → K)
    (h : ∑ j, t j ≠ 0) :
    ∃ j, t j ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width f * bits J

  direct {I J X : Type} [Finite I] [Nonempty I] [Fintype J] [Finite X]
    (f : I → S) (L : Layout S X) (supp : L.supp ⊆ Set.range f)
    (t : J → X → K) (read : ∀ i, Reads L t (f i)) :
    SoftEq (p.width f) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

class Placements : Prop where
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p
  wiring (K S : Type) [Field K] : Wiring K S
  collapsed {K S : Type} [Field K] [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0
  rules {K S : Type} [Field K] (p : Rates K S) : PlacementRules p
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (f : S → T) (q : Rates K T),
      q.d = dist ∧ Function.Surjective f ∧
      (∀ a b, p.d a b = dist (f a) (f b)) ∧
      (∀ x, q (Obj.map f x) = p x)

/- Gluing the object descriptions of prices. Compatible values
on all finite subsets are one well-defined price on placed tensors.
Auxiliary, before any cost axioms. -/
def GlueValues : Prop :=
  ∀ {K S : Type} [Field K] (p : (s : Finset S) → Obj K s → ℝ),
    (∀ (s t : Finset S) (h : s ⊆ t) x, p t (Obj.map (Set.inclusion h) x) = p s x) ↔
      (∃! q : Obj K S → ℝ, ∀ (s : Finset S) x, q (Obj.map (Subtype.val : s → S) x) = p s x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Wiring.lean -/
section

/- # Explicit wiring

Spell out the restrictions via equating labels, not just existence. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

/- Restriction with specified tensor of matrix entries. -/
def Wiring.Couples (x y : Raw K S) (k : x.X × y.X → K) : Prop :=
  (x.lay.prod y.lay).Pure k ∧ ∀ o, y.val o = ∑ᶠ i, x.val i * k (i,o)

/- In a component meeting f. -/
def Wiring.Linked (f : I → S) (a b : J → S) (s : S) : Prop :=
  ∀ c : Set S, (∀ i, f i ∈ c) → (∀ j, a j ∈ c ↔ b j ∈ c) → s ∈ c

/- Equate incident labels. For disconnected graphs set unused
components to a fixed symbol. -/
def Wiring.Vertex (f : I → S) (a b : J → S) (d : X)
    (p : (J → X × X) × (I → X)) (s : S) : Prop :=
  ∃ x : X, (¬ Wiring.Linked f a b s → x = d) ∧
    (∀ i, f i = s → p.2 i = x) ∧
    (∀ j, a j = s → (p.1 j).1 = x) ∧
    (∀ j, b j = s → (p.1 j).2 = x)

class ExplicitWiring : Prop where
  tree {K S I J X : Type} [Field K] [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Wiring.Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X))
      (Raw.label K f X)
      (fun p => if ∀ s, Wiring.Vertex f a b d p s then 1 else 0)
  contract {K S X Y : Type} [Field K] [Finite X] [Finite Y]
    (L : Layout S X) (t : X × Y → K) (a b : S) :
    let x s := Raw.of (L.prod (Layout.atom s Y)) t
    Wiring.Couples ((x a).prod (Raw.edge K a b Y)) (x b)
      (fun p =>
        let i : X × Y := p.1.1
        let w : Y × Y := p.1.2
        let o : X × Y := p.2
        if (i.1, i.2, w.2) = (o.1, w.1, o.2) then 1 else 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Restriction.lean -/
section

/- # Restrictions by wiring

Compare WireGeometry.Crossing, TensorPrice.relay,
OAI/LinearAlgebra/SpectralBooks/RawPriceTransport. Here we prove
also the explicit statements about the local maps equating labels,
and producing diagonals this way from a tree (even allowing non-trees). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

namespace Wiring

lemma Couples.res {x y : Raw K S} {k : x.X × y.X → K}
    (h : Couples x y k) : x.obj.Res y.obj := by
  rw [Obj.res_obj]
  exact ⟨k,h⟩

private lemma pure_all [Finite X] (L : Layout S X) (p : X → S → Prop)
    (h : ∀ s x y, L.rel s x y → p x s → p y s) :
    L.Pure (fun x => if ∀ s, p x s then (1:K) else 0) := by
  let D := {x // ¬ (∀ s, p x s)}
  let := Fintype.ofFinite D
  choose f hf using fun i : D => not_forall.mp i.property
  have hp : L.Pure (fun x => ∏ i : D, if p x (f i) then (1:K) else 0) :=
    Layout.pure_prod fun i _ => Layout.At.pure (s := f i)
      (fun x y e => if_congr ⟨h _ _ _ e, h _ _ _ (L.symm e)⟩ rfl rfl)

  refine hp.congr ?_
  intro x
  rw [Finset.prod_boole]
  split_ifs with g u u
  · rfl
  · exact (hf ⟨x,u⟩ (g _ (Finset.mem_univ _))).elim
  · exact (g (fun _ _ => u _)).elim
  · rfl

private lemma couple_tree [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X)) (Raw.label K f X)
      (fun p => if ∀ s, Vertex f a b d p s then 1 else 0) := by
  refine ⟨pure_all _ _ ?_, ?_⟩
  · rintro s p q e ⟨x,l,w,u,v⟩
    exact ⟨x,l,fun i hi => by subst s; exact (e.2 i rfl).symm.trans (w i rfl),
      fun j hj => by subst s; exact ((e.1 j).1 rfl).symm.trans (u j rfl),
      fun j hj => by subst s; exact ((e.1 j).2 rfl).symm.trans (v j rfl)⟩
  intro (o : I → X)
  change (shared I X K) o =
    ∑ᶠ e : J → X × X, (∏ j, wire X K (e j)) *
      if ∀ s, Vertex f a b d (e,o) s then 1 else 0

  obtain ⟨r,hr⟩ : ∃ r : X, (∀ i j, o i = o j) → ∀ i, o i = r := by
    cases isEmpty_or_nonempty I
    · exact ⟨d,fun _ i => isEmptyElim i⟩
    · exact ⟨o Classical.ofNonempty, fun g i => g _ _⟩
  let v s := if Linked f a b s then r else d
  let g (j : J) := (v (a j), v (b j))
  have iff (e : J → X × X) :
      ((∀ j, (e j).1 = (e j).2) ∧ (∀ s, Vertex f a b d (e,o) s)) ↔
      (∀ i j, o i = o j) ∧ e = g := by
    constructor
    · rintro ⟨E,V⟩
      choose u L o' a' b' using V
      have A (j) : (e j).1 = u (a j) := a' _ _ rfl
      have B (j) : (e j).2 = u (b j) := b' _ _ rfl
      have O (i) : o i = u (f i) := o' _ _ rfl
      have eq (j) : u (a j) = u (b j) := by rw [← A,← B,E]
      have iso (x : X) (j) :
          a j ∈ {s | u s = x} ↔ b j ∈ {s | u s = x} := by simp only [Set.mem_ofPred_eq,eq]
      have R (i j) : o i = o j := (O i).trans ((h _ (iso (o j)) i j).mpr (O j).symm)

      have uq (s) : u s = v s := by
        unfold v
        split_ifs with l
        · exact l _ (fun i => (O i).symm.trans (hr R i)) (iso r)
        exact L s l
      exact ⟨R,funext fun j => Prod.ext ((A j).trans (uq _)) ((B j).trans (uq _))⟩
    · rintro ⟨R,rfl⟩
      refine ⟨fun j => if_congr ?_ rfl rfl, fun s =>
        ⟨v s,fun h => ite_eq_right h,?_,fun _ h => congrArg v h,fun _ h => congrArg v h⟩⟩
      · exact ⟨fun ha c i k => (k j).mp (ha c i k),fun hb c i k => (k j).mpr (hb c i k)⟩
      · rintro i rfl
        exact (hr R i).trans (ite_eq_left (show Linked f a b (f i) from fun _ hf _ => hf i)).symm
  let := Fintype.ofFinite X
  simp only [finsum_eq_sum_of_fintype, wire, Finset.prod_boole, Finset.mem_univ,
    forall_const, ite_mul, one_mul, zero_mul, ← ite_and, iff]
  simp [shared, and_comm (a := ∀ i j, o i = o j), ite_and]

end Wiring

theorem explicitWiring : ExplicitWiring where
  tree := Wiring.couple_tree
  contract {K S X Y} _ _ _ L t a b := by
    refine ⟨Layout.pure_eq (M := L.prod (.wire a b Y)) ?_ ?_, ?_⟩
    · exact fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩
    · exact fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩

    rintro ⟨x,y⟩
    change t (x,y) = ∑ᶠ p : (X × Y) × (Y × Y),
      t p.1 * wire Y K p.2 *
        if (p.1.1,p.1.2,p.2.2) = (x,p.2.1,y) then 1 else 0
    rw [finsum_eq_single _ ((x,y),(y,y))]
    · simp [wire]
    · rintro ⟨⟨_,_⟩,u,v⟩ h
      simp only [Prod.mk.injEq, wire]
      split_ifs with e g
      · obtain ⟨rfl,rfl,rfl⟩ := g
        subst_vars; contradiction
      all_goals simp

lemma wiring : Wiring K S := by
  let := explicitWiring
  have move {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (t : X × Y → K) (a b : S) :
      let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
      (x a * (Raw.edge K a b Y).obj).Res (x b) := by
    simpa only [Raw.prod_obj] using (ExplicitWiring.contract L t a b).res
  refine ⟨?_,?_,fun a b c X _ _ => move (.atom a X) (wire X K) b c,@move⟩
  · intros I J _ _ f a b h X _ _
    rw [← Raw.pi_obj]
    exact (ExplicitWiring.tree f a b h (Classical.ofNonempty : X)).res
  · intros I _ f i j X _ _
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨b,rfl⟩
    cases b
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Patch.lean -/
section

/- # Width on a convex Euclidean patch -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/- In any ordinary system, on an isometrically embedded convex region,
width equals normalized Gaussian width. -/
def FlatLaw : Prop :=
  ∀ {K S E : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
    (p : Rates K S)
    (C : Set E), Convex ℝ C →
    ∀ (f : C → S), (∀ x y, p.d (f x) (f y) = dist x y) →
    ∀ {I : Type} [Fintype I] (g : I → C),
      p.width (f ∘ g) = W (Finset.univ.image (fun i => (g i : E)))

class Patch : Prop where
  width {K E I : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] [Fintype I]
    (p : Price K E) (h : p.d = dist) (g : I → E) :
    p.width g = W (Finset.univ.image g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Modular.lean -/
section

/- # Modular spectral points

Compare singleton tensors using the asymptotic preorder. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

/- Preorder. For finite nonempty S. -/
def BelowMod (x y : Obj K S) : Prop := AsymptoticOrder {x} {y}

def Point.Modular (φ : Point K S) : Prop :=
  ∀ x y : Obj K S, BelowMod x y → φ x ≤ φ y

/- Scaled functional on finite sites, in the modular sense. -/
def ModScale (p : Obj K S → ℝ) : Prop :=
  (∀ x, p x = 0) ∨
  ∃ φ : Point K S, φ.Modular ∧ ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * Real.logb 2 (φ x)

/- Rates are modular if every finite subsystem is. -/
def IsModRates (p : Obj K S → ℝ) : Prop :=
  ∀ s : Finset S, ModScale (fun x => p (Obj.map (Subtype.val : s → S) x))

/- Common spectral comparison. Also records compatibility
of the preorder, rational-to-K comparison and extension,
and system identification. -/
class ModularLaws : Prop where
  order (K S : Type) [Field K] [Finite S] [Nonempty S]
    [CommSemiring (TensorClass K S)] (_ : TensorClassOps K S) :
    ∃ r : TensorClass K S → TensorClass K S → Prop,
      (∀ x y : Obj K S, r (tensorClass x) (tensorClass y) ↔ BelowMod x y) ∧
      (∀ x, r x x) ∧
      (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y z, r x y → r (x+z) (y+z)) ∧
      (∀ x y z, r x y → r (x*z) (y*z)) ∧
      (Nontrivial S → ∀ m n : ℕ, r m n ↔ m ≤ n)
  res {K S : Type} [Field K] [Finite S] [Nonempty S]
    {x y : Obj K S} : y.Res x → BelowMod x y
  map {K S T : Type} [Field K] [Finite S] [Nonempty S] [Finite T]
    (f : S → T) (x y : Obj K S) :
    (BelowMod x y → BelowMod (Obj.map f x) (Obj.map f y)) ∧
    (Function.Injective f → BelowMod (Obj.map f x) (Obj.map f y) → BelowMod x y)

  comparison {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) :
    BelowMod x y ↔ ∀ φ : Point K S, φ.Modular → φ x ≤ φ y

  reflect {K F S : Type} [Field K] [Field F] [Finite S] [Nonempty S]
    (σ : K →+* F) (x y : Obj K S) :
    BelowMod (Obj.base σ x) (Obj.base σ y) → BelowMod x y

  extend {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (φ : Point K S) (_ : φ.Modular) :
    ∃ ψ : Point F S, ψ.Modular ∧ ∀ x, ψ (Obj.base σ x) = φ x

  closed (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    IsClosed {φ : Point K S | φ.Modular}

  normalized {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) :
    φ.Modular ↔ ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  system {K S : Type} [Field K] (p : Obj K S → ℝ) :
    IsPrice p ↔ IsModRates p
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    IsPrice p ↔ ModScale p

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Dilation.lean -/
section

/- # Sizes and dilation -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/- Scale and normalization. -/
class ScalingLaws : Prop where
  nonneg {K S : Type} [Field K] (p : Rates K S) (x) : 0 ≤ p x
  zero {K S : Type} [Field K] (p : Rates K S) : p 0 = 0
  mul {K S : Type} [Field K] (p : Rates K S) (x y : Obj K S)
    (_ : x ≠ 0) (_ : y ≠ 0) : p (x*y) = p x + p y
  res {K S : Type} [Field K] (p : Rates K S) (x y : Obj K S)
    (_ : x.Res y) : p y ≤ p x
  pure {K S X : Type} [Field K] (p : Rates K S) [Finite X]
    (L : Layout S X) (t : X → K) (_ : L.Pure t) :
    p (Raw.of L t).obj = 0

  scale {K S : Type} [Field K] [Finite S] [Nonempty S]
    (φ : Point K S) (a : ℝ) (_ : 0 ≤ a) :
    ∃ p : Rates K S, (∀ x, p x = a * Real.logb 2 (φ x)) ∧ p.width id = a ∧
      (φ.Modular → IsModRates p)
  normalize {K S I : Type} [Field K] [Finite I] [Nonempty I]
    (p : Rates K S) (f : I → S) :
    (p.width f = 0 ∧ ∀ x, p (Obj.map f x) = 0) ∨
    (0 < p.width f ∧ ∃ φ : Point K I,
      (∀ x, p (Obj.map f x) = p.width f * Real.logb 2 (φ x)) ∧
      (IsModRates p → φ.Modular))

open Filter Topology

structure Grow {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E) : Prop where
  translate (v : E) (x : Obj K E) : p (Obj.map (· + v) x) = p x
  mono (x : Obj K E) :
    MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)
  limit :
    ∃ q : Rates K E,
      q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, p x ≤ q x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))) ∧
      (∀ x (r : ℝ), 0 < r → p (Obj.map (r • ·) x) / r ≤ q x) ∧
      (∀ {I : Type} (x y : Obj K I),
        (∀ f : I → E, p (Obj.map f x) ≤ p (Obj.map f y)) →
        ∀ f : I → E, q (Obj.map f x) ≤ q (Obj.map f y)) ∧
      (IsModRates p → IsModRates q)

def FlatDilation : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist → Grow p

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

end

end
