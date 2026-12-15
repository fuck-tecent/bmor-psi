import Mathlib

/-
Adapted from OpenAI/math, revision d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Licensed under the Apache License, Version 2.0.
Changes for 4.36 include bundled imports and explicit proofs or instances.
-/

/- OAI/NumberTheory/Transcendence/AffineSol.lean -/
noncomputable section

/-!
# Affine points for varying embeddings

A point of Spec(A) in L above a fixed base map ι:R → L. It is helpful to
keep ι separate instead of making L an R-algebra when multiple embeddings
are in play. The topology, whenever L has one, is pointwise convergence.
-/


namespace OAI.NumberTheory.Transcendence

variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]

structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r

namespace Sol

variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

instance : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl

instance : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom

@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r

theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]

theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h

@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl

@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl

/-- Transport along a change of base map; keeps underlying function. -/
def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩

@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl

def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl

@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl

def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩

@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl

def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩

@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl

def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩

@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl

section Topology
open Topology
variable [TopologicalSpace L]

instance : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance

theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

instance [T2Space L] : T2Space (Sol ι A) := isEmbedding.t2Space

theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  continuous_pi_iff.mp isEmbedding.continuous a

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _

end Topology

open TensorProduct

section Tensor

variable [Algebra R S] {σ : S →+* L}

def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight

@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl

noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)

@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a

noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    apply Sol.ext
    intro v
    induction v with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by apply Sol.ext; intro; simp

noncomputable def tensorHomeomorph [TopologicalSpace L] [IsTopologicalRing L] :
    Sol σ (S ⊗[R] A) ≃ₜ Sol (σ.comp (algebraMap R S)) A where
  toEquiv := tensorEquiv
  continuous_toFun := (continuous_iff _).mpr fun _ => continuous_apply _
  continuous_invFun := by
    change Continuous extendTensor
    refine (continuous_iff _).mpr fun v => ?_
    induction v with
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | tmul => simp only [extendTensor_tmul]; exact continuous_const.mul (continuous_apply _)

end Tensor

end Sol
end OAI.NumberTheory.Transcendence

end

/- OAI/NumberTheory/Transcendence/Curves/Cover/Defs.lean -/
noncomputable section

/-!
# Punctured lines and finite covers

We routinely work with restriction and base change; to avoid confusion between
maps on rings and points we use lowercase `a` etc. for ring elements, `p` for points.
-/


namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

/-- Coordinate ring (`Localization.Away`, with a short type name and instances). -/
def R : Type := Localization.Away L.d

instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))

instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)

theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d

instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance

def t : L.R := algebraMap k[X] L.R X

variable {M : Type*} [CommRing M] (ι : k →+* M)

/-- Evaluation at a point where the denominator doesn't vanish. -/
def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩

@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp

variable {ι}

theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f

theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this

theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p

def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset

theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]

/-- Base change by an arbitrary field map. -/
def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩

/-- Puncture at a finite set. -/
def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩

end Line

/-- Finite étale cover (given by its affine coordinate ring) of a punctured line.
We keep the k[X]- and k-actions explicit, for convenience when restricting scalars. -/
structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]

namespace Cover
variable {L : Line k}

instance instCoverRing (A : Cover L) : CommRing A.carrier := A.ring
instance instCoverAlg (A : Cover L) : Algebra L.R A.carrier := A.alg
instance instCoverPoly (A : Cover L) : Algebra k[X] A.carrier := A.poly
instance instCoverBase (A : Cover L) : Algebra k A.carrier := A.base
instance instCoverTowerpoly (A : Cover L) : IsScalarTower k[X] L.R A.carrier := A.towerPoly
instance instCoverTower (A : Cover L) : IsScalarTower k L.R A.carrier := A.tower
instance instCoverFinite (A : Cover L) : Module.Finite L.R A.carrier := A.finite
instance instCoverEtale (A : Cover L) : Algebra.Etale L.R A.carrier := A.etale
instance : CoeSort (Cover L) Type := ⟨carrier⟩

variable (A : Cover L)

instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]

instance : Module.Free L.R A := by infer_instance

def deg : ℕ := Module.finrank L.R A

def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _

def t : A := algebraMap L.R A L.t

theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm

variable {M : Type*} [CommRing M]

abbrev Pt (ι : k →+* M) := Sol ι A

def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t

abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}

def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)

theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)

theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero

theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _

variable {A} {B : Cover L}

/-- Map on points induced by an algebra hom. -/
def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)

@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl

@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]

theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _

/-- Identity cover. -/
def unit (L : Line k) : Cover L where carrier := L.R

def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz

/-- Bundle a finite étale algebra over the coordinate ring; the k- and
polynomial actions are by composition. -/
def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }

variable (A) {ι : k →+* M}

def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cover

end OAI.NumberTheory.Transcendence.Curves

end

/- OAI/NumberTheory/Transcendence/Curves/Cover/IsChange.lean -/
noncomputable section

/-!
# Scalar extension along an explicit ring hom

We give a convenient version of the universal property, as bijectivity
on solutions, with the base map as explicit data instead of an instance.
This makes composing, working with several maps at once (e.g. several
embeddings of number fields), and applying this universal property
particularly easy. We relate to the usual tensor product.
-/


namespace OAI.NumberTheory.Transcendence

open TensorProduct Module

variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]

def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩

structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))

namespace IsChange

variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)

def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)

@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl

@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a

def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom

@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _

@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _

section
include h

theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e

theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this

theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]

end

theorem id (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    IsChange (RingHom.id R) (RingHom.id A) :=
  ⟨fun _ => rfl, fun _ => Function.bijective_id⟩

theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩

theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> apply Sol.ext <;> intro a <;> simp [Sol.pre]

section Vertical

variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}

include h

theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']

theorem of_vertical (hp : IsChange σ p)
    (hp' : ∀ a, p (algebraMap A D a) = algebraMap B E (f a)) : IsChange f p := by
  refine ⟨hp', fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have u := hp.sol_ext (x := x.restrictScalars S) (y := y.restrictScalars S) (DFunLike.congr_fun e)
    exact Sol.ext fun a => by exact DFunLike.congr_fun u a
  · let t := g.comp (algebraMap S B)
    have ec (r : R) : x.toRingHom (algebraMap R D r) = t (σ r) := by
      rw [IsScalarTower.algebraMap_apply R A D, x.commutes', RingHom.comp_apply, h.commutes]; rfl
    let y := hp.lift t x.toRingHom ec
    refine ⟨⟨y, ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    change ∀ b, (y.comp (algebraMap B E)) b = g b
    refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
    · intro s
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hp.lift_algebraMap]
      rfl
    · intro a
      rw [RingHom.comp_apply, ← hp', hp.lift_apply, x.commutes']
      rfl

end Vertical

section Unique

variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')

def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..

@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..

theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp

def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')

@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..

@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl

end Unique

section Tensor
variable [Algebra R S]

theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩

variable (h : IsChange (algebraMap R S) f)

def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h

@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem of_tensorEquiv (e : S ⊗[R] A ≃ₐ[S] B) (he : ∀ a, e (1 ⊗ₜ[R] a) = f a) :
    IsChange (algebraMap R S) f := by
  have : f = e.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
    DFunLike.ext _ _ fun a => (he a).symm
  rw [this]
  exact (ofEquiv e).comp (tensor R S A)

end Tensor

include h in
theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b with
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul

include h in
theorem span_range : Submodule.span S (Set.range f) = ⊤ := by
  rw [eq_top_iff]
  rintro b -
  induction b using h.induction with
  | smul => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

section Basis
variable {ι : Type*}

def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv

@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _

theorem basis_repr (b : Basis ι R A) (a : A) (i : ι) :
    (h.basis b).repr (f a) i = σ (b.repr a i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_repr, LinearEquiv.trans_apply]
  have : h'.tensorEquiv.toLinearEquiv.symm (f a) = 1 ⊗ₜ[R] a := by
    apply h'.tensorEquiv.toLinearEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact ((tensor R S A).compare_apply h' _).symm
  rw [this, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

theorem of_basis (b : Basis ι R A) (c : Basis ι S B)
    (comm : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r)) (hc : ∀ i, f (b i) = c i) :
    IsChange σ f := by
  let := σ.toAlgebra
  let u : S ⊗[R] A →ₐ[S] B :=
    { (tensor R S A).lift (algebraMap S B) f comm with
      commutes' := (tensor R S A).lift_algebraMap _ _ _ }
  have hu (a : A) : u (1 ⊗ₜ[R] a) = f a := (tensor R S A).lift_apply _ _ comm a
  have e : u.toLinearMap = ((b.baseChange S).equiv c (Equiv.refl _)).toLinearMap := by
    refine (b.baseChange S).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, Basis.baseChange_apply]
    exact (hu _).trans (hc _)
  have bij : Function.Bijective u := by
    change Function.Bijective u.toLinearMap
    rw [e]
    exact ((b.baseChange S).equiv c (Equiv.refl _)).bijective
  exact of_tensorEquiv (AlgEquiv.ofBijective u bij) hu

end Basis

include h in
theorem injective [Module.Free R A] (hi : Function.Injective σ) :
    Function.Injective f := by
  let b := Module.Free.chooseBasis R A
  intro x y e
  apply b.repr.injective
  ext i
  apply hi
  rw [← h.basis_repr, ← h.basis_repr, e]

include h in
theorem surjective (hs : Function.Surjective σ) : Function.Surjective f := by
  intro b
  induction b using h.induction with
  | smul s a =>
    obtain ⟨r,rfl⟩ := hs s
    exact ⟨_, h.smul r a⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_, map_add f x y⟩

def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy

end IsChange

end OAI.NumberTheory.Transcendence

end
