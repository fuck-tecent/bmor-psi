import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Log.Prelog
section

/-!
# Pre-log structures

Root API for log differential forms. Multiplicative symbol throughout.
`Prelog A` bundles a commutative monoid mapping to a given ring `A`.
`Prelog.IsLog` says units lift uniquely (no integrality assumptions implicit).
`Prelog.Hom P Q f` is a map over a given ring hom `f`; `.map` is the monoid map.

`PLRing`, `PLRing.Hom` are wrappers also bundling the ring component.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A pre-log structure on a ring. -/
structure Prelog (A : Type u) [CommRing A] where
  M : Type v
  [monoid : CommMonoid M]
  α : M →* A

instance fieldbpi167p0 : OAI.piProjectionType (@Prelog.monoid) := @Prelog.monoid

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

structure Hom (P : Prelog A) (Q : Prelog B) (f : A →+* B) where
  map : P.M →* Q.M
  comm (m : P.M) : Q.α (map m) = f (P.α m)

@[simp] alias projbpi167p1 := Hom.comm

/-- A log structure: every unit has a unique lift. -/
def IsLog (P : Prelog A) : Prop :=
  ∀ u : Aˣ, ∃! m : P.M, P.α m = u

namespace Hom

variable {P : Prelog A} {Q : Prelog B} {R : Prelog C}
variable {f : A →+* B} {g : B →+* C}

lemma ext {φ ψ : Hom P Q f} (h : φ.map = ψ.map) : φ = ψ := by
  cases φ; cases ψ; congr

def id (P : Prelog A) : Hom P P (RingHom.id A) :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

@[simp] lemma id_map (P : Prelog A) : (id P).map = MonoidHom.id _ := rfl

def comp (ψ : Hom Q R g) (φ : Hom P Q f) : Hom P R (g.comp f) :=
  ⟨ψ.map.comp φ.map, by intro; simp⟩

@[simp] lemma comp_map (ψ : Hom Q R g) (φ : Hom P Q f) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

def ofEq (φ : Hom P Q f) {f' : A →+* B} (h : f = f') : Hom P Q f' :=
  ⟨φ.map, h ▸ φ.comm⟩

@[simp] lemma ofEq_map (φ : Hom P Q f) {f' : A →+* B} (h : f = f') :
    (φ.ofEq h).map = φ.map := rfl

/-- Constructor of a pre-log hom from an underlying function into a submonoid prelog. -/
def ofInj (i : P.M → Q.M) (comm : ∀ m, Q.α (i m) = f (P.α m))
    (inj : Function.Injective Q.α) : Hom P Q f where
  map := {
    toFun := i
    map_one' := inj (by simp [comm])
    map_mul' := fun x y => inj (by simp [comm]) }
  comm := comm

@[simp] lemma ofInj_map_apply (i : P.M → Q.M) (comm inj) (x : P.M) :
    (ofInj (f := f) i comm inj).map x = i x := rfl

lemma ext_of_inj (inj : Function.Injective Q.α) (φ ψ : Hom P Q f) : φ = ψ :=
  Hom.ext (MonoidHom.ext fun x => inj (by simp))

end Hom

namespace IsLog

variable {P : Prelog A} (h : P.IsLog)

include h in
lemma inj {x y : P.M} (hx : IsUnit (P.α x)) (e : P.α x = P.α y) : x = y :=
  (h hx.unit).unique hx.unit_spec.symm (e.symm.trans hx.unit_spec.symm)

/-- Unique lift of units. -/
def unit : Aˣ →* P.M where
  toFun u := (h u).exists.choose
  map_one' := (h 1).unique (h 1).exists.choose_spec (map_one _)
  map_mul' u v := (h (u*v)).unique (h (u*v)).exists.choose_spec (by
    rw [map_mul, (h u).exists.choose_spec, (h v).exists.choose_spec]; rfl)

@[simp] lemma α_unit (u : Aˣ) : P.α (h.unit u) = u := (h u).exists.choose_spec

lemma eq_unit {x : P.M} {u : Aˣ} (e : P.α x = u) : x = h.unit u :=
  (h u).unique e (h.α_unit u)

@[simp] lemma unit_of (x : P.M) (hx : IsUnit (P.α x)) : h.unit hx.unit = x :=
  (h.eq_unit hx.unit_spec.symm).symm

include h in
lemma isUnit_iff {x : P.M} : IsUnit (P.α x) ↔ IsUnit x :=
  ⟨fun hx => (h.unit_of x hx) ▸ (Group.isUnit hx.unit).map h.unit, fun hx => hx.map _⟩

end IsLog

lemma Hom.map_unit {P : Prelog A} {Q : Prelog B} {f : A →+* B}
    (φ : Hom P Q f) (hp : P.IsLog) (hq : Q.IsLog) (u : Aˣ) :
    φ.map (hp.unit u) = hq.unit (Units.map f u) :=
  hq.eq_unit (by simp)

variable (A) in
/-- Initial pre-log structure. -/
abbrev triv : Prelog A where
  M := Unit
  α := 1

def trivHom (Q : Prelog B) (f : A →+* B) : Hom (triv A) Q f :=
  ⟨1, fun _ => by simp [triv]⟩

lemma from_triv {Q : Prelog B} {f : A →+* B} (φ : Hom (triv A) Q f)
    (x : (triv A).M) : φ.map x = 1 := map_one _

instance {Q : Prelog B} {f : A →+* B} : Subsingleton (Hom (triv A) Q f) :=
  ⟨fun _ _ => Hom.ext (MonoidHom.ext fun _ => by rw [from_triv, from_triv])⟩

variable (A) in
/-- Units log structure. -/
abbrev units : Prelog A where
  M := Aˣ
  α := Units.coeHom A

@[simp] lemma units_α (u : Aˣ) : (units A).α u = u := rfl

variable (A) in
lemma units_isLog : (units A).IsLog :=
  fun u => ⟨u, rfl, fun _ h => Units.ext h⟩

def unitsHom {Q : Prelog B} (h : Q.IsLog) (f : A →+* B) : Hom (units A) Q f :=
  ⟨h.unit.comp (Units.map f), fun _ => h.α_unit _⟩

def unitsMap (f : A →+* B) : Hom (units A) (units B) f :=
  ⟨Units.map f, fun _ => rfl⟩

abbrev submonoid (S : Submonoid A) : Prelog A where
  M := S
  α := S.subtype

@[simp] lemma submonoid_α {S : Submonoid A} (x : S) : (submonoid S).α x = x := rfl

lemma submonoid_isLog {S : Submonoid A} (h : ∀ u : Aˣ, (u : A) ∈ S) :
    (submonoid S).IsLog :=
  fun u => ⟨⟨u, h u⟩, rfl, fun _ h' => Subtype.ext h'⟩

/-- Change rings (without logifying). -/
abbrev push (P : Prelog A) (f : A →+* B) : Prelog B where
  M := P.M
  α := (f : A →* B).comp P.α

lemma push_α (P : Prelog A) (f : A →+* B) (m : P.M) :
    (P.push f).α m = f (P.α m) := rfl

def pushHom (P : Prelog A) (f : A →+* B) : Hom P (P.push f) f :=
  ⟨MonoidHom.id _, fun _ => rfl⟩

@[simp] lemma pushHom_map (P : Prelog A) (f : A →+* B) :
    (pushHom P f).map = MonoidHom.id _ := rfl

def Hom.push {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    Hom (P.push f) Q (RingHom.id B) :=
  ⟨φ.map, φ.comm⟩

@[simp] lemma Hom.push_map {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    φ.push.map = φ.map := rfl

end Prelog

/-- A pre-log ring. -/
structure PLRing where
  A : Type u
  [ring : CommRing A]
  log : Prelog.{u,v} A

instance fieldbpi167p2 : OAI.piProjectionType (@PLRing.ring) := @PLRing.ring

abbrev PLRing.M (P : PLRing) := P.log.M
abbrev PLRing.α (P : PLRing) := P.log.α

abbrev Prelog.bundle {A : Type*} [CommRing A] (P : Prelog A) : PLRing where
  A := A
  log := P

structure PLRing.Hom (P Q : PLRing) where
  ring : P.A →+* Q.A
  log : Prelog.Hom P.log Q.log ring

namespace PLRing.Hom

variable {P : PLRing} {Q : PLRing} {R : PLRing}

abbrev map (φ : P.Hom Q) : P.M →* Q.M := φ.log.map

lemma comm (φ : P.Hom Q) (x : P.M) : Q.α (φ.map x) = φ.ring (P.α x) := φ.log.comm x

lemma ext {φ ψ : P.Hom Q} (h : φ.ring = ψ.ring) (h' : φ.map = ψ.map) : φ = ψ := by
  cases φ; cases ψ; cases h; cases Prelog.Hom.ext h'; rfl

def id (P : PLRing) : P.Hom P :=
  ⟨RingHom.id _, Prelog.Hom.id _⟩

def comp (ψ : Q.Hom R) (φ : P.Hom Q) : P.Hom R :=
  ⟨ψ.ring.comp φ.ring, ψ.log.comp φ.log⟩

@[simp] lemma id_ring (P : PLRing) : (id P).ring = RingHom.id _ := rfl
@[simp] lemma id_map (P : PLRing) : (id P).map = MonoidHom.id _ := rfl

@[simp] lemma comp_ring (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).ring = ψ.ring.comp φ.ring := rfl

@[simp] lemma comp_map (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).map = ψ.map.comp φ.map := rfl

@[simp] lemma comp_id (φ : P.Hom Q) : φ.comp (id P) = φ := rfl
@[simp] lemma id_comp (φ : P.Hom Q) : (id Q).comp φ = φ := rfl

lemma comp_assoc {S : PLRing} (τ : R.Hom S) (ψ : Q.Hom R) (φ : P.Hom Q) :
    (τ.comp ψ).comp φ = τ.comp (ψ.comp φ) := rfl

end PLRing.Hom

abbrev Prelog.Hom.bundle {A B : Type*} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {f : A →+* B} (φ : P.Hom Q f) :
    PLRing.Hom P.bundle Q.bundle := ⟨f, φ⟩

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.Diff
section

/-!
# Presentations for modules of differential forms

`Diff P`, for `P : Prelog A`, specifies what sort of differential forms
we are considering. In addition to the standard Kähler and log relations,
it can require:

* vanishing of d on specified scalars, and dlog on specified monoid elements;
* specified chain rules in finitely many variables (admitting symmetric
  second derivatives).

These suffice for relative, analytic, and PD situations, retaining
a simple generators-and-relations description and enabling one construction
of the de Rham complex. The presentation need not be saturated.

`D.Omega` is the actual `A`-module. Its universal property, in semilinear form,
is `IsDeriv.lift` and `omega_ext`.
Functoriality: `D.Allows E φ` is the condition that a pre-log ring map
`φ` respects the relations (in the resulting module); it gives `.omegaMap`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

section

variable {A : Type*} [CommRing A]

/-- Extra relations for a theory of differential forms. -/

structure Diff (P : Prelog A) where
  const : A → Prop
  logConst : P.M → Prop
  /-- Impose `d u = ∑ du i • d (x i)`. -/
  chain (n : ℕ) (u : A) (x du : Fin n → A) : Prop
  dd {n u x du} : chain n u x du →
    ∃ h : Fin n → Fin n → A, (∀ i j, h i j = h j i) ∧ ∀ i, chain n (du i) x (h i)

end

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

structure IsDeriv (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  log_mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x
  const {x} : D.const x → δ x = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/- Module presentation -/
variable (P) in
private abbrev Free := A ⊕ P.M →₀ A

private def X (x : A) : Free P := Finsupp.single (.inl x) 1
private def L (x : P.M) : Free P := Finsupp.single (.inr x) 1

private inductive Rel : Free P → Free P → Prop
  | add (x y) : Rel (X (x+y)) (X x + X y)
  | mul (x y) : Rel (X (x*y)) (x • X y + y • X x)
  | log_mul (x y) : Rel (L (x*y)) (L x + L y)
  | alpha (x) : Rel (X (P.α x)) (P.α x • L x)
  | const {x} (h : D.const x) : Rel (X x) 0
  | logConst {x} (h : D.logConst x) : Rel (L x) 0
  | chain {n u x du} (h : D.chain n u x du) : Rel (X u) (∑ i, du i • X (x i))

private def submodule : Submodule A (Free P) :=
  Submodule.span A {z | ∃ x y, D.Rel x y ∧ z = x - y}

private lemma criterion (g : Free P →ₛₗ[f] N) :
    D.submodule ≤ g.ker ↔ D.IsDeriv f (fun x => g (X x)) (fun x => g (L x)) := by
  simp only [submodule, Submodule.span_le, Set.subset_def, Set.mem_ofPred, forall_exists_index,
    and_imp, SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro h
    have t {x y} (r : D.Rel x y) : g x = g y := by rw [← sub_eq_zero, ← map_sub]; exact h _ _ _ r rfl
    exact {
      add _ _ := by rw [t (.add ..), map_add]
      mul _ _ := by rw [t (.mul ..), map_add, g.map_smulₛₗ, g.map_smulₛₗ]
      log_mul _ _ := by rw [t (.log_mul ..), map_add]
      α _ := by rw [t (.alpha ..), g.map_smulₛₗ]
      const a := (t (.const a)).trans (map_zero _)
      logConst a := (t (.logConst a)).trans (map_zero _)
      chain a := by rw [t (.chain a), map_sum]; simp only [g.map_smulₛₗ]
    }
  · rintro h _ x y r rfl
    rw [map_sub, sub_eq_zero]
    cases r <;> simp only [map_add, g.map_smulₛₗ, map_zero, map_sum]
    · exact h.add _ _
    · exact h.mul _ _
    · exact h.log_mul _ _
    · exact h.α _
    case const a => exact h.const a
    case logConst a => exact h.logConst a
    case chain a => exact h.chain a

/- Packaging trick to have an abstract type and instances in the public interface. -/
structure OmegaPack (A : Type*) [CommRing A] where
  carrier : Type v
  [add : AddCommGroup carrier]
  [smul : Module A carrier]

def omegaPack : OmegaPack A where
  carrier := Free P ⧸ D.submodule

/-- Module of differential forms. -/
def Omega : Type (max u v) := D.omegaPack.carrier

instance : AddCommGroup D.Omega := D.omegaPack.add

instance : Module A D.Omega := D.omegaPack.smul

private def proj : Free P →ₗ[A] D.Omega := D.submodule.mkQ

private lemma proj_isDeriv :
    D.IsDeriv (RingHom.id A) (fun x => D.proj (X x)) (fun x => D.proj (L x)) :=
  (D.criterion D.proj).mp (le_of_eq D.submodule.ker_mkQ.symm)

def dx : A →+ D.Omega :=
  AddMonoidHom.mk' (fun x => D.proj (X x)) D.proj_isDeriv.add

def dlog (x : P.M) : D.Omega := D.proj (L x)

lemma isDeriv : D.IsDeriv (RingHom.id A) D.dx D.dlog := D.proj_isDeriv

variable {D} {δ : A → N} {τ : P.M → N}
private def freeLift (f : A →+* B) (δ : A → N) (τ : P.M → N) : Free P →ₛₗ[f] N :=
  Finsupp.lsum ℕ fun i => {
    toFun := fun a => f a • Sum.elim δ τ i
    map_add' := by intros; rw [map_add, add_smul]
    map_smul' := by intros; rw [smul_eq_mul, map_mul, mul_smul] }

private lemma freeLift_X (x) : freeLift f δ τ (X x) = δ x := by
  rw [freeLift, X, Finsupp.lsum_single]; simp

private lemma freeLift_L (x) : freeLift f δ τ (L x) = τ x := by
  rw [freeLift, L, Finsupp.lsum_single]; simp

def IsDeriv.lift (h : D.IsDeriv f δ τ) : D.Omega →ₛₗ[f] N :=
  D.submodule.liftQ (freeLift f δ τ) <| (D.criterion _).mpr <| by
    simpa only [freeLift_X, freeLift_L]

@[simp] public lemma IsDeriv.lift_dx (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dx x) = δ x :=
  freeLift_X (f := f) (τ := τ) x

@[simp] public lemma IsDeriv.lift_dlog (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dlog x) = τ x :=
  freeLift_L (f := f) (δ := δ) x
section

lemma omega_induction {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x)) (dlog : ∀ x, p (D.dlog x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w := by
  have surj : Function.Surjective D.proj := D.submodule.mkQ_surjective
  obtain ⟨w, rfl⟩ := surj w
  induction w using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using dx 0
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | single i a =>
    rw [← Finsupp.smul_single_one, map_smul]
    apply smul
    cases i
    case inl x => exact dx x
    case inr x => exact dlog x

lemma omega_ext {g g' : D.Omega →ₛₗ[f] N}
    (dx : ∀ x, g (D.dx x) = g' (D.dx x))
    (dlog : ∀ x, g (D.dlog x) = g' (D.dlog x)) : g = g' := by
  refine LinearMap.ext fun w => omega_induction (p := fun w => g w = g' w) w dx dlog ?_ ?_
  · intro _ _ h k; rw [map_add, map_add, h, k]
  · intro _ _ h; rw [g.map_smulₛₗ, g'.map_smulₛₗ, h]

namespace IsDeriv

variable (h : D.IsDeriv f δ τ)

include h

lemma zero : δ 0 = 0 := by simpa using h.add 0 0

lemma one : δ 1 = 0 := by simpa using h.mul 1 1

lemma log_one : τ 1 = 0 := by simpa using h.log_mul 1 1

lemma map {N' : Type*} [AddCommGroup N'] [Module C N'] {g : B →+* C} (l : N →ₛₗ[g] N') :
    D.IsDeriv (g.comp f) (fun x => l (δ x)) (fun x => l (τ x)) where
  add _ _ := by rw [h.add, map_add]
  mul _ _ := by rw [h.mul, map_add, l.map_smulₛₗ, l.map_smulₛₗ]; rfl
  log_mul _ _ := by rw [h.log_mul, map_add]
  α _ := by rw [h.α, l.map_smulₛₗ]; rfl
  const a := by rw [h.const a, map_zero]
  logConst a := by rw [h.logConst a, map_zero]
  chain a := by rw [h.chain a, map_sum]; simp only [l.map_smulₛₗ, RingHom.comp_apply]

end IsDeriv

lemma isDeriv_of_map (l : D.Omega →ₛₗ[f] N)
    (dx : ∀ x, l (D.dx x) = δ x)
    (dlog : ∀ x, l (D.dlog x) = τ x) :
    D.IsDeriv f δ τ := by
  rw [← funext dx, ← funext dlog]
  exact D.isDeriv.map l

variable (D)

@[simp] lemma dx_one : D.dx 1 = 0 := D.isDeriv.one

lemma dx_mul (x y) : D.dx (x*y) = x • D.dx y + y • D.dx x :=
  D.isDeriv.mul ..

lemma dlog_mul (x y) : D.dlog (x*y) = D.dlog x + D.dlog y :=
  D.isDeriv.log_mul ..

@[simp] lemma dlog_one : D.dlog 1 = 0 := D.isDeriv.log_one

lemma dx_α (x) : D.dx (P.α x) = P.α x • D.dlog x := D.isDeriv.α ..

lemma dx_chain {n u x du} (a : D.chain n u x du) :
    D.dx u = ∑ i, du i • D.dx (x i) :=
  D.isDeriv.chain a

lemma dx_const {x} (a : D.const x) : D.dx x = 0 := D.isDeriv.const a

lemma dlog_const {x} (a : D.logConst x) : D.dlog x = 0 := D.isDeriv.logConst a

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

/-- The given hom respects the relations. -/
structure Allows (E : Diff Q) (φ : P.Hom Q f) : Prop where
  const {x} : D.const x → E.dx (f x) = 0
  logConst {x} : D.logConst x → E.dlog (φ.map x) = 0
  chain {n u x du} : D.chain n u x du → E.dx (f u) = ∑ i, f (du i) • E.dx (f (x i))

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

namespace Allows

lemma isDeriv (h : D.Allows E φ) :
    D.IsDeriv f (fun x => E.dx (f x)) (fun x => E.dlog (φ.map x)) where
  add _ _ := by rw [map_add, map_add]
  mul _ _ := by rw [map_mul, dx_mul]
  log_mul _ _ := by rw [map_mul, dlog_mul]
  α _ := by rw [← φ.comm, dx_α]
  const := h.const
  logConst := h.logConst
  chain := h.chain

def omegaMap (h : D.Allows E φ) : D.Omega →ₛₗ[f] E.Omega := h.isDeriv.lift

@[simp] lemma omegaMap_dx (h : D.Allows E φ) (x) :
    h.omegaMap (D.dx x) = E.dx (f x) :=
  h.isDeriv.lift_dx x

@[simp] lemma omegaMap_dlog (h : D.Allows E φ) (x) :
    h.omegaMap (D.dlog x) = E.dlog (φ.map x) :=
  h.isDeriv.lift_dlog x

lemma of_map (l : D.Omega →ₛₗ[f] E.Omega)
    (dx : ∀ x, l (D.dx x) = E.dx (f x))
    (dlog : ∀ x, l (D.dlog x) = E.dlog (φ.map x)) : D.Allows E φ := by
  have d := isDeriv_of_map (δ := fun x => E.dx (f x)) (τ := fun x => E.dlog (φ.map x)) l dx dlog
  exact ⟨d.const, d.logConst, d.chain⟩

lemma of_raw
    (c : ∀ x, D.const x → E.const (f x))
    (l : ∀ x, D.logConst x → E.logConst (φ.map x))
    (ch : ∀ n u x du, D.chain n u x du → E.chain n (f u) (f ∘ x) (f ∘ du)) :
    D.Allows E φ where
  const a := E.dx_const (c _ a)
  logConst a := E.dlog_const (l _ a)
  chain a := E.dx_chain (ch _ _ _ _ a)

lemma id (D : Diff P) : D.Allows D (.id _) where
  const := D.dx_const
  logConst := D.dlog_const
  chain := D.dx_chain

@[simp] lemma omegaMap_id : (id D).omegaMap = LinearMap.id :=
  omega_ext (fun _ => omegaMap_dx ..) (fun _ => omegaMap_dlog ..)

lemma comp (k : E.Allows F ψ) (h : D.Allows E φ) : D.Allows F (ψ.comp φ) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  of_map (k.omegaMap.comp h.omegaMap)
    (by intro; rw [LinearMap.comp_apply, omegaMap_dx, omegaMap_dx]; rfl)
    (by intro; rw [LinearMap.comp_apply, omegaMap_dlog, omegaMap_dlog]; rfl)

lemma omegaMap_comp (k : E.Allows F ψ) (h : D.Allows E φ) (x) :
    (k.comp h).omegaMap x = k.omegaMap (h.omegaMap x) := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  have e : (k.comp h).omegaMap = k.omegaMap.comp h.omegaMap :=
    omega_ext
      (by intro; rw [omegaMap_dx, LinearMap.comp_apply, omegaMap_dx, omegaMap_dx]; rfl)
      (by intro; rw [omegaMap_dlog, LinearMap.comp_apply, omegaMap_dlog, omegaMap_dlog]; rfl)
  rw [e]; rfl

lemma omegaMap_congr (h : D.Allows E φ) {f' : A →+* B} {φ' : P.Hom Q f'}
    (h' : D.Allows E φ') (e : f = f') (e' : φ.map = φ'.map) (x) :
    h.omegaMap x = h'.omegaMap x := by
  cases e; cases Prelog.Hom.ext e'; rfl

end Allows

lemma IsDeriv.comp {N' : Type*} [AddCommGroup N'] [Module C N']
    {δ' : B → N'} {τ' : Q.M → N'} (d : E.IsDeriv g δ' τ') (h : D.Allows E φ) :
    D.IsDeriv (g.comp f) (fun x => δ' (f x)) (fun x => τ' (φ.map x)) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  isDeriv_of_map (d.lift.comp h.omegaMap) (by simp) (by simp)

/-! ## Basic presentations -/

/-- Just constants, no chain rules. -/
def constants (P : Prelog A) (c : A → Prop) (l : P.M → Prop) : Diff P where
  const := c
  logConst := l
  chain _ _ _ _ := False
  dd h := h.elim

lemma allows_constants {c : A → Prop} {l : P.M → Prop}
    (dx : ∀ x, c x → E.dx (f x) = 0)
    (dlog : ∀ x, l x → E.dlog (φ.map x) = 0) :
    (constants P c l).Allows E φ :=
  ⟨dx _, dlog _, False.elim⟩

/-- Absolute pre-log differentials (no extra relations). -/
def abs (P : Prelog A) : Diff P := constants P (fun _ => False) (fun _ => False)

lemma allows_abs (E : Diff Q) (φ : P.Hom Q f) : (abs P).Allows E φ :=
  allows_constants (fun _ => False.elim) (fun _ => False.elim)

/-- Differentials over a base ring. -/
def over (Q : Prelog B) (f : A →+* B) : Diff Q :=
  constants Q (fun y => y ∈ Set.range f) (fun _ => False)

/-- Relative pre-log differentials. -/
def rel (φ : P.Hom Q f) : Diff Q :=
  constants Q (fun y => y ∈ Set.range f) (fun y => y ∈ Set.range φ.map)

@[simp] lemma over_dx (Q : Prelog B) (f : A →+* B) (x) :
    (over Q f).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dx (φ : P.Hom Q f) (x) :
    (rel φ).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dlog (φ : P.Hom Q f) (x) :
    (rel φ).dlog (φ.map x) = 0 :=
  dlog_const _ ⟨x,rfl⟩

lemma allows_over (dx : ∀ x, F.dx (g (f x)) = 0) :
    (over Q f).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (fun _ => False.elim)

lemma allows_rel (dx : ∀ x, F.dx (g (f x)) = 0)
    (dlog : ∀ x, F.dlog (ψ.map (φ.map x)) = 0) :
    (rel φ).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (by rintro _ ⟨x,rfl⟩; exact dlog _)

/-- Combine two sets of relations. -/
def join (D D' : Diff P) : Diff P where
  const x := D.const x ∨ D'.const x
  logConst x := D.logConst x ∨ D'.logConst x
  chain n u x du := D.chain n u x du ∨ D'.chain n u x du
  dd := by
    rintro _ _ _ _ (h|h)
    · obtain ⟨g,e,t⟩ := D.dd h
      exact ⟨g,e,fun i => .inl (t i)⟩
    · obtain ⟨g,e,t⟩ := D'.dd h
      exact ⟨g,e,fun i => .inr (t i)⟩

lemma join_left (D D' : Diff P) : D.Allows (D.join D') (.id _) :=
  .of_raw (fun _ h => .inl h) (fun _ h => .inl h) (fun _ _ _ _ h => .inl h)

lemma join_right (D D' : Diff P) : D'.Allows (D.join D') (.id _) :=
  .of_raw (fun _ h => .inr h) (fun _ h => .inr h) (fun _ _ _ _ h => .inr h)

lemma allows_join {D' : Diff P} (h : D.Allows E φ) (h' : D'.Allows E φ) :
    (D.join D').Allows E φ where
  const a := Or.elim a h.const h'.const
  logConst a := Or.elim a h.logConst h'.logConst
  chain a := Or.elim a h.chain h'.chain

lemma Allows.join {D' : Diff P} {E' : Diff Q} (h : D.Allows E φ) (h' : D'.Allows E' φ) :
    (D.join D').Allows (E.join E') φ :=
  allows_join ((join_left E E').comp h) ((join_right E E').comp h')

end

end Diff

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
section

/-!
# Sheaf pre-log structures

All on concrete sites. `P : PrelogSh A` has `P.stalk p : Prelog (A p)`,
with sheets on the monoids `P.M`. `P.IsLog` is the usual log condition
(checked on stalks; we also prove on sections). Over any ringed geometry
`a : RingSh.Map f A B`, a morphism is `φ : P.Map Q a`; `φ.stalk p`
is the pre-log ring morphism and `φ.map p` the monoid morphism.
`φ.rawMap` works like `RingSh.Map.rawMap`, allowing commutative square statements
without base equality transports.

Use `def`, not abbrev, when defining a `PrelogSh` (compare `RingSh` advice).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v w

structure PrelogSh {X : Site.{u}} (A : RingSh.{u,v} X) where
  stalk (p : X.pt) : Prelog.{v,w} (A p)
  sheets : Sheets (fun p => (stalk p).M)
  hasMul : sheets.HasMul
  good : sheets.Map A.sheets (fun p => (stalk p).α)

instance fieldbpi172p0 : OAI.piProjectionType (@PrelogSh.hasMul) := @PrelogSh.hasMul

namespace PrelogSh

variable {X : Site} {Y : Site} {Z : Site}
variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

variable (P : PrelogSh A)

abbrev M (p : X.pt) := (P.stalk p).M
abbrev α (p : X.pt) := (P.stalk p).α

def IsLog : Prop := ∀ p, (P.stalk p).IsLog

abbrev Fam := X.Fam P.M
abbrev Good {U : X.Obj} := P.sheets.Good (U := U)
abbrev Raw := ∀ p, P.M p

/-- `α` on discontinuous sections. -/
def raw : P.Raw →* A.Raw where
  toFun x p := P.α p (x p)
  map_one' := funext fun p => map_one (P.α p)
  map_mul' _ _ := funext fun p => map_mul (P.α p) _ _

lemma raw_apply (x : P.Raw) (p : X.pt) : P.raw x p = P.α p (x p) := rfl

def Injective : Prop := ∀ p, Function.Injective (P.α p)

lemma Injective.raw {P : PrelogSh A} (h : P.Injective) : Function.Injective P.raw :=
  fun _ _ e => funext fun p => h p (congrFun e p)

/-- Morphism over a ringed geometry. -/

structure Map (Q : PrelogSh B) (a : RingSh.Map f A B) where
  stalk (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) (a p)
  good : (f.pullSheets P.sheets).Map Q.sheets (fun p => (stalk p).map)

variable {P}
variable {Q : PrelogSh B} {R : PrelogSh C}
variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}

namespace Map

lemma ext {φ ψ : P.Map Q a} (h : φ.stalk = ψ.stalk) : φ = ψ := by
  cases φ; cases ψ; congr

variable (ψ : Q.Map R b) (φ : P.Map Q a)

abbrev map (p : Y.pt) := (φ.stalk p).map

lemma comm (p : Y.pt) (m : P.M (f p)) :
    Q.α p (φ.map p m) = a p (P.α (f p) m) :=
  (φ.stalk p).comm m

def rawMap : P.Raw →* Q.Raw where
  toFun x p := φ.map p (x (f p))
  map_one' := funext fun p => map_one (φ.map p)
  map_mul' _ _ := funext fun p => map_mul (φ.map p) _ _

lemma rawMap_apply (x : P.Raw) (p : Y.pt) :
    φ.rawMap x p = φ.map p (x (f p)) := rfl

@[simp] lemma comm_raw (x : P.Raw) :
    Q.raw (φ.rawMap x) = a.rawMap (P.raw x) :=
  funext fun p => φ.comm p _

def stalk' (p : Y.pt) (q : X.pt) (e : f p = q) :
    (P.stalk q).Hom (Q.stalk p) (a.stalk' p q e) := by
  subst q
  exact φ.stalk p

@[simp] lemma stalk'_rfl (p : Y.pt) : φ.stalk' p _ rfl = φ.stalk p := rfl

lemma rawMap_apply' (x : P.Raw) (p : Y.pt) (q : X.pt) (e : f p = q) :
    φ.rawMap x p = (φ.stalk' p q e).map (x q) := by subst q; rfl

lemma stalk'_eq_of_rawMap {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ' : P.Map Q a') (h : ∀ x, φ.rawMap x = φ'.rawMap x)
    (p : Y.pt) (q : X.pt) (e : f p = q) (e' : f' p = q) :
    (φ.stalk' p q e).map = (φ'.stalk' p q e').map := by
  classical
  ext m
  have H := congrFun (h (Function.update 1 q m)) p
  rwa [φ.rawMap_apply' _ _ _ e, φ'.rawMap_apply' _ _ _ e', Function.update_self] at H

lemma ext_raw {φ φ' : P.Map Q a} (h : ∀ x, φ.rawMap x = φ'.rawMap x) : φ = φ' :=
  Map.ext (funext fun p => Prelog.Hom.ext (φ.stalk'_eq_of_rawMap φ' h p _ rfl rfl))

lemma ext_of_inj (h : Q.Injective) (φ φ' : P.Map Q a) : φ = φ' :=
  ext_raw fun _ => h.raw (by rw [comm_raw, comm_raw])

def id (P : PrelogSh A) : P.Map P (RingSh.Map.id A) where
  stalk p := Prelog.Hom.id _
  good := by rw [Geom.pull_id]; exact Sheets.Map.id _

@[simp] lemma id_stalk (p : X.pt) : (id P).stalk p = Prelog.Hom.id _ := rfl

@[simp] lemma id_rawMap : (id P).rawMap = MonoidHom.id _ := rfl

def comp (ψ : Q.Map R b) (φ : P.Map Q a) : P.Map R (b.comp a) where
  stalk p := (ψ.stalk p).comp (φ.stalk (g p))
  good := φ.good.pull_trans ψ.good

lemma comp_stalk (p : Z.pt) :
    (ψ.comp φ).stalk p = (ψ.stalk p).comp (φ.stalk (g p)) := rfl

lemma comp_stalk'_map (p : Z.pt) (q : Y.pt) (r : X.pt)
    (e : g p = q) (e' : f q = r) :
    ((ψ.comp φ).stalk' p r ((congrArg f e).trans e')).map =
      (ψ.stalk' p q e).map.comp (φ.stalk' q r e').map := by
  subst q r; rfl

@[simp] lemma comp_rawMap_apply (x : P.Raw) :
    (ψ.comp φ).rawMap x = ψ.rawMap (φ.rawMap x) := rfl

def castBase {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (h : ∀ s, a'.rawMap s = a.rawMap s) : P.Map Q a' := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  exact φ

@[simp] lemma castBase_rawMap {f' : Geom Y X} (a' : RingSh.Map f' A B) (e : f = f')
    (h : ∀ s, a'.rawMap s = a.rawMap s) :
    (φ.castBase a' e h).rawMap = φ.rawMap := by
  subst f'
  obtain rfl := RingSh.Map.ext_raw h
  rfl

def compAs {g' : Geom Z X} (c : RingSh.Map g' A C) (e : f.comp g = g')
    (h : ∀ s, c.rawMap s = b.rawMap (a.rawMap s)) : P.Map R c :=
  (ψ.comp φ).castBase c e h

@[simp] lemma compAs_rawMap_apply {g' : Geom Z X} (c : RingSh.Map g' A C) (e : f.comp g = g')
    (h : ∀ s, c.rawMap s = b.rawMap (a.rawMap s)) (x : P.Raw) :
    (ψ.compAs φ c e h).rawMap x = ψ.rawMap (φ.rawMap x) := by
  unfold compAs
  erw [castBase_rawMap, comp_rawMap_apply]

def ofInj (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h : ∀ p m, Q.α p (i p m) = a p (P.α (f p) m)) (hinj : Q.Injective) :
    P.Map Q a where
  stalk p := Prelog.Hom.ofInj (i p) (h p) (hinj p)
  good := by
    intro _ _ hg
    exact Q.good.reflect hinj <|
      (a.good (f.pull_map P.good hg)).congr fun p _ => (h p _).symm

@[simp] lemma ofInj_map_apply (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h hinj) (p : Y.pt) (m : P.M (f p)) : (ofInj a i h hinj).map p m = i p m := rfl

end Map

/-- Pullback (without logifying). -/
abbrev push (P : PrelogSh A) (a : RingSh.Map f A B) : PrelogSh B where
  stalk p := (P.stalk (f p)).push (a p)
  sheets := f.pullSheets P.sheets
  hasMul := f.pull_hasMul P.sheets
  good := a.good.comp (f.pull_map P.good)

def pushMap (P : PrelogSh A) (a : RingSh.Map f A B) : P.Map (P.push a) a where
  stalk p := (P.stalk (f p)).pushHom (a p)
  good := Sheets.Map.id _

lemma pushMap_map (p : Y.pt) : (P.pushMap a).map p = MonoidHom.id _ := rfl

def Map.push (φ : P.Map Q a) : (P.push a).Map Q (RingSh.Map.id B) where
  stalk p := (φ.stalk p).push
  good := by rw [Geom.pull_id]; exact φ.good

lemma Map.push_map (φ : P.Map Q a) (p : Y.pt) : φ.push.map p = φ.map p := rfl

abbrev triv (A : RingSh X) : PrelogSh A where
  stalk p := Prelog.triv (A p)
  sheets := Sheets.const X Unit
  hasMul := {
    one := Sheets.global_const X ()
    mul := fun _ _ _ _ _ => Sheets.global_const X () _ }
  good := fun _ _ _ => A.good_one

def trivMap (Q : PrelogSh B) (a : RingSh.Map f A B) : (triv A).Map Q a where
  stalk p := Prelog.trivHom _ (a p)
  good := fun _ _ _ => Q.sheets.good_one _

instance : Subsingleton ((triv A).Map Q a) :=
  ⟨fun _ _ => Map.ext (funext fun _ =>
    Subsingleton.elim (α := Prelog.Hom (Prelog.triv _) _ _) _ _)⟩

section Inj

variable (L : ∀ p, Prelog (A p))
variable (hi : ∀ p, Function.Injective (L p).α)

/-- Every element occurs in a section with regular α. -/
def HasSections : Prop :=
  ∀ (p : X.pt) (m : (L p).M), ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : X.Fam (fun q => (L q).M) U), A.Good (fun q y => (L q).α (s q y)) ∧ s p x = m

variable (hs : HasSections L)

include hi hs in
abbrev ofInj : PrelogSh A where
  stalk := L
  sheets := {
    Good := fun s => A.Good (fun q y => (L q).α (s q y))
    res f _ h := A.sheets.res f h
    locality h := A.sheets.locality h
    exists_good m := hs _ m
    local_eq h h' _ x e := by
      obtain ⟨V, y, i, e, hh⟩ := A.sheets.local_eq h h' x (congrArg _ e)
      exact ⟨V, y, i, e, fun q z => hi q (hh q z)⟩ }
  hasMul := {
    one _ := A.good_one.congr fun p _ => (map_one (L p).α).symm
    mul _ _ _ h h' := (A.good_mul h h').congr fun p _ => (map_mul (L p).α _ _).symm }
  good _ _ h := h

end Inj

section Sub

variable (S : ∀ p, Submonoid (A p))

def IsOpenSub : Prop :=
  ∀ (p : X.pt) (a : A p), a ∈ S p → ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : A.Fam U), A.Good s ∧ s p x = a ∧ ∀ q y, s q y ∈ S q

abbrev submonoid (h : IsOpenSub S) : PrelogSh A :=
  ofInj (fun p => Prelog.submonoid (S p)) (fun _ => Subtype.val_injective) fun p m => by
    obtain ⟨U, x, s, hs, hx, h⟩ := h p _ m.property
    exact ⟨U, x, fun q y => ⟨_, h q y⟩, hs, Subtype.ext hx⟩

lemma submonoid_injective (h) : (submonoid S h).Injective :=
  fun _ => Subtype.val_injective

lemma submonoid_isLog (h) (hu : ∀ p (u : (A p)ˣ), (u : A p) ∈ S p) :
    (submonoid S h).IsLog :=
  fun p => Prelog.submonoid_isLog (hu p)

end Sub

lemma hasSections_units (A : RingSh X) :
    HasSections (fun p => Prelog.units (A p)) := by
  intro p u
  change (A p)ˣ at u
  obtain ⟨U, x, s, hs, hx⟩ := A.sheets.exists_good (u : A p)
  obtain ⟨V, y, i, rfl, t, ht, hy⟩ := A.sheets.exists_good_over x (↑u⁻¹ : A p)
  obtain ⟨W, z, j, rfl, h⟩ := A.sheets.local_eq
    (A.good_mul (hs.res i) ht) A.good_one y
    (by change s _ _ * t p y = 1; rw [hx, hy, Units.mul_inv])
  exact ⟨W, z, fun q w => Units.mkOfMulEqOne _ _ (h q w),
    (hs.res i).res j, Units.ext hx⟩

/-- Units log structure. -/
abbrev units (A : RingSh X) : PrelogSh A :=
  ofInj (fun p => Prelog.units (A p)) (fun _ => Units.val_injective) (hasSections_units A)

lemma units_isLog (A : RingSh X) : (units A).IsLog :=
  fun p => Prelog.units_isLog (A p)

lemma units_injective (A : RingSh X) : (units A).Injective :=
  fun _ => Units.val_injective

def unitsMap (a : RingSh.Map f A B) : (units A).Map (units B) a :=
  Map.ofInj a (fun p => Units.map (a p)) (fun _ _ => rfl) (units_injective B)

lemma unitsMap_map (p : Y.pt) : (unitsMap a).map p = Units.map (a p) := rfl

namespace IsLog

variable (h : P.IsLog)

include h in
lemma good_of_units {U : X.Obj} {s : P.Fam U}
    (hs : A.Good (fun p x => P.α p (s p x)))
    (hu : ∀ p x, IsUnit (P.α p (s p x))) : P.Good s := by
  apply P.sheets.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := P.sheets.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, he⟩ := A.sheets.local_eq (hs.res i) (P.good ht) y
    (congrArg _ e.symm)
  refine ⟨W, z, j ≫ i, X.map_comp .., (ht.res j).congr fun q w => ?_⟩
  rw [X.map_comp]
  exact ((h q).inj (hu q _) (he q w)).symm

lemma good_unit : (units A).sheets.Map P.sheets (fun p => (h p).unit) := by
  intro U s hs
  apply h.good_of_units
  · exact ((units A).good hs).congr fun p _ => ((h p).α_unit _).symm
  · exact fun p _ => (((h p).α_unit _).symm ▸ Units.isUnit _)

lemma raw_unique_of_units (hq : Q.IsLog) (hu : ∀ p m, IsUnit (P.α p m))
    {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ : P.Map Q a) (φ' : P.Map Q a') (he : ∀ s, a.rawMap s = a'.rawMap s)
    (m : P.Raw) : φ.rawMap m = φ'.rawMap m := by
  funext p
  apply (hq p).inj
  · rw [Map.rawMap_apply, Map.comm]; exact (hu _ _).map _
  · change Q.raw _ p = Q.raw _ p
    rw [Map.comm_raw, Map.comm_raw, he]

lemma unique_units (hq : Q.IsLog) (φ φ' : (units A).Map Q a) : φ = φ' :=
  Map.ext_raw (hq.raw_unique_of_units (fun _ _ => Units.isUnit _) φ φ' (fun _ => rfl))

end IsLog

def fromUnits (hq : Q.IsLog) (a : RingSh.Map f A B) : (units A).Map Q a where
  stalk p := Prelog.unitsHom (hq p) (a p)
  good := hq.good_unit.comp (unitsMap a).good

section Sections

variable {D : X.pt → Type*} {d : Sheets D} {E : Y.pt → Type*} {e : Sheets E}

abbrev Over (P : PrelogSh A) (d : Sheets D) := d.Hom P.sheets
abbrev Sec (P : PrelogSh A) := P.sheets.Sec
abbrev Sections (P : PrelogSh A) := P.sheets.Sections

lemma good_pow {U : X.Obj} {s : P.Fam U} (h : P.Good s) (n : ℕ) :
    P.Good (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P.sheets.good_one _
  | succ _ ih => rw [pow_succ]; exact Sheets.Good.mul ih h

instance : Pow (P.Over d) ℕ :=
  ⟨fun s n => ⟨s.app ^ n, fun _ _ h => good_pow (s.map h) n⟩⟩

instance : CommMonoid (P.Over d) :=
  Function.Injective.commMonoid Sheets.Hom.app Sheets.Hom.app_injective
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma pow_app (s : P.Over d) (n : ℕ) : (s ^ n).app = s.app ^ n := rfl

variable (P)

/-- Sections form a pre-log ring. -/
abbrev over (d : Sheets D) : Prelog (A.Over d) where
  M := P.Over d
  α := {
    toFun := fun s => ⟨_, P.good.comp s.map⟩
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (P.α p))
    map_mul' := fun _ _ => Sheets.Hom.ext (funext fun p => funext fun _ => map_mul (P.α p) _ _) }

abbrev sec (U : X.Obj) : Prelog (A.Sec U) := P.over _
abbrev sections : Prelog A.Sections := P.over _

@[simp] lemma over_α_apply (s : P.Over d) (p : X.pt) (x : D p) :
    (P.over d).α s p x = P.α p (s p x) := rfl

def eval (d : Sheets D) (p : X.pt) (x : D p) :
    (P.over d).Hom (P.stalk p) (A.eval d p x) where
  map := {
    toFun := fun s => s p x
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  comm _ := rfl

abbrev germ (U : X.Obj) (p : X.pt) (x : X.ptOver U p) :=
  P.eval (X.chart U) p x

@[simp] lemma eval_map (p : X.pt) (x : D p) (s : P.Over d) :
    (P.eval d p x).map s = s p x := rfl

variable {P}

lemma IsLog.over (h : P.IsLog) (d : Sheets D) : (P.over d).IsLog := by
  intro u
  let t : (units A).Over d := {
    app p x := Units.map (A.eval d p x) u
    map := by exact u.val.map }
  refine ⟨⟨_, h.good_unit.comp t.map⟩,
    Sheets.Hom.ext (funext fun p => funext fun x => (h p).α_unit (t p x)), ?_⟩
  intro m hm
  refine Sheets.Hom.ext (funext fun p => funext fun x => (h p).eq_unit ?_)
  exact congrArg (fun s => s p x) hm

def Map.over (φ : P.Map Q a) (m : e.Hom (f.pullSheets d)) :
    (P.over d).Hom (Q.over e) (a.over m) where
  map := {
    toFun := fun s => ⟨_, φ.good.comp ((f.pull_map s.map).comp m.map)⟩
    map_one' := Sheets.Hom.ext (funext fun p => funext fun _ => map_one (φ.map p))
    map_mul' := fun _ _ => Sheets.Hom.ext (funext fun p => funext fun _ =>
      map_mul (φ.map p) _ _) }
  comm _ := Sheets.Hom.ext (funext fun p => funext fun _ => φ.comm p _)

def Map.sec (φ : P.Map Q a) {U : X.Obj} {V : Y.Obj} (m : (f.over U).Sec V) :
    (P.sec U).Hom (Q.sec V) (a.sec m) :=
  φ.over { app := m, map := by rw [Geom.pull_chart]; exact m.map }

def Map.sections (φ : P.Map Q a) : P.sections.Hom Q.sections a.sections :=
  φ.over (d := Sheets.const X Unit) (e := Sheets.const Y Unit) {
    app _ _ := ()
    map := fun U _ _ => f.pull_global (Sheets.global_const X ()) U }

@[simp] lemma Map.over_map_apply (φ : P.Map Q a) (m : e.Hom (f.pullSheets d))
    (s : P.Over d) (p : Y.pt) (x : E p) :
    (φ.over m).map s p x = φ.map p (s (f p) (m p x)) := rfl

@[simp] lemma Map.sections_map_apply (φ : P.Map Q a) (s : P.Sections) (p : Y.pt) (x : Unit) :
    φ.sections.map s p x = φ.map p (s (f p) x) := rfl

end Sections

end PrelogSh

/-- A sheaf of pre-log rings, bundled. -/
structure PLRingSh (X : Site.{u}) where
  A : RingSh.{u,v} X
  log : PrelogSh.{u,v,w} A

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

abbrev PrelogSh.bundle {A : RingSh X} (P : PrelogSh A) : PLRingSh X := ⟨A, P⟩

namespace PLRingSh

variable (P : PLRingSh X)

abbrev M := P.log.M
abbrev α := P.log.α

abbrev stalk (p : X.pt) : PLRing := (P.log.stalk p).bundle

abbrev over {D : X.pt → Type*} (d : Sheets D) : PLRing := (P.log.over d).bundle

abbrev sec (U : X.Obj) : PLRing := (P.log.sec U).bundle

abbrev sections : PLRing := P.log.sections.bundle

abbrev raw : PLRing where
  A := P.A.Raw
  log := { M := P.log.Raw, α := P.log.raw }

structure Map (Q : PLRingSh Y) (f : Geom Y X) where
  ring : RingSh.Map f P.A Q.A
  log : P.log.Map Q.log ring

namespace Map

variable {P}
variable {Q : PLRingSh Y} {R : PLRingSh Z}

abbrev stalk (φ : P.Map Q f) (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) :=
  (φ.log.stalk p).bundle

abbrev raw (φ : P.Map Q f) : P.raw.Hom Q.raw :=
  ⟨φ.ring.rawMap, φ.log.rawMap, φ.log.comm_raw⟩

abbrev over (φ : P.Map Q f) {D : X.pt → Type*} {d : Sheets D}
    {E : Y.pt → Type*} {e : Sheets E} (m : e.Hom (f.pullSheets d)) :
    (P.over d).Hom (Q.over e) :=
  (φ.log.over m).bundle

abbrev sec (φ : P.Map Q f) {U : X.Obj} {V : Y.Obj} (m : (f.over U).Sec V) :
    (P.sec U).Hom (Q.sec V) := (φ.log.sec m).bundle

abbrev sections (φ : P.Map Q f) : P.sections.Hom Q.sections := φ.log.sections.bundle

lemma ext {φ φ' : P.Map Q f} (h : φ.raw = φ'.raw) : φ = φ' := by
  rcases φ with ⟨a, u⟩
  rcases φ' with ⟨b, v⟩
  obtain rfl : a = b := RingSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.ring h))
  obtain rfl : u = v := PrelogSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.map h))
  rfl

def id (P : PLRingSh X) : P.Map P (Geom.id X) := ⟨_, PrelogSh.Map.id _⟩

def comp (ψ : Q.Map R g) (φ : P.Map Q f) : P.Map R (f.comp g) := ⟨_, ψ.log.comp φ.log⟩

def castBase (φ : P.Map Q f) {f' : Geom Y X} (e : f = f') : P.Map Q f' := e ▸ φ

@[simp] lemma id_raw : (id P).raw = PLRing.Hom.id _ := rfl

@[simp] lemma comp_raw (ψ : Q.Map R g) (φ : P.Map Q f) :
    (ψ.comp φ).raw = ψ.raw.comp φ.raw := rfl

@[simp] lemma castBase_raw (φ : P.Map Q f) {f' : Geom Y X} (e : f = f') :
    (φ.castBase e).raw = φ.raw := by subst f'; rfl

end Map

abbrev pull (f : Geom Y X) : PLRingSh Y :=
  (P.log.push (RingSh.Map.pull f P.A)).bundle

def Map.pull (f : Geom Y X) : P.Map (P.pull f) f :=
  ⟨RingSh.Map.pull f P.A, P.log.pushMap _⟩

end PLRingSh

variable {A : RingSh X} {B : RingSh Y} {P : PrelogSh A} {Q : PrelogSh B}

abbrev PrelogSh.Map.bundle {a : RingSh.Map f A B} (φ : P.Map Q a) :
    P.bundle.Map Q.bundle f := ⟨a, φ⟩

abbrev PrelogSh.const (X : Site) {K : Type*} [CommRing K] (P : Prelog K) :
    PrelogSh (RingSh.const X K) where
  stalk _ := P
  sheets := Sheets.const X P.M
  hasMul := ⟨Sheets.global_const X 1, Sheets.map₂_const X (fun a b : P.M => a * b)⟩
  good := Sheets.map_const X P.α

abbrev PLRingSh.const (X : Site) (K : PLRing) : PLRingSh X :=
  (PrelogSh.const X K.log).bundle

def PLRingSh.Map.const {K : PLRing} {L : PLRing} (f : Geom Y X) (φ : K.Hom L) :
    (PLRingSh.const X K).Map (PLRingSh.const Y L) f where
  ring := {
    stalk _ := φ.ring
    good := by
      change (f.pullSheets (Sheets.const X K.A)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_const Y φ.ring }
  log := {
    stalk _ := by exact φ.log
    good := by
      change (f.pullSheets (Sheets.const X K.M)).Map _ _
      rw [Geom.pull_const]
      exact Sheets.map_const Y φ.log.map }

end OAI.NumberTheory.Transcendence

end
end
end
