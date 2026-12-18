import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Units.Hom
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

 
structure Prelog (A : Type u) [CommRing A] where
  M : Type v
  [monoid : CommMonoid M]
  α : M →* A

instance prelogMonoid {A : Type*} [CommRing A] (P : Prelog A) : CommMonoid P.M := P.monoid

namespace Prelog

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

structure Hom (P : Prelog A) (Q : Prelog B) (f : A →+* B) where
  map : P.M →* Q.M
  comm (m : P.M) : Q.α (map m) = f (P.α m)

@[simp] theorem Hom.comm_simp {P : Prelog A} {Q : Prelog B} {f : A →+* B}
    (φ : Hom P Q f) (m : P.M) : Q.α (φ.map m) = f (P.α m) := φ.comm m

theorem Hom.ext {P : Prelog A} {Q : Prelog B} {f : A →+* B} {φ ψ : P.Hom Q f}
    (h : φ.map = ψ.map) : φ = ψ := by
  cases φ with | mk f₁ g₁ =>
  cases ψ with | mk f₂ g₂ =>
  have e : f₁ = f₂ := h
  subst e
  rfl



 
def IsLog (P : Prelog A) : Prop :=
  ∀ u : Aˣ, ∃! m : P.M, P.α m = u

namespace Hom

variable {P : Prelog A} {Q : Prelog B} {R : Prelog C}
variable {f : A →+* B} {g : B →+* C}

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

 
structure PLRing where
  A : Type u
  [ring : CommRing A]
  log : Prelog.{u,v} A

instance plRingCommRing (P : PLRing) : CommRing P.A := P.ring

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
