import Mathlib.Algebra.Ring.Subring.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part048Push

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Top
section

/-!
# Modules on ordinary ringed spaces

Here `M : ModSh R`, `R : RingSh (TopSite X)` where `X` is a space.
For `s : M.Raw` (an arbitrary assignment of a stalk element to each point),
we have

* `M.RegAt x s`, regularity at a point
* `M.RegOn W s`, regularity on **a neighborhood** of a set
* `M.HomRegOn N W f`, a stalkwise linear map sends regular germs to
  regular germs at each point of `W`. Beware: this is a pointwise condition;
  e.g. even for a singleton it does *not* transport to a neighborhood
  in general. Typically take `W` open.
* `ModSh.GermData` for constructing sheaves from a regularity predicate.
-/

section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]
variable {x : X} {U V : Opens X} {W : Set X}

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
variable {a : TopSheets A} {b : TopSheets B} {s t : ∀ x, A x}

section

variable [∀ x, SMul (A x) (B x)] [hs : a.HasSMul b] {m : ∀ x, B x}

lemma RegAt.smul (h : a.RegAt x s) (h' : b.RegAt x m) : b.RegAt x (s • m) :=
  hs.smul.regAt h h'

lemma RegOn.smul (h : a.RegOn W s) (h' : b.RegOn W m) : b.RegOn W (s • m) :=
  hs.smul.regOn h h'

end

section

variable [∀ x, One (A x)] [∀ x, Mul (A x)]

lemma regAt_one (a : TopSheets A) [a.HasMul] (x : X) : a.RegAt x 1 :=
  a.global_one.regAt x

lemma regOn_one (a : TopSheets A) [a.HasMul] (W : Set X) : a.RegOn W 1 :=
  a.global_one.regOn W

variable [hm : a.HasMul]

lemma RegAt.mul (h : a.RegAt x s) (h' : a.RegAt x t) : a.RegAt x (s * t) :=
  hm.mul.regAt h h'

lemma RegOn.mul (h : a.RegOn W s) (h' : a.RegOn W t) : a.RegOn W (s * t) :=
  hm.mul.regOn h h'

end

section

variable [∀ x, CommRing (A x)]

def regAtSubring (a : TopSheets A) [a.Additive] [a.HasMul] (x : X) :
    Subring (∀ x, A x) where
  __ := a.regAtAddSubgroup x
  mul_mem' := RegAt.mul
  one_mem' := a.regAt_one x

def regOnSubring (a : TopSheets A) [a.Additive] [a.HasMul] (W : Set X) :
    Subring (∀ x, A x) where
  __ := a.regOnAddSubgroup W
  mul_mem' := RegOn.mul
  one_mem' := a.regOn_one W

variable [a.Additive] [a.HasMul]

lemma RegAt.pow (h : a.RegAt x s) (n : ℕ) : a.RegAt x (s ^ n) :=
  (a.regAtSubring x).pow_mem h n

lemma RegOn.pow (h : a.RegOn W s) (n : ℕ) : a.RegOn W (s ^ n) :=
  (a.regOnSubring W).pow_mem h n

end

section

variable [∀ x, CommRing (A x)] [a.HasMul]

lemma RegAt.exists_inv (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∃ t, a.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨b, e⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt b
  exact ⟨t, ht, (h.mul ht).eventuallyEq (a.regAt_one x) e⟩

lemma RegAt.eventually_isUnit (h : a.RegAt x s) (hu : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨_, _, e⟩ := h.exists_inv hu
  exact e.mono fun _ h' ↦ isUnit_iff_exists_inv.mpr ⟨_, h'⟩

lemma RegAt.of_smul [∀ x, AddCommGroup (B x)] [∀ x, Module (A x) (B x)]
    [a.HasSMul b] {m : ∀ x, B x} (hm : b.RegAt x (s • m)) (h : a.RegAt x s)
    (hu : IsUnit (s x)) : b.RegAt x m := by
  obtain ⟨t, ht, e⟩ := h.exists_inv hu
  refine (ht.smul hm).congr (e.mono fun y hy ↦ ?_)
  change t y • s y • m y = _
  rw [← mul_smul, mul_comm, hy, one_smul]

lemma RegAt.units_inv {u : (∀ x, A x)ˣ} (h : a.RegAt x u) : a.RegAt x ↑(u⁻¹) := by
  refine RegAt.of_smul ?_ h (u.isUnit.map (Pi.evalRingHom A x))
  rw [smul_eq_mul, Units.mul_inv]
  exact a.regAt_one x

lemma RegOn.units_inv {u : (∀ x, A x)ˣ} (h : a.RegOn W u) : a.RegOn W ↑(u⁻¹) :=
  fun _ hy ↦ (h hy).units_inv

end

lemma RegOn.sec_apply (h : a.RegOn U s) (x : X) (hx) :
    h.sec x hx = s x := rfl

/-- Reflection of regularity by an injective family of maps. -/
lemma regAt_reflect [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (hs : b.RegAt x (fun y ↦ f y (s y))) :
    a.RegAt x s := by
  obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
  apply ht.congr
  filter_upwards [hi, (hf ht).eventuallyEq hs (congrArg _ e)] with y h h' using h h'

lemma good_of_regAt [∀ x, Nonempty (A x)] {f : ∀ x, A x → B x}
    (hf : ∀ x ∈ U, ∀ ⦃t⦄, a.RegAt x t → b.RegAt x (fun y ↦ f y (t y)))
    {r : (TopSite X).Fam A U} (hr : a.Good r) :
    b.Good (fun y h ↦ f y (r y h)) := by
  obtain ⟨t, ht, e⟩ := hr.exists_extend
  have h : b.RegOn U (fun y ↦ f y (t y)) := fun y hy ↦ hf y hy (ht hy)
  exact h.good.congr (fun y hy ↦ congrArg (f y) (e y hy))

end Sheets

variable {R : RingSh (TopSite X)}

namespace RingSh

variable (M : RingSh (TopSite X))

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W
lemma regAt_one (x : X) : M.RegAt x 1 := M.sheets.regAt_one x
lemma regOn_one (W : Set X) : M.RegOn W 1 := M.sheets.regOn_one W

lemma regAt_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ I, s i) :=
  Sheets.regAt_sum h

lemma regOn_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegOn W (s i)) :
    M.RegOn W (∑ i ∈ I, s i) :=
  Sheets.regOn_sum h

variable {M} {N : RingSh (TopSite X)} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

lemma Hom.regOn (f : M.Hom N) (h : M.RegOn W s) : N.RegOn W (f.rawMap s) :=
  f.good.regOn h

end RingSh

namespace ModSh

variable (M : ModSh R)

abbrev RegAt (x : X) (s : M.Raw) : Prop := M.sheets.RegAt x s

abbrev RegOn (W : Set X) (s : M.Raw) : Prop := M.sheets.RegOn W s

lemma exists_regAt (v : M x) : ∃ s, M.RegAt x s ∧ s x = v :=
  M.sheets.exists_regAt v

lemma regAt_zero (x : X) : M.RegAt x 0 := M.sheets.regAt_zero x
lemma regOn_zero (W : Set X) : M.RegOn W 0 := M.sheets.regOn_zero W

lemma regAt_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegAt x (s i)) :
    M.RegAt x (∑ i ∈ I, s i) :=
  Sheets.regAt_sum h

lemma regOn_sum {ι : Type*} {I : Finset ι} {s : ι → M.Raw} (h : ∀ i ∈ I, M.RegOn W (s i)) :
    M.RegOn W (∑ i ∈ I, s i) :=
  Sheets.regOn_sum h

variable {M} {N : ModSh R} {s : M.Raw}

lemma Hom.regAt (f : M.Hom N) (h : M.RegAt x s) : N.RegAt x (f.rawMap s) :=
  f.good.regAt h

lemma Hom.regOn (f : M.Hom N) (h : M.RegOn W s) : N.RegOn W (f.rawMap s) :=
  f.good.regOn h

end ModSh

namespace ModSh

/-- Preservation of regularity on a set. Typically take `W` open; see caveat above. -/
def HomRegOn (M : ModSh R) (N : ModSh R) (W : Set X)
    (f : ∀ x, M x →ₗ[R x] N x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, M.RegAt x s → N.RegAt x (fun y ↦ f y (s y))

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {f g : ∀ x, M x →ₗ[R x] N x} {s : M.Raw}

lemma Hom.homRegOn (f : M.Hom N) (W : Set X) : M.HomRegOn N W f :=
  fun _ _ _ h ↦ f.regAt h

lemma homRegOn_id (M : ModSh R) (W : Set X) :
    M.HomRegOn M W (fun _ ↦ .id) :=
  (Hom.id M).homRegOn W

lemma homRegOn_zero (M : ModSh R) (N : ModSh R) (W : Set X) :
    M.HomRegOn N W 0 :=
  (0 : M.Hom N).homRegOn W

namespace HomRegOn

variable (hf : M.HomRegOn N W f)
include hf

lemma regOn (hs : M.RegOn W s) : N.RegOn W (fun y ↦ f y (s y)) :=
  fun _ hy ↦ hf hy (hs hy)

lemma mono {W' : Set X} (h : W' ⊆ W) : M.HomRegOn N W' f :=
  fun _ hx _ h' ↦ hf (h hx) h'

lemma add (hg : M.HomRegOn N W g) : M.HomRegOn N W (f + g) :=
  fun _ hx _ h ↦ (hf hx h).add (hg hx h)

lemma neg : M.HomRegOn N W (-f) :=
  fun _ hx _ h ↦ (hf hx h).neg

lemma sub (hg : M.HomRegOn N W g) : M.HomRegOn N W (f - g) :=
  fun _ hx _ h ↦ (hf hx h).sub (hg hx h)

lemma smul {a : R.Raw} (ha : R.RegOn W a) : M.HomRegOn N W (a • f) :=
  fun _ hx _ h ↦ (ha hx).smul (hf hx h)

lemma comp {g : ∀ x, P x →ₗ[R x] M x} (hg : P.HomRegOn M W g) :
    P.HomRegOn N W (fun x ↦ (f x).comp (g x)) :=
  fun _ hx _ h ↦ hf hx (hg hx h)

lemma congr (h : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegOn N W g := by
  intro x hx s hs
  exact (hf hx hs).congr ((h x hx).mono fun y e ↦ DFunLike.congr_fun e (s y))

lemma congr_of_isOpen (ho : IsOpen W) (h : ∀ y ∈ W, f y = g y) : M.HomRegOn N W g :=
  hf.congr fun _ hx ↦ mem_of_superset (ho.mem_nhds hx) (fun _ hy ↦ h _ hy)

lemma reflect (hx : x ∈ W) (hi : ∀ᶠ y in 𝓝 x, Function.Injective (f y))
    (h : N.RegAt x (fun y ↦ f y (s y))) : M.RegAt x s :=
  Sheets.regAt_reflect (hf hx) hi h

omit hf

lemma symm {e : ∀ x, M x ≃ₗ[R x] N x}
    (h : M.HomRegOn N W (fun x ↦ (e x).toLinearMap)) :
    N.HomRegOn M W (fun x ↦ (e x).symm.toLinearMap) :=
  fun _ hx _ hs ↦ h.reflect hx (Eventually.of_forall fun y ↦ (e y).injective)
    (hs.congr (Eventually.of_forall fun y ↦ ((e y).apply_symm_apply _).symm))

lemma good (h : M.HomRegOn N U f) {s : M.Fam U} (hs : M.Good s) :
    N.Good (fun y hy ↦ f y (s y hy)) :=
  Sheets.good_of_regAt (f := fun x ↦ f x) (fun _ hx _ ht ↦ h hx ht) hs

/-- Induced map on sections. -/
def sec (h : M.HomRegOn N U f) : M.Sec U →ₗ[R.Sec U] N.Sec U where
  toFun s := N.sheets.mkSec _ (h.good s.good)
  map_add' s t := by apply Sheets.Hom.ext; funext x hx; exact map_add (f _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_smul (f _) _ _

@[simp]
lemma sec_apply (h : M.HomRegOn N U f) (s : M.Sec U) (x : X) (hx) :
    h.sec s x hx = f x (s x hx) := rfl

def hom (h : M.HomRegOn N Set.univ f) : M.Hom N :=
  ⟨f, Sheets.map_of_regAt fun _ _ ht ↦ h (Set.mem_univ _) ht⟩

@[simp] lemma hom_stalk (h : M.HomRegOn N Set.univ f) : h.hom.stalk = f := rfl

end HomRegOn
end ModSh

structure RingSh.GermData (A : X → Type*) [∀ x, CommRing (A x)] extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  one {p} : RegAt p 1
  mul {p s t} : RegAt p s → RegAt p t → RegAt p (s * t)

structure ModSh.GermData (R : RingSh (TopSite X)) (A : X → Type*)
    [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
    extends SheetGerms A where
  zero {p} : RegAt p 0
  add {p s t} : RegAt p s → RegAt p t → RegAt p (s + t)
  neg {p s} : RegAt p s → RegAt p (-s)
  smul {p a s} : R.RegAt p a → RegAt p s → RegAt p (a • s)

variable {A : X → Type*}

lemma SheetGerms.additive_mk [∀ x, AddCommGroup (A x)] (d : SheetGerms A)
    (zero : ∀ x, d.RegAt x 0)
    (add : ∀ x s t, d.RegAt x s → d.RegAt x t → d.RegAt x (s+t))
    (neg : ∀ x s, d.RegAt x s → d.RegAt x (-s)) :
    d.sheets.Additive where
  zero := Sheets.global_of_regAt fun x ↦ d.regAt_sheets.mpr (zero x)
  add := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (add _ _ _ (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))
  neg := Sheets.map_of_regAt fun _ _ h ↦ d.regAt_sheets.mpr (neg _ _ (d.regAt_sheets.mp h))

namespace RingSh.GermData

variable [∀ x, CommRing (A x)] (d : RingSh.GermData A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasMul : d.sheets.HasMul where
  one := Sheets.global_of_regAt fun _ ↦ d.regAt_sheets.mpr d.one
  mul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.mul (d.regAt_sheets.mp h) (d.regAt_sheets.mp h'))

abbrev ringSh : RingSh (TopSite X) where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_one := d.hasMul.one _
  good_mul := fun h h' ↦ d.hasMul.mul h h'

@[simp] lemma regAt_ringSh {s : ∀ x, A x} : d.ringSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end RingSh.GermData

namespace ModSh.GermData

variable [∀ x, AddCommGroup (A x)] [∀ x, Module (R x) (A x)]
  (d : ModSh.GermData R A)

lemma additive : d.sheets.Additive :=
  d.additive_mk (fun _ ↦ d.zero) (fun _ _ _ ↦ d.add) (fun _ _ ↦ d.neg)

lemma hasSMul : R.sheets.HasSMul d.sheets where
  smul := Sheets.map₂_of_regAt fun _ _ _ h h' ↦ d.regAt_sheets.mpr
    (d.smul h (d.regAt_sheets.mp h'))

abbrev modSh : ModSh R where
  stalk := A
  sheets := d.sheets
  good_zero := d.additive.zero _
  good_add := fun h h' ↦ d.additive.add h h'
  good_neg := fun h ↦ d.additive.neg h
  good_smul := fun h h' ↦ d.hasSMul.smul h h'

@[simp] lemma regAt_modSh {s : ∀ x, A x} : d.modSh.RegAt x s ↔ d.RegAt x s :=
  d.regAt_sheets

end ModSh.GermData

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap
section

/-!
# Maps of modules on spaces
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

def TopSite.secLE (h : U ≤ Opens.comap f V) : ((map f).over V).Sec U :=
  Sheets.mkSec _ (fun _ hx ↦ ⟨h hx.down⟩) trivial

namespace RingSh.Map

variable (φ)

lemma regAt {s : S.Raw} (h : S.RegAt (f x) s) : R.RegAt x (φ.rawMap s) :=
  φ.good.regAt (h.pull f)

lemma regOn {s : S.Raw} {W : Set Y} (h : S.RegOn W s) :
    R.RegOn (f ⁻¹' W) (φ.rawMap s) :=
  fun _ hx ↦ φ.regAt (h hx)

/-- Restriction to any pair of opens. -/
def appLE (h : U ≤ Opens.comap f V) : S.Sec V →+* R.Sec U :=
  φ.sec (TopSite.secLE h)

def app (V : Opens Y) : S.Sec V →+* R.Sec (Opens.comap f V) :=
  φ.appLE le_rfl

@[simp] lemma appLE_apply (h : U ≤ Opens.comap f V) (s : S.Sec V) (x : X) (hx) :
    φ.appLE h s x hx = φ x (s (f x) ⟨h hx.down⟩) := rfl

@[simp] lemma app_apply (s : S.Sec V) (x : X) (hx) :
    φ.app V s x hx = φ x (s (f x) hx) := rfl

/-- Composition, strictly over the composite continuous map. -/
def topComp (ψ : Map (TopSite.map g) T S) : Map (TopSite.map (g.comp f)) T R where
  stalk x := (φ x).comp (ψ (f x))
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ φ.regAt (ψ.regAt h)

@[simp] lemma topComp_stalk (ψ : Map (TopSite.map g) T S) (x : X) :
    φ.topComp ψ x = (φ x).comp (ψ (f x)) := rfl

@[simp] lemma topComp_rawMap (ψ : Map (TopSite.map g) T S) :
    (φ.topComp ψ).rawMap = φ.rawMap.comp ψ.rawMap := rfl

def topId (R : RingSh (TopSite X)) : Map (TopSite.map (.id X)) R R where
  stalk x := RingHom.id (R x)
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk (x : X) : topId R x = RingHom.id (R x) := rfl

@[simp] lemma topId_rawMap : (topId R).rawMap = RingHom.id _ := rfl

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

lemma regAt {s : N.Raw} (h : N.RegAt (f x) s) : M.RegAt x (u.rawMap s) :=
  u.good.regAt (h.pull f)

lemma regOn {s : N.Raw} {W : Set Y} (h : N.RegOn W s) :
    M.RegOn (f ⁻¹' W) (u.rawMap s) :=
  fun _ hx ↦ u.regAt (h hx)

def appLE (h : U ≤ Opens.comap f V) : N.Sec V →ₛₗ[φ.appLE h] M.Sec U :=
  u.sec (TopSite.secLE h)

def app (V : Opens Y) : N.Sec V →ₛₗ[φ.app V] M.Sec (Opens.comap f V) :=
  u.appLE le_rfl

@[simp] lemma appLE_apply (h : U ≤ Opens.comap f V) (s : N.Sec V) (x : X) (hx) :
    u.appLE h s x hx = u x (s (f x) ⟨h hx.down⟩) := rfl

@[simp] lemma app_apply (s : N.Sec V) (x : X) (hx) :
    u.app V s x hx = u x (s (f x) hx) := rfl

variable {P : ModSh T} {ψ : RingSh.Map (TopSite.map g) T S}

def topComp (v : Map ψ P N) : Map (φ.topComp ψ) P M where
  stalk x := u.comp v x
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ u.regAt (v.regAt h)

@[simp] lemma topComp_stalk_apply (v : Map ψ P N) (x : X) (s : P (g (f x))) :
    u.topComp v x s = u x (v (f x) s) := rfl

@[simp] lemma topComp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.topComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def topId (M : ModSh R) : Map (RingSh.Map.topId R) M M where
  stalk x := id M x
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk_apply (x : X) (s : M x) : topId M x s = s := rfl

@[simp] lemma topId_rawMap_apply (s : M.Raw) : (topId M).rawMap s = s := rfl

end ModSh.Map

namespace ModSh

/-- As `HomRegOn`, for a relative map. -/
def MapRegOn (φ : RingSh.Map (TopSite.map f) S R)
    (N : ModSh S) (M : ModSh R) (W : Set X)
    (u : ∀ x, N (f x) →ₛₗ[φ x] M x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, N.RegAt (f x) s → M.RegAt x (fun y ↦ u y (s (f y)))

lemma Map.mapRegOn (u : Map φ N M) (W : Set X) : MapRegOn φ N M W u :=
  fun _ _ _ h ↦ u.regAt h

namespace MapRegOn

variable {u : ∀ x, N (f x) →ₛₗ[φ x] M x}

lemma mono (h : MapRegOn φ N M W u) {W' : Set X} (hW : W' ⊆ W) :
    MapRegOn φ N M W' u :=
  fun _ hx _ hs ↦ h (hW hx) hs

lemma regAt_pull (h : MapRegOn φ N M W u) (hx : x ∈ W) {s : ∀ x, N (f x)}
    (hs : ((TopSite.map f).pullMod N).RegAt x s) :
    M.RegAt x (fun y ↦ u y (s y)) := by
  obtain ⟨t, ht, e⟩ := Sheets.regAt_pull_iff.mp hs
  exact (h hx ht).congr (e.mono fun y ↦ congrArg (u y))

lemma good (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V)
    {s : N.Fam V} (hs : N.Good s) :
    M.Good (fun y hy ↦ u y (s (f y) ⟨e hy.down⟩) : M.Fam U) :=
  Sheets.good_of_regAt (a := ((TopSite.map f).pullMod N).sheets)
    (f := fun x ↦ u x) (fun _ hx _ ↦ h.regAt_pull hx)
    ((hs.pull f).res (CategoryTheory.homOfLE e))

def appLE (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V) :
    N.Sec V →ₛₗ[φ.appLE e] M.Sec U where
  toFun s := M.sheets.mkSec _ (h.good e s.good)
  map_add' _ _ := by apply Sheets.Hom.ext; funext x hx; exact map_add (u _) _ _
  map_smul' _ _ := by apply Sheets.Hom.ext; funext x hx; exact LinearMap.map_smulₛₗ (u _) _ _

@[simp] lemma appLE_apply (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V)
    (s : N.Sec V) (x : X) (hx) :
    h.appLE e s x hx = u x (s (f x) ⟨e hx.down⟩) := rfl

end MapRegOn
end ModSh

namespace RingSh

def onSet (R : RingSh (TopSite X)) (W : Set X) : RingSh (TopSite W) :=
  (TopSite.subtype W).pullRing R

def secEquivOnSet (R : RingSh (TopSite X)) (U : Opens X) :
    R.Sec U ≃+* (R.onSet U).Sections where
  toEquiv := R.sheets.secEquivOnSet U
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma secEquivOnSet_apply (s : R.Sec U) (x : U) :
    R.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] lemma secEquivOnSet_symm_apply (s : (R.onSet U).Sections) (x hx) :
    (R.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end RingSh

namespace ModSh

def onSet (M : ModSh R) (W : Set X) : ModSh (R.onSet W) :=
  (TopSite.subtype W).pullMod M

def secEquivOnSet (M : ModSh R) (U : Opens X) :
    M.Sec U ≃+ (M.onSet U).Sections where
  __ := M.sheets.secEquivOnSet U
  map_add' _ _ := rfl

lemma secEquivOnSet_smul (r : R.Sec U) (s : M.Sec U) :
    M.secEquivOnSet U (r • s) = R.secEquivOnSet U r • M.secEquivOnSet U s := rfl

@[simp] lemma secEquivOnSet_apply (s : M.Sec U) (x : U) :
    M.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] lemma secEquivOnSet_symm_apply (s : (M.onSet U).Sections) (x hx) :
    (M.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

variable {P : ModSh R}

def HomRegOn.onSet {u : ∀ x, M x →ₗ[R x] P x} (h : M.HomRegOn P W u) :
    (M.onSet W).Hom (P.onSet W) where
  stalk x := u x
  good := Sheets.map_pull_iff.mpr fun x s hs ↦
    Sheets.RegAt.pull (b := P.sheets) (x := x) (TopSite.val W)
      (s := fun y ↦ u y (s y)) (h x.property hs)

@[simp] lemma HomRegOn.onSet_stalk {u : ∀ x, M x →ₗ[R x] P x}
    (h : M.HomRegOn P W u) (x : W) (v : M x) :
    h.onSet x v = u x v := rfl

lemma homRegOn_iff_map {u : ∀ x, M x →ₗ[R x] P x} (ho : IsOpen W) :
    M.HomRegOn P W u ↔
      (M.onSet W).sheets.Map (P.onSet W).sheets (fun x ↦ u x) := by
  refine ⟨fun h ↦ h.onSet.good, ?_⟩
  intro h x hx s hs
  apply Sheets.regAt_of_pull (TopSite.val W) ⟨x,hx⟩
    (ho.isOpenMap_subtype_val.nhds_le _)
  let w : W := ⟨x, hx⟩
  have hs' : M.sheets.RegAt ((TopSite.val W) w) s := hs
  have hp := Sheets.RegAt.pull (TopSite.val W) (x := w) hs'
  exact h.regAt hp

lemma Hom.exists_extend (v : (M.onSet W).Hom (P.onSet W)) (ho : IsOpen W) :
    ∃ u : ∀ x, M x →ₗ[R x] P x, M.HomRegOn P W u ∧
      ∀ (x : W) t, u x t = v x t := by
  classical
  let u (x : X) : M x →ₗ[R x] P x :=
    if h : x ∈ W then v ⟨x,h⟩ else 0
  have e : ∀ (x : W) t, u x t = v x t := by
    rintro ⟨x,h⟩ t
    dsimp only [u]; erw [dite_eq_left h]; rfl
  exact ⟨u, (homRegOn_iff_map ho).mpr fun _ _ hs ↦
    (v.good hs).congr (fun _ _ ↦ (e _ _).symm), e⟩

end ModSh

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.IsPushTop
section

/-!
# Stalks of pushforwards along embeddings

For a geometric map `f` between spaces, if `u` exhibits `b` as
the pushforward of `a`, the stalks of `b` vanish (are terminal) outside
the closure of the image, and at a point with pullback neighborhood
basis, `u` induces an isomorphism on stalks.

For closed embeddings these conditions characterize pushforwards.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Geom

open Function Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : Geom (TopSite X) (TopSite Y))
  {A : X → Type*} {B : Y → Type*}
  {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite Y) B}

abbrev invOpen (V : Opens Y) : Opens X :=
  Opens.comap ⟨f, f.continuous⟩ V

/-- The map induced by `u` on sections over opens of Y. -/
def topSec (u : (f.pullSheets b).Hom a) (V : Opens Y) :
    b.Sec V → a.Sec (f.invOpen V) := fun s ↦
  (u.comp (f.pullSec s)).comp
    ⟨fun _ z ↦ z, fun _ _ _ ↦ TopSite.over_good ..⟩

lemma topSec_apply (u : (f.pullSheets b).Hom a) (V : Opens Y) (s : b.Sec V)
    (x : X) (hx) : f.topSec u V s x hx = u x (s (f x) hx) := rfl

variable {f} {u : (f.pullSheets b).Hom a}

lemma isPush_iff_topSec :
    f.IsPush u ↔ ∀ V, Bijective (f.topSec u V) := by
  rw [isPush_iff_sec]
  refine forall_congr' fun V ↦ ?_
  let i : ((TopSite X).chart (f.invOpen V)).Hom (f.over V) :=
    ⟨fun _ z ↦ z, fun _ _ _ ↦ TopSite.over_good ..⟩
  exact ((i.precomp_bijective (fun _ ↦ bijective_id) a).of_comp_iff' _).symm

lemma IsPush.bijective_topSec (hu : f.IsPush u) (V : Opens Y) :
    Bijective (f.topSec u V) :=
  isPush_iff_topSec.mp hu V

/-- Criterion for equality of germs of pushforward sections. -/
lemma IsPush.eq_iff (hu : f.IsPush u) {U V : Opens Y}
    (s : b.Sec U) (t : b.Sec V)
    (y : Y) (hs : y ∈ U) (ht : y ∈ V) :
    s y ⟨hs⟩ = t y ⟨ht⟩ ↔
      ∃ (W : Opens Y) (_ : y ∈ W) (e : W ≤ U) (e' : W ≤ V),
        ∀ x : X, ∀ hx : f x ∈ W,
          u x (s (f x) ⟨e hx⟩) = u x (t (f x) ⟨e' hx⟩) := by
  constructor
  · intro h
    let e : U ⊓ V ≤ U := inf_le_left
    let e' : U ⊓ V ≤ V := inf_le_right
    obtain ⟨W, hw, i, -, he⟩ := b.local_eq (s.good.res e.hom) (t.good.res e'.hom)
      (p := y) ⟨hs, ht⟩ h
    exact ⟨W, hw.down, i.le.trans e, i.le.trans e', fun x hx ↦
      congrArg (u x) (he (f x) ⟨hx⟩)⟩
  · rintro ⟨W, hy, e, e', h⟩
    have he : s.res e.hom = t.res e'.hom :=
      (hu.bijective_topSec W).injective (by apply Sheets.Hom.ext; funext x hx; exact h x hx.down)
    exact congrArg (fun q : b.Sec W ↦ q y ⟨hy⟩) he

lemma IsPush.bijective_of_comap (hu : f.IsPush u) (x : X)
    (hx : comap f (𝓝 (f x)) ≤ 𝓝 x) : Bijective (u x) := by
  have H (U : Opens X) (h : x ∈ U) :
      ∃ V : Opens Y, f x ∈ V ∧ f.invOpen V ≤ U := by
    obtain ⟨W, hW, e⟩ := mem_comap.mp (hx (U.isOpen.mem_nhds h))
    obtain ⟨V, e', ho, hv⟩ := mem_nhds_iff.mp hW
    exact ⟨⟨V, ho⟩, hv, fun _ h ↦ e (e' h)⟩
  constructor
  · intro v w he
    obtain ⟨U, hxU, s, rfl⟩ := b.exists_sec v
    obtain ⟨V, hxV, i, rfl, t, rfl⟩ := b.exists_sec_over hxU w
    obtain ⟨Z, hxZ, _, -, he'⟩ := a.local_eq
      (f.topSec u V (s.res i)).good (f.topSec u V t).good hxV he
    obtain ⟨W, hxW, e⟩ := H Z hxZ.down
    let e' : W ⊓ V ≤ V := inf_le_right
    exact (hu.eq_iff s t _ _ _).mpr
      ⟨W ⊓ V, ⟨hxW, hxV.down⟩, e'.trans i.le, e', fun z hz ↦ he' z ⟨e hz.1⟩⟩
  · intro v
    obtain ⟨U, hxU, s, rfl⟩ := a.exists_sec v
    obtain ⟨V, hxV, e⟩ := H U hxU.down

    obtain ⟨t, ht⟩ := (hu.bijective_topSec V).surjective (s.res e.hom)
    exact ⟨t (f x) ⟨hxV⟩, congrArg (fun s : a.Sec _ ↦ s x ⟨hxV⟩) ht⟩

lemma IsPush.bijective_of_isInducing (hu : f.IsPush u) (hf : IsInducing f)
    (x : X) : Bijective (u x) :=
  hu.bijective_of_comap x (hf.nhds_eq_comap x).ge

lemma IsPush.unique (hu : f.IsPush u) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Nonempty (Unique (B y)) := by
  let W : Opens Y := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  have hy' : y ∈ W := hy
  have hb (x : X) (h : f x ∈ W) : False := h (subset_closure ⟨x, rfl⟩)
  let t : a.Sec (f.invOpen W) := a.mkSec (fun x hx ↦ (hb x hx.down).elim)
    (a.locality fun x hx ↦ (hb x hx.down).elim)
  obtain ⟨s, -⟩ := (hu.bijective_topSec W).surjective t
  refine ⟨{ default := s y ⟨hy'⟩, uniq := ?_ }⟩
  intro z
  obtain ⟨V, hyV, r, rfl⟩ := b.exists_sec z
  exact (hu.eq_iff r s _ _ _).mpr
    ⟨V ⊓ W, ⟨hyV.down, hy'⟩, inf_le_left, inf_le_right,
      fun x hx ↦ (hb x hx.2).elim⟩

lemma IsPush.subsingleton (hu : f.IsPush u) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (B y) := by
  obtain ⟨_⟩ := hu.unique hy
  infer_instance

lemma counit_bijective (hf : IsInducing f) (a : Sheets (S := TopSite X) A) (x : X) :
    Bijective (f.counit a x) :=
  (f.isPush_counit a).bijective_of_isInducing hf x

lemma subsingleton_push (f : Geom (TopSite X) (TopSite Y))
    (a : Sheets (S := TopSite X) A) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (f.Push a y) :=
  (f.isPush_counit a).subsingleton hy

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    f.IsPush u ↔ (∀ x, Bijective (u x)) ∧
      ∀ y ∉ Set.range f, Nonempty (Unique (B y)) := by
  refine ⟨fun h ↦ ⟨h.bijective_of_isInducing hf,
    fun _ hy ↦ h.unique (by rwa [hc.closure_eq])⟩, ?_⟩
  rintro ⟨hb, hs⟩ y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [← (counit_bijective hf a x).of_comp_iff']
    have he : f.counit a x ∘ f.transpose u (f x) = u x :=
      funext (f.counit_transpose u x)
    rw [he]
    exact hb x
  · obtain ⟨_⟩ := hs y hy
    have := f.subsingleton_push a (y := y) (by rwa [hc.closure_eq])
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

lemma isPush_iff_closed_of_nonempty [∀ y, Nonempty (B y)]
    (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    f.IsPush u ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (B y) := by
  rw [isPush_iff_closed hf hc]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨by rintro ⟨_⟩; infer_instance, fun _ ↦
    ⟨{ default := Classical.ofNonempty, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩⟩

end OAI.NumberTheory.Transcendence.Geom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
section

/-! # Topological pushforward tests for rings and modules -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
  {M : ModSh R} {N : ModSh S}
  {f : C(X, Y)}
  {φ : RingSh.Map (TopSite.map f) S R}
  {u : ModSh.Map φ N M}

namespace ModSh.Map

lemma isPush_iff_app :
    u.IsPush ↔ ∀ V, Bijective (u.app V) :=
  Geom.isPush_iff_topSec (u := u.toSheets)

lemma IsPush.bijective_app (h : u.IsPush) (V : Opens Y) :
    Bijective (u.app V) := isPush_iff_app.mp h V

lemma IsPush.bijective_of_isInducing (h : u.IsPush) (hf : IsInducing f) (x : X) :
    Bijective (u x) :=
  h.toSheets.bijective_of_isInducing hf x

lemma IsPush.bijective_of_comap (h : u.IsPush) (x : X)
    (hx : comap f (𝓝 (f x)) ≤ 𝓝 x) : Bijective (u x) :=
  h.toSheets.bijective_of_comap x hx

lemma IsPush.subsingleton (h : u.IsPush) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (N y) :=
  h.toSheets.subsingleton hy

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    u.IsPush ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (N y) :=
  Geom.isPush_iff_closed_of_nonempty (u := u.toSheets) hf hc

lemma isPush_iff_isClosedEmbedding (hf : IsClosedEmbedding f) :
    u.IsPush ↔ (∀ x, Bijective (u x)) ∧ ∀ y ∉ Set.range f, Subsingleton (N y) :=
  isPush_iff_closed hf.isInducing hf.isClosed_range

end ModSh.Map

namespace RingSh.Map

lemma isPush_iff_app :
    φ.IsPush ↔ ∀ V, Bijective (φ.app V) :=
  Geom.isPush_iff_topSec (u := φ.toSheets)

lemma IsPush.bijective_app (h : φ.IsPush) (V : Opens Y) :
    Bijective (φ.app V) := isPush_iff_app.mp h V

lemma IsPush.bijective_of_isInducing (h : φ.IsPush) (hf : IsInducing f) (x : X) :
    Bijective (φ x) :=
  h.toSheets.bijective_of_isInducing hf x

lemma IsPush.bijective_of_comap (h : φ.IsPush) (x : X)
    (hx : comap f (𝓝 (f x)) ≤ 𝓝 x) : Bijective (φ x) :=
  h.toSheets.bijective_of_comap x hx

lemma IsPush.subsingleton (h : φ.IsPush) {y : Y}
    (hy : y ∉ closure (Set.range f)) : Subsingleton (S y) :=
  h.toSheets.subsingleton hy

lemma isPush_iff_closed (hf : IsInducing f) (hc : IsClosed (Set.range f)) :
    φ.IsPush ↔ (∀ x, Bijective (φ x)) ∧ ∀ y ∉ Set.range f, Subsingleton (S y) :=
  Geom.isPush_iff_closed_of_nonempty (u := φ.toSheets) hf hc

lemma isPush_iff_isClosedEmbedding (hf : IsClosedEmbedding f) :
    φ.IsPush ↔ (∀ x, Bijective (φ x)) ∧ ∀ y ∉ Set.range f, Subsingleton (S y) :=
  isPush_iff_closed hf.isInducing hf.isClosed_range

end RingSh.Map

/-! ## Testing on a basis -/

lemma Sheets.Hom.bijective_of_basis
    {A : X → Type*} {B : X → Type*}
    {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite X) B}
    (g : a.Hom b) (x : X)
    (h : ∀ U : Opens X, x ∈ U →
      ∃ V ≤ U, x ∈ V ∧ Bijective (fun s : a.Sec V ↦ g.comp s)) :
    Bijective (g x) := by
  constructor
  · intro v w he
    obtain ⟨U, hxU, s, rfl⟩ := a.exists_sec v
    obtain ⟨V, hxV, i, rfl, t, rfl⟩ := a.exists_sec_over hxU w
    obtain ⟨W, hxW, j, -, e⟩ := b.local_eq (g.comp (s.res i)).good (g.comp t).good hxV he
    obtain ⟨Z, hk, hxZ, hb⟩ := h W hxW.down
    have : ((s.res i).res j).res hk.hom = (t.res j).res hk.hom :=
      hb.injective (by apply Sheets.Hom.ext; funext p z; exact e p ⟨hk z.down⟩)
    exact congrArg (fun r : a.Sec Z ↦ r x ⟨hxZ⟩) this
  · intro v
    obtain ⟨U, hxU, s, rfl⟩ := b.exists_sec v
    obtain ⟨V, hi, hxV, hb⟩ := h U hxU.down
    obtain ⟨t, e⟩ := hb.surjective (s.res hi.hom)
    exact ⟨t x ⟨hxV⟩, congrArg (fun r : b.Sec V ↦ r x ⟨hxV⟩) e⟩

lemma Geom.isPush_of_basis {g : Geom (TopSite X) (TopSite Y)}
    {A : X → Type*} {B : Y → Type*}
    {a : Sheets (S := TopSite X) A} {b : Sheets (S := TopSite Y) B}
    {v : (g.pullSheets b).Hom a}
    (h : ∀ y (U : Opens Y), y ∈ U →
      ∃ V ≤ U, y ∈ V ∧ Bijective (g.topSec v V)) :
    g.IsPush v := by
  intro y
  refine Sheets.Hom.bijective_of_basis _ y fun U hy ↦ ?_
  obtain ⟨V, e, hy, hv⟩ := h y U hy
  refine ⟨V, e, hy, ?_⟩
  rw [← ((g.isPush_counit a).bijective_topSec V).of_comp_iff']
  have : g.topSec (g.counit a) V ∘ (g.transpose v).comp = g.topSec v V := by
    funext s
    apply Sheets.Hom.ext; funext p x
    exact g.counit_transpose v p (s _ x)
  exact this.symm ▸ hv

lemma ModSh.Map.isPush_of_basis
    (h : ∀ y (U : Opens Y), y ∈ U →
      ∃ V ≤ U, y ∈ V ∧ Bijective (u.app V)) :
    u.IsPush :=
  Geom.isPush_of_basis (v := u.toSheets) h

lemma RingSh.Map.isPush_of_basis
    (h : ∀ y (U : Opens Y), y ∈ U →
      ∃ V ≤ U, y ∈ V ∧ Bijective (φ.app V)) :
    φ.IsPush :=
  Geom.isPush_of_basis (v := φ.toSheets) h

end OAI.NumberTheory.Transcendence

end
end
end
