import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Point.Basic
section

/-! # Points of a scheme

We use the form `X.pt A` for the type of A-valued points of X.
Working with the functor of points lets us do diagram chases with schemes
by elementwise reasoning over variable rings.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

/-- Sp is shorthand for Spec of an unbundled commutative ring. -/
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

/-- Induced morphism of schemes between spectra of unbundled rings. -/
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

/-- The type of A-valued points of X; wraps a morphism from Spec A. -/
structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X

lemma Scheme.pt.ext {X : Scheme.{u}} {A : Type u} [CommRing A] {u v : Scheme.pt X A} (h0 : @u.hom = @v.hom) : u = v := by
  cases u; cases v; cases h0; rfl

/-- The map on points induced by a morphism of schemes. -/
def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩

/-- Action of ring maps on points of X. -/
def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨Sp.map f ≫ x.hom⟩

namespace Sp

@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _

theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = map g ≫ map f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Extract the ring homomorphism corresponding to a morphism
between unbundled affine schemes. -/
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom

@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))

@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.map_preimage f

end Sp

namespace Scheme.pt

lemma hom_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).hom = x.hom ≫ f := rfl

lemma hom_map (x : X.pt A) (g : A →+* B) :
    (x.map g).hom = Sp.map g ≫ x.hom := rfl

@[simp] lemma pt_id (x : X.pt A) : Scheme.Hom.pt (𝟙 X) x = x := by
  apply Scheme.pt.ext
  rw [hom_pt, Category.comp_id]

@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pt A) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm

@[simp] lemma pt_map (f : X ⟶ Y) (x : X.pt A) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)

@[simp] lemma map_id (x : X.pt A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [hom_map, Sp.map_id, Category.id_comp]

@[simp] lemma map_map (x : X.pt A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp, Category.assoc]

end Scheme.pt

def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩

def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom

namespace Sp

lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl

@[simp] lemma pt_toRingHom (x : (Sp R).pt A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)

@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _

@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm

@[simp] lemma map_pt (g : R →+* S) (x : (Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]

@[simp] lemma toRingHom_map (x : (Sp R).pt A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]

def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt

end Sp

end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk
section

/-!
# Pointwise regular functions on a scheme

We use Mathlib's scheme and structure sheaf unchanged. For faster procession,
`X.Os x` is a short synonym for the stalk of the structure sheaf at `x`.
We also work pointwise: a raw function (`X.Raw`) assigns each point an arbitrary
element of its stalk. There is a local predicate `X.RegAt` of regularity at a point.
-/

section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology

variable (X : Scheme.{u})

/-- Stalk of the structure sheaf. Synonym to help performance. -/
def Os (x : X) : Type u := X.presheaf.stalk x

instance (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)

instance (x : X) : IsLocalRing (X.Os x) := by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)

/-- Germ of a regular function. -/
def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom

/-- Raw functions take values in the stalk. -/
abbrev Raw : Type u := (x : X) → X.Os x

/-- Regularity of a raw function at a point. -/
def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t

def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s

open Classical in
/-- Raw function associated to a section; zero outside its domain. -/
def rawOf (U : X.Opens) (t : Γ(X, U)) : X.Raw :=
  fun x ↦ if h : x ∈ U then X.germOs U x h t else 0

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Stalk map. -/
def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom

/-- Variant with specified target point (easier to rewrite). -/
def Hom.mapOs' (x : X) (y : Y) (h : f x = y) : Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x

/-- Pullback of raw functions. -/
def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

namespace Hom

instance (x : X) : IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom

instance (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)

lemma mapOs'_rfl (x : X) : f.mapOs' x _ rfl = f.mapOs x := rfl

lemma mapOs_germOs (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s

lemma mapOs'_germOs (U : Y.Opens) (x : X) (y : Y) (h : f x = y) (hy : y ∈ U) (s : Γ(Y, U)) :
    f.mapOs' x y h (Y.germOs U y hy s) =
      X.germOs (f ⁻¹ᵁ U) x (show f x ∈ U by exact h.symm ▸ hy) (f.app U s) := by
  subst y; exact f.mapOs_germOs U x hy s

lemma rawMap_apply (s : Y.Raw) (x : X) :
    f.rawMap s x = f.mapOs x (s (f x)) := rfl

lemma rawMap_apply' (s : Y.Raw) (x : X) (y : Y) (h : f x = y) :
    f.rawMap s x = f.mapOs' x y h (s y) := by
  subst y; rfl

lemma id_mapOs (x : X) : (𝟙 X : X ⟶ X).mapOs x = RingHom.id (X.Os x) :=
  CommRingCat.hom_ext_iff.mp (stalkMap_id X x)

lemma comp_mapOs (x : X) :
    (f ≫ g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)

@[simp] lemma id_rawMap (X : Scheme.{u}) : (𝟙 X : X ⟶ X).rawMap = RingHom.id X.Raw := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_mapOs x) _

@[simp] lemma comp_rawMap : (f ≫ g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _

lemma id_mapOs' (x : X) : (𝟙 X : X ⟶ X).mapOs' x x rfl = RingHom.id (X.Os x) :=
  id_mapOs x

lemma comp_mapOs' (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    (f ≫ g).mapOs' x z ((congrArg g h).trans i) =
      (f.mapOs' x y h).comp (g.mapOs' y z i) := by
  subst y z; exact f.comp_mapOs g x

end Hom

variable (X)

lemma germOs_res {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s

lemma exists_germOs_eq {x : X} (a : X.Os x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)), X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a

lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t := dite_eq_left hx

lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ X.rawOf_apply t hy⟩

lemma germOs_ext {U : X.Opens} {s t : Γ(X, U)}
    (h : ∀ y hy, X.germOs U y hy s = X.germOs U y hy t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h

lemma exists_regAt {x : X} (a : X.Os x) : ∃ s : X.Raw, X.RegAt x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.exists_germOs_eq a
  exact ⟨_, X.regOn_rawOf U t x hx, X.rawOf_apply t hx⟩

variable {X} {x : X} {s t : X.Raw}

lemma RegAt.eventually (h : X.RegAt x s) : ∀ᶠ y in 𝓝 x, X.RegAt y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩

lemma RegAt.exists_mem (h : X.RegAt x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.germOs U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, op⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, op⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩

lemma RegAt.congr (h : X.RegAt x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) : X.RegAt x t := by
  obtain ⟨U, hx, hU, a, ha⟩ := h.exists_mem e
  exact ⟨U, hx, a, fun y hy ↦ (hU y hy).symm.trans (ha y hy)⟩

lemma RegAt.eventuallyEq (hs : X.RegAt x s) (ht : X.RegAt x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.germOs_res i y hy, ← X.germOs_res j y hy, h']

lemma RegOn.exists_section {U : X.Opens} (h : X.RegOn U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.germOs U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦
    le_iSup V (⟨y,hy⟩ : U) (hx ⟨y,hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let x : U := ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm

def RegOn.sectionOf {U : X.Opens} (h : X.RegOn U s) : Γ(X, U) :=
  h.exists_section.choose

@[simp] 
lemma RegOn.germOs_sectionOf {U : X.Opens} (h : X.RegOn U s) (y : X) (hy : y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy

lemma RegAt.map (x : X) {s : Y.Raw} (h : Y.RegAt (f x) s) : X.RegAt x (f.rawMap s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [f.rawMap_apply, ha (f y) hy]
    erw [f.mapOs_germOs]⟩

lemma RegOn.map {U : Set Y} {s : Y.Raw} (h : Y.RegOn U s) :
    X.RegOn (f ⁻¹' U) (f.rawMap s) :=
  fun x hx ↦ (h (f x) hx).map f x

lemma RegOn.mono {U V : Set X} (h : X.RegOn U s) (le : V ⊆ U) : X.RegOn V s :=
  fun y hy ↦ h y (le hy)

lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩

lemma RegAt.exists₂ (hs : X.RegAt x s) (ht : X.RegAt x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.germOs U y hy a) ∧ ∀ y hy, t y = X.germOs U y hy b := by
  obtain ⟨U, hx, h, a, ha⟩ := hs.exists_mem ht.eventually
  have h : X.RegOn U t := h
  exact ⟨U, hx, a, h.sectionOf, ha, fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩

variable {U : Set X}

lemma RegAt.neg (hs : X.RegAt x s) : X.RegAt x (-s) := by
  obtain ⟨U, hx, a, ha⟩ := hs
  exact ⟨U, hx, -a, fun y hy ↦ by rw [Pi.neg_apply, ha y hy, map_neg]⟩

lemma RegOn.neg (hs : X.RegOn U s) : X.RegOn U (-s) := fun y hy ↦ (hs y hy).neg

lemma RegAt.add (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s + t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a + b, fun y hy ↦ by rw [Pi.add_apply, ha y hy, hb y hy, map_add]⟩

lemma RegOn.add (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s + t) :=
  fun y hy ↦ (hs y hy).add (ht y hy)

lemma RegAt.sub (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s - t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a - b, fun y hy ↦ by rw [Pi.sub_apply, ha y hy, hb y hy, map_sub]⟩

lemma RegOn.sub (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s - t) :=
  fun y hy ↦ (hs y hy).sub (ht y hy)

lemma RegAt.mul (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a * b, fun y hy ↦ by rw [Pi.mul_apply, ha y hy, hb y hy, map_mul]⟩

lemma RegOn.mul (hs : X.RegOn U s) (ht : X.RegOn U t) : X.RegOn U (s * t) :=
  fun y hy ↦ (hs y hy).mul (ht y hy)

variable (X)

@[simp] lemma regAt_zero (x : X) : X.RegAt x 0 :=
  ⟨⊤, trivial, 0, fun _ _ ↦ (map_zero _).symm⟩

@[simp] lemma regAt_one (x : X) : X.RegAt x 1 :=
  ⟨⊤, trivial, 1, fun _ _ ↦ (map_one _).symm⟩

@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y

@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y

def regAtSubring (x : X) : Subring X.Raw := {
  carrier := {s | X.RegAt x s}
  zero_mem' := X.regAt_zero x
  one_mem' := X.regAt_one x
  , add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  neg_mem' := RegAt.neg }

def regOnSubring (U : Set X) : Subring X.Raw := {
  carrier := {s | X.RegOn U s}
  zero_mem' := X.regOn_zero U
  one_mem' := X.regOn_one U
  , add_mem' := RegOn.add
  mul_mem' := RegOn.mul
  neg_mem' := RegOn.neg }

variable {X}

lemma mem_regAtSubring : s ∈ X.regAtSubring x ↔ X.RegAt x s := .rfl
lemma mem_regOnSubring : s ∈ X.regOnSubring U ↔ X.RegOn U s := .rfl

lemma RegAt.exists_inv (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∃ t, X.RegAt x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨t, ht, rfl⟩ := X.exists_regAt a
  exact ⟨t, ht, (h.mul ht).eventuallyEq (X.regAt_one x) ha⟩

lemma RegAt.eventually_isUnit (h : X.RegAt x s) (u : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨t, _, ht⟩ := h.exists_inv u
  exact ht.mono fun _ e ↦ isUnit_iff_exists_inv.mpr ⟨_, e⟩

lemma RegAt.of_mul (h : X.RegAt x (s * t)) (hs : X.RegAt x s) (u : IsUnit (s x)) :
    X.RegAt x t := by
  obtain ⟨a, ha, e⟩ := hs.exists_inv u
  refine (ha.mul h).congr (e.mono fun y hy ↦ ?_)
  change a y * (s y * t y) = _
  rw [← mul_assoc, mul_comm _ (s y), hy, one_mul]

lemma RegAt.units_inv {s : X.Rawˣ} (h : X.RegAt x ↑s) : X.RegAt x ↑(s⁻¹) :=
  RegAt.of_mul (by rw [Units.mul_inv]; apply regAt_one) h
    (s.isUnit.map (Pi.evalRingHom X.Os x))

lemma RegOn.units_inv {s : X.Rawˣ} (h : X.RegOn U ↑s) : X.RegOn U ↑(s⁻¹) :=
  fun y hy ↦ (h y hy).units_inv

end AlgebraicGeometry.Scheme

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Point.Local
section

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
where x lives. We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)

/-- The tautological local point at y, valued in its stalk. -/
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩

instance (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))

lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this

lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- Support of a point valued in a local ring. -/
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl

@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint

lemma support_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f := CommRingCat.ofHom f))

lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous

lemma specializes_support_map (x : X.pt A) (f : A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _

/-- Evaluation on the stalk. -/
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

instance (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom

/-- Evaluation at a specified stalk, mitigating casts. -/
def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs

lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl

instance (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance

@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)

@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x

lemma eq_of_evalOs' (x x' : X.pt A) (y : X) (h : x.support = y) (h' : x'.support = y)
    (e : x.evalOs' y h = x'.evalOs' y h') : x = x' := by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))

@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)

@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)

lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _

lemma evalOs_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support) :=
  evalOs'_pt f x _ _ rfl rfl

lemma evalOs'_map (x : X.pt A) (f : A →+* B) (y : X)
    (h : x.support = y) (k : (x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h) := by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs', ← map_map, ptOs_map_evalOs']

/-- Evaluation of raw functions. -/
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

lemma eval_def (x : X.pt A) (s : X.Raw) : x.eval s = x.evalOs (s x.support) := rfl

lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl

lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl

lemma eval_map_of_support_eq (x : X.pt A) (f : A →+* B) (s : X.Raw)
    (k : (x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s) := by
  rw [eval_def' _ _ k, x.evalOs'_map f _ rfl]
  rfl

lemma eval_map (x : X.pt A) (f : A →+* B) [IsLocalHom f] (s : X.Raw) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)

@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]

lemma eq_of_eval_reg (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, X.RegAt x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs

lemma eq_of_eval (x x' : X.pt A) (h : x.support = x'.support)
    (e : ∀ s : X.Raw, x.eval s = x'.eval s) : x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)

/-- Lift along an open immersion. -/
def lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩

@[simp] lemma pt_lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)

lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩

def restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) : U.toScheme.pt A :=
  x.lift U.ι (by rwa [U.range_ι])

@[simp] lemma pt_restrict (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) :
    U.ι.pt (x.restrict U h) = x :=
  x.pt_lift _ _

end pt

lemma Hom.ext_ptOs (f g : X ⟶ Y) (h : ∀ x : X, f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply, X.germOs_res]
  have h' : f x ∈ U := by rw [hb]; exact hx
  let t := Y.rawOf U s
  have H : (f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t := by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt, pt.eval_pt, pt.eval_ptOs, pt.eval_ptOs, Hom.rawMap_apply,
    Hom.rawMap_apply, Y.rawOf_apply s h', Y.rawOf_apply s hx,
    Hom.mapOs_germOs, Hom.mapOs_germOs] at H
  exact H

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = g.pt x) :
    f = g :=
  f.ext_ptOs g (fun _ => h _)

lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (x : X.pt A), f.pt x = g.pt x) : f = g :=
  f.ext_local_pt g h

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Sp

/-- Raw function on affine space defined by an element of its ring. -/
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom

lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl

/-- Global section defined by an element of R, via ΓSpecIso. -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl

lemma raw_injective : Function.Injective (raw : R → _) := by
  intro r s h
  apply global.injective
  apply (Sp R).germOs_ext
  intro x hx
  rw [← raw_eq_germ, ← raw_eq_germ, h]

lemma exists_raw (s : (Sp R).Raw) (hs : (Sp R).RegOn Set.univ s) : ∃ r, raw r = s := by
  obtain ⟨t, ht⟩ := Scheme.RegOn.exists_section (U := ⊤) hs
  obtain ⟨r, rfl⟩ := global.surjective t
  exact ⟨r, funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩

lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩

@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl

end Sp

namespace Scheme.Hom

/-- Pull back elements of the affine coordinate ring as raw functions. -/
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw

lemma spCoord_def (f : X ⟶ Sp R) (r : R) :
    f.spCoord r = f.rawMap (Sp.raw r) := rfl

lemma regAt_spCoord (f : X ⟶ Sp R) (r : R) (x : X) : X.RegAt x (f.spCoord r) :=
  (Sp.regAt_raw r (f x)).map f x

@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)

lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)

lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    (f ≫ g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl

lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    (f ≫ Sp.map g).spCoord a = f.spCoord (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]

lemma ext_spCoord (f g : X ⟶ Sp R) (h : ∀ r, f.spCoord r = g.spCoord r) : f = g := by
  apply ext_local_pt
  intro A _ _ x
  refine Sp.ptEquiv.injective (RingHom.ext fun r => ?_)
  change (f.pt x).toRingHom r = _
  rw [← eval_spCoord, h, eval_spCoord]; rfl

lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]

lemma exists_spCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, f.spCoord = r := by
  have h' (a : R) : ∃ s, X.toSpecΓ.spCoord s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective X.toSpecΓ.spCoord := by
    intro s t e
    apply X.germOs_ext
    intro x _
    rw [← spCoord_toSpecΓ, ← spCoord_toSpecΓ, e]
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩

def ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose

@[simp] lemma spCoord_ofSpCoord (r : R →+* X.Raw) (h : ∀ a, X.RegOn Set.univ (r a)) :
    (ofSpCoord r h).spCoord = r :=
  (exists_spCoord r h).choose_spec

end Scheme.Hom

namespace Scheme.pt

lemma pt_hom (x : X.pt A) (f : A →+* B) : x.hom.pt (Sp.pt f) = x.map f := rfl

lemma pt_hom_id (x : X.pt A) : x.hom.pt (Sp.pt (RingHom.id A)) = x :=
  x.map_id

variable [IsLocalRing A] [IsLocalRing B]

lemma eval_map_of_reg (x : X.pt A) (f : A →+* B)
    (s : X.Raw) (hs : X.RegAt x.support s) :
    (x.map f).eval s = f (x.eval s) := by
  have hs' : (Sp A).RegOn Set.univ (x.hom.rawMap s) := by
    obtain ⟨U, hU, h⟩ := hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a, ha⟩ := Sp.exists_raw _ hs'
  have hx : x.eval s = a := calc
    _ = (x.hom.pt (Sp.pt (RingHom.id A))).eval s := by rw [pt_hom_id]
    _ = _ := by rw [eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]; rfl
  rw [hx, ← pt_hom, eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]

end Scheme.pt

end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs
section

/-! # Local coordinates, ring definitions

AG foundation. Parameters in the smooth sense (not necessarily vanishing).
The coordinates need not be global coordinates: the map to affine space
is required to be formally smooth (formally étale for a full chart).
-/

section
noncomputable section

open scoped TensorProduct
open scoped KaehlerDifferential

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

/-- A (incomplete) smooth coordinate system for `f`. -/
def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth

/-- A full étale coordinate system for `f`. -/
def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale

/-- Relative dimension, for formally smooth essentially finite type maps to a local ring.
Only intended in settings with a well-defined rank. -/
def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]

end RingHom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
section

/-! # Local coordinate systems and smoothness

AG foundation; predicates at a point. Based on fp + formal smoothness
and fp + formal étaleness; globally prefer `AlgebraicGeometry.Smooth`
and `AlgebraicGeometry.Etale`.
-/

section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Locally of finite presentation at a point. -/
def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

/-- Smooth at a point. -/
structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth

/-- Étale at a point. -/
structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale

/-- Smoothness with a (possibly incomplete) relative coordinate system. -/
structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z

/-- Smoothness with a full relative coordinate system. -/
structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z

/-- Relative dimension (used at smooth points). -/
def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.mapOs x).rdim

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
section

/-! # Smooth coordinates, formal algebra

Using infinitesimal lifting to reason about relative coordinate systems
at the level of rings. We also use `UnramCoord` for the uniqueness property.
A `FormalChart` asserts both `FormalCoord` and `UnramCoord`.

`FormalCoord.lift` works for any nilpotent thickening; `UnramCoord.ext`
gives uniqueness. Conversely `FormalCoord.of_lift`, `UnramCoord.of_ext`
require only square-zero extensions of the given ring itself.

`FormalCoord.comp` etc.: argument order follows `FormallySmooth.comp`
(first hypothesis for the first hom, then the second). Also
`FormalCoord.postcomp` (second factor just formally smooth),
`FormalCoord.precomp` (first factor just formally smooth),
`FormalCoord.of_comp` (first factor has uniqueness for some coordinates).
-/

section
noncomputable section

namespace RingHom

universe u v w

open Function

variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}

lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm

lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1

lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2

lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩

lemma FormallyEtale.id (R : Type*) [CommRing R] : (RingHom.id R).FormallyEtale :=
  .of_bijective bijective_id

lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)

lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B

lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩

lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)

-- Self-thickening tests via the same universal square-zero extensions as Mathlib's
-- Algebra.FormallySmooth.of_comp_surjective,
-- Algebra.FormallyUnramified.iff_comp_injective_of_small.

lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))

lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))

variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial

/-- Coordinates distinguishing infinitesimally close points. -/
def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified

lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff

lemma FormalChart.formalCoord (h : f.FormalChart z) : f.FormalCoord z :=
  (formalChart_iff.mp h).1

lemma FormalChart.unramCoord (h : f.FormalChart z) : f.UnramCoord z :=
  (formalChart_iff.mp h).2

lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h

lemma FormalChart.formallySmooth (h : f.FormalChart z) : f.FormallySmooth :=
  h.formalCoord.formallySmooth

lemma FormalCoord.lift (hf : f.FormalCoord z)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f)
    (v : ι → B) (hv : ∀ i, p (v i) = a (z i)) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r ∧ ∀ i, b (z i) = v i := by
  obtain ⟨b, hp, hb⟩ := FormallySmooth.lift hf surj nilp
    (r := eval₂Hom r v) (a := a) (by rw [comp_eval₂Hom, comp_eval₂Hom, h, funext hv])
  refine ⟨b, hp, RingHom.ext fun x ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hb (MvPolynomial.C x)
  · simpa using RingHom.congr_fun hb (X i)

lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])

lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i

lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))

lemma FormalCoord.restrict (h : f.FormalCoord z) {e : κ → ι} (he : Injective e) :
    f.FormalCoord (z ∘ e) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  choose w hw using fun i ↦ surj (z i)
  obtain ⟨b, hp, hb, hz⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr (extend e v w) (by
    intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact hv j
    · rw [extend_apply' _ _ _ hi]
      exact hw i)
  exact ⟨b, hp, hb, fun j ↦ (hz (e j)).trans (he.extend_apply _ _ _)⟩

lemma UnramCoord.mono (h : f.UnramCoord z) {w : κ → A}
    (hw : Set.range z ⊆ Set.range w) : f.UnramCoord w := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab fun i ↦ ?_
  obtain ⟨j, hj⟩ := hw ⟨i, rfl⟩
  rw [← hj, he]

lemma FormalChart.reindex (h : f.FormalChart z) (e : κ ≃ ι) :
    f.FormalChart (z ∘ e) :=
  formalChart_iff.mpr ⟨h.formalCoord.restrict e.injective, h.unramCoord.mono
    (by rw [e.surjective.range_comp])⟩

lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩

lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab

lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩

lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]

lemma formalChart_X (R ι : Type*) [CommRing R] :
    (algebraMap R (MvPolynomial ι R)).FormalChart X := by
  have : eval₂Hom (algebraMap R (MvPolynomial ι R)) X = RingHom.id _ :=
    ringHom_ext (fun x ↦ eval₂Hom_C _ _ x) (by simp)
  rw [FormalChart, this]
  exact .id _

lemma FormalCoord.comp (hf : f.FormalCoord z) (hg : g.FormalCoord t) :
    (g.comp f).FormalCoord (Sum.elim (g ∘ z) t) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, ha, ha', hz⟩ := hf.lift surj ⟨2, sq⟩ hr (v ∘ Sum.inl) (fun i ↦ hv (.inl i))
  obtain ⟨b, hp, hb, ht⟩ := hg.lift surj ⟨2, sq⟩ (a := RingHom.id _) ha
    (v ∘ Sum.inr) (fun j ↦ hv (.inr j))
  refine ⟨b, hp, by rw [← RingHom.comp_assoc, hb, ha'], fun i ↦ ?_⟩
  cases i with
  | inl i => exact (RingHom.congr_fun hb (z i)).trans (hz i)
  | inr j => exact ht j

lemma UnramCoord.comp (hf : f.UnramCoord z) (hg : g.UnramCoord t) :
    (g.comp f).UnramCoord (Sum.elim (g ∘ z) t) := by
  refine of_ext fun D _ p sq a b ha hb hab he ↦ ?_
  refine hg.ext ⟨2, sq⟩ (ha.trans hb.symm) ?_ (fun j ↦ he (.inr j))
  exact hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb])
    hab (fun i ↦ he (.inl i))

lemma FormalChart.comp (hf : f.FormalChart z) (hg : g.FormalChart t) :
    (g.comp f).FormalChart (Sum.elim (g ∘ z) t) :=
  formalChart_iff.mpr ⟨hf.formalCoord.comp hg.formalCoord, hf.unramCoord.comp hg.unramCoord⟩

lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma UnramCoord.postcomp (hf : f.UnramCoord z) (hg : g.FormallyUnramified) :
    (g.comp f).UnramCoord (g ∘ z) := by
  unfold UnramCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyUnramified
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalCoord.precomp (hg : g.FormalCoord t) (hf : f.FormallySmooth) :
    (g.comp f).FormalCoord t :=
  ((formalCoord_empty (z := Empty.elim)).mpr hf |>.comp hg).restrict Sum.inr_injective

lemma UnramCoord.precomp (hg : g.UnramCoord t) (hf : f.FormallyUnramified) :
    (g.comp f).UnramCoord t := by
  apply ((hf.unramCoord Empty.elim).comp hg).mono
  rintro _ ⟨(_|i), rfl⟩
  · contradiction
  · exact ⟨i, rfl⟩

lemma FormalChart.precomp (hg : g.FormalChart t) (hf : f.FormallyEtale) :
    (g.comp f).FormalChart t :=
  formalChart_iff.mpr ⟨hg.formalCoord.precomp hf.formallySmooth,
    hg.unramCoord.precomp hf.formallyUnramified⟩

lemma FormalCoord.of_comp (h : (g.comp f).FormalCoord (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) (Sum.elim (r ∘ z) v)
    (Sum.rec (fun i ↦ RingHom.congr_fun hr (z i)) hv)
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl)
    hb (fun i ↦ ht (.inl i)), fun j ↦ ht (.inr j)⟩

lemma UnramCoord.of_comp (h : (g.comp f).UnramCoord (Sum.elim (g ∘ z) t)) :
    g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc])
    (Sum.rec (fun i ↦ RingHom.congr_fun hab (z i)) he)

lemma FormalChart.of_comp (h : (g.comp f).FormalChart (Sum.elim (g ∘ z) t))
    (hf : f.UnramCoord z) : g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_comp hf, h.unramCoord.of_comp⟩

lemma FormalCoord.of_precomp (h : (g.comp f).FormalCoord t) (hf : f.FormallyUnramified) :
    g.FormalCoord t := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, ht⟩ := h.lift surj ⟨2, sq⟩ (r := r.comp f) (a := RingHom.id _)
    (by rw [← RingHom.comp_assoc, hr]; rfl) v hv
  exact ⟨b, hp, hf.ext ⟨2, sq⟩ (by rw [← RingHom.comp_assoc, hp, hr]; rfl) hb, ht⟩

lemma UnramCoord.of_precomp (h : (g.comp f).UnramCoord t) : g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc]) he

lemma FormalChart.of_precomp (h : (g.comp f).FormalChart t) (hf : f.FormallyUnramified) :
    g.FormalChart t :=
  formalChart_iff.mpr ⟨h.formalCoord.of_precomp hf, h.unramCoord.of_precomp⟩

lemma FormalCoord.formallySmooth_of_comp (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallySmooth :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)

lemma UnramCoord.formallyUnramified_of_comp (h : (g.comp f).UnramCoord (g ∘ z)) :
    g.FormallyUnramified :=
  .of_comp (f := eval₂Hom f z) (by rw [comp_eval₂Hom]; exact h)

lemma FormalChart.formallyEtale_of_comp (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.UnramCoord z) : g.FormallyEtale :=
  .of_comp hf (by rw [comp_eval₂Hom]; exact h)

section Quotient

variable {w : κ → A}

/-- Killing some coordinates. -/
lemma FormalCoord.quotient (h : f.FormalCoord (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalCoord (g ∘ w) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  have hz (i) : g (z i) = 0 :=
    show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, hp, hr', he⟩ := h.lift surj ⟨2, sq⟩ hr (Sum.elim 0 v)
    (Sum.rec (fun i ↦ (map_zero p).trans (hz i).symm) hv)
  have ha : ker g ≤ ker a := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact he (.inl i)
  let b := g.liftOfSurjective hg ⟨a, ha⟩
  have hb : b.comp g = a := g.liftOfSurjective_comp ..
  exact ⟨b, (RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, hb, hp]; rfl),
    by rw [← RingHom.comp_assoc, hb, hr'], fun j ↦
      (RingHom.congr_fun hb (w j)).trans (he (.inr j))⟩

lemma UnramCoord.quotient (h : f.UnramCoord (Sum.elim z w))
    (hg : g.FormallyUnramified) (hz : ∀ i, g (z i) = 0) :
    (g.comp f).UnramCoord (g ∘ w) := by
  refine of_ext fun D _ p sq a b ha hb hab hw ↦ ?_
  refine (h.postcomp hg).ext ⟨2, sq⟩ (ha.trans hb.symm) hab (Sum.rec (fun i ↦ ?_) hw)
  simp [hz]

lemma FormalChart.quotient (h : f.FormalChart (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalChart (g ∘ w) :=
  formalChart_iff.mpr ⟨h.formalCoord.quotient hg hk, h.unramCoord.quotient (.of_surjective hg)
    fun i ↦ show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩

lemma FormalCoord.formallySmooth_quotient (h : f.FormalCoord z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallySmooth := by
  have hh : f.FormalCoord (Sum.elim z Empty.elim) := by
    convert h.restrict (Equiv.sumEmpty ι Empty).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalCoord_empty.mp (hh.quotient hg hk)

lemma FormalCoord.quotient_set (h : f.FormalCoord z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalCoord (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalCoord (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.restrict (Equiv.Set.sumCompl s).injective using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])

lemma FormalChart.formallyEtale_quotient (h : f.FormalChart z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallyEtale := by
  have hh : f.FormalChart (Sum.elim z Empty.elim) := by
    convert h.reindex (Equiv.sumEmpty ι Empty) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalChart_empty.mp (hh.quotient hg hk)

lemma FormalChart.quotient_set (h : f.FormalChart z) {s : Set ι}
    (hg : Surjective g) (hk : ker g = Ideal.span (z '' s)) :
    (g.comp f).FormalChart (fun i : ↥(sᶜ) ↦ g (z i)) := by
  classical
  have hh : f.FormalChart (Sum.elim (s.domRestrict z) (sᶜ.domRestrict z)) := by
    convert h.reindex (Equiv.Set.sumCompl s) using 1
    exact funext (Sum.rec (fun _ ↦ rfl) (fun _ ↦ rfl))
  exact hh.quotient hg (by rw [Set.range_domRestrict, hk])

end Quotient

section BaseChange

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra R A]
  [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R S B] [IsScalarTower R A B]

lemma Algebra.IsPushout.exists_ringHom (H : Algebra.IsPushout R S A B)
    {a : S →+* C} {b : A →+* C} (hab : a.comp (algebraMap R S) = b.comp (algebraMap R A)) :
    ∃ c : B →+* C, c.comp (algebraMap S B) = a ∧ c.comp (algebraMap A B) = b := by
  let := (a.comp (algebraMap R S)).toAlgebra
  let x : S →ₐ[R] C := ⟨a, fun _ ↦ rfl⟩
  let y : A →ₐ[R] C := ⟨b, RingHom.congr_fun hab.symm⟩
  have h : ∀ i j, x i * y j = y j * x i := fun _ _ ↦ mul_comm ..
  exact ⟨(Algebra.pushoutDesc B x y h).toRingHom,
    RingHom.ext (Algebra.pushoutDesc_left B x y h), RingHom.ext (Algebra.pushoutDesc_right B x y h)⟩

lemma Algebra.IsPushout.ringHom_ext (H : Algebra.IsPushout R S A B)
    {a b : B →+* C} (h : a.comp (algebraMap S B) = b.comp (algebraMap S B))
    (h' : a.comp (algebraMap A B) = b.comp (algebraMap A B)) : a = b := by
  let := (b.comp (algebraMap R B)).toAlgebra
  have he : a.comp (algebraMap R B) = b.comp (algebraMap R B) := by
    rw [IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, h, RingHom.comp_assoc]
  let x : B →ₐ[R] C := ⟨a, RingHom.congr_fun he⟩
  let y : B →ₐ[R] C := ⟨b, fun _ ↦ rfl⟩
  have e : x = y := Algebra.IsPushout.algHom_ext (S := S) (R' := A) B
    (AlgHom.ext (RingHom.congr_fun h')) (AlgHom.ext (RingHom.congr_fun h))
  exact congrArg AlgHom.toRingHom e

lemma FormalCoord.baseChange (h : (algebraMap R A).FormalCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalCoord (algebraMap A B ∘ z) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨a, hp, ha, hz⟩ := h.lift surj ⟨2, sq⟩ (a := algebraMap A B)
    (r := r.comp (algebraMap R S))
    (by rw [← RingHom.comp_assoc, hr, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]) v hv
  obtain ⟨b, hb, hb'⟩ := Algebra.IsPushout.exists_ringHom H ha.symm
  refine ⟨b, Algebra.IsPushout.ringHom_ext H ?_ ?_, hb, fun i ↦
    (RingHom.congr_fun hb' (z i)).trans (hz i)⟩
  · rw [RingHom.comp_assoc, hb, hr]; rfl
  · rw [RingHom.comp_assoc, hb', hp]; rfl

lemma UnramCoord.baseChange (h : (algebraMap R A).UnramCoord z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).UnramCoord (algebraMap A B ∘ z) := by
  refine of_ext fun D _ p sq a b ha hb hab hz ↦ Algebra.IsPushout.ringHom_ext H hab
    (h.ext ⟨2, sq⟩ ?_ ?_ hz)
  · rw [← RingHom.comp_assoc, ha, ← RingHom.comp_assoc _ b, hb]
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq R S B, ← RingHom.comp_assoc, hab, RingHom.comp_assoc]

lemma FormalChart.baseChange (h : (algebraMap R A).FormalChart z)
    (H : Algebra.IsPushout R S A B) :
    (algebraMap S B).FormalChart (algebraMap A B ∘ z) :=
  formalChart_iff.mpr ⟨h.formalCoord.baseChange H, h.unramCoord.baseChange H⟩

end BaseChange

end RingHom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
section

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma locallyOfFinitePresentation_of_comp_ft (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g (f x) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ U from hxU)
  obtain ⟨W, hW, hxW, leW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, leW,
    RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
  rw [← CommRingCat.hom_comp]
  erw [f.appLE_comp_appLE]
  exact (f ≫ g).finitePresentation_appLE hU hW _

namespace Scheme.Hom

variable {x : X}

lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩

lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  letI : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _
      instHasRingHomPropertyLocallyOfFinitePresentationFinitePresentation
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)

lemma FPAt.eventually (h : f.FPAt x) : ∀ᶠ y in 𝓝 x, f.FPAt y := by
  obtain ⟨U, hx, hU⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun y hy ↦ ⟨U, hy, hU⟩

lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation (V.ι ≫ f) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance

lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : (f ≫ g).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation (f.resLE U V leV ≫ U.ι) := by rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance

lemma FPAt.of_comp_ft (h : (f ≫ g).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType (U.ι ≫ g)] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) (U.ι ≫ g)
  refine ⟨V, hxV, ?_⟩
  rw [← f.resLE_comp_ι leV]
  infer_instance

lemma FPAt.of_comp (h : (f ≫ g).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx

lemma FPAt.of_open (h : (f ≫ g).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  rw [← Category.assoc] at hU
  refine ⟨(U.ι ≫ f).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [← isoOpensRange_inv_comp, Category.assoc]
  infer_instance

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

lemma FPAt.baseChange (sq : IsPullback i f' f j) (hf : f.FPAt (i x')) :
    f'.FPAt x' := by
  obtain ⟨U, hx, hU⟩ := hf
  exact ⟨i ⁻¹ᵁ U, hx, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU⟩

lemma smoothAt (f : X ⟶ Y) [Smooth f] (x : X) : f.SmoothAt x :=
  ⟨f.fpAt x, mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x ∈ (⊤ : X.Opens) from trivial))⟩

lemma etaleAt (f : X ⟶ Y) [AlgebraicGeometry.Etale f] (x : X) : f.EtaleAt x :=
  ⟨f.fpAt x, RingHom.formallyEtale_iff.mpr
    ⟨(f.smoothAt x).formal, FormallyUnramified.stalkMap _ _⟩⟩

lemma EtaleAt.smoothAt (h : f.EtaleAt x) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩

lemma smooth_iff_forall_smoothAt : Smooth f ↔ ∀ x, f.SmoothAt x := by
  refine ⟨fun _ ↦ f.smoothAt, fun h ↦ ?_⟩
  have := fp_iff_forall_fpAt.mpr (fun x ↦ (h x).fpAt)
  exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).formal)

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Coord.smoothAt (h : f.Coord x z) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩

lemma Chart.coord (h : f.Chart x z) : f.Coord x z :=
  ⟨h.fpAt, h.formal.formalCoord⟩

lemma Chart.smoothAt (h : f.Chart x z) : f.SmoothAt x :=
  h.coord.smoothAt

lemma Coord.restrict (h : f.Coord x z) {e : κ → ι} (he : Function.Injective e) :
    f.Coord x (z ∘ e) :=
  ⟨h.fpAt, h.formal.restrict he⟩

lemma Chart.reindex (h : f.Chart x z) (e : κ ≃ ι) : f.Chart x (z ∘ e) :=
  ⟨h.fpAt, h.formal.reindex e⟩

lemma coord_empty [IsEmpty ι] : f.Coord x z ↔ f.SmoothAt x :=
  ⟨Coord.smoothAt, fun h ↦ ⟨h.fpAt, RingHom.formalCoord_empty.mpr h.formal⟩⟩

lemma chart_empty [IsEmpty ι] : f.Chart x z ↔ f.EtaleAt x :=
  ⟨fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mp h.formal⟩,
   fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mpr h.formal⟩⟩

lemma SmoothAt.comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma SmoothAt.of_comp (h : (f ≫ g).SmoothAt x) (hg : g.EtaleAt (f x)) :
    f.SmoothAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩

lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma Coord.postcomp (hf : f.Coord x z) (hg : g.SmoothAt (f x)) :
    (f ≫ g).Coord x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩

lemma Coord.precomp (hg : g.Coord (f x) t) (hf : f.SmoothAt x) :
    (f ≫ g).Coord x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩

lemma Coord.of_comp (h : (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩

lemma Coord.of_postcomp (h : (f ≫ g).Coord x z) (hg : g.EtaleAt (f x)) :
    f.Coord x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩

lemma Coord.smoothAt_of_comp (h : (f ≫ g).Coord x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.SmoothAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallySmooth_of_comp hg.formal.unramCoord⟩

lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    (f ≫ g).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma EtaleAt.of_comp (h : (f ≫ g).EtaleAt x) (hg : g.EtaleAt (f x)) :
    f.EtaleAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩

lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma Chart.postcomp (hf : f.Chart x z) (hg : g.EtaleAt (f x)) :
    (f ≫ g).Chart x z :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hf.formal.precomp hg.formal⟩

lemma Chart.precomp (hg : g.Chart (f x) t) (hf : f.EtaleAt x) :
    (f ≫ g).Chart x (f.mapOs x ∘ t) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.postcomp hf.formal⟩

lemma Chart.of_comp (h : (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z))
    (hg : g.Chart (f x) t) : f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_comp hg.formal.unramCoord⟩

lemma Chart.of_postcomp (h : (f ≫ g).Chart x z) (hg : g.EtaleAt (f x)) :
    f.Chart x z := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.of_precomp hg.formal.formallyUnramified⟩

lemma Chart.etaleAt_of_comp (h : (f ≫ g).Chart x (f.mapOs x ∘ t))
    (hg : g.Chart (f x) t) : f.EtaleAt x := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_comp hg.fpAt, hr.formallyEtale_of_comp hg.formal.unramCoord⟩

section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}

lemma RingHom.FormalCoord.of_postcomp_bijective
    (h : (b.comp a).FormalCoord (b ∘ w)) (hb : Function.Bijective b) : a.FormalCoord w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)

lemma RingHom.FormalChart.of_postcomp_bijective
    (h : (b.comp a).FormalChart (b ∘ w)) (hb : Function.Bijective b) : a.FormalChart w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)

end

private lemma bijective_stalk_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

lemma Coord.of_open (h : (f ≫ g).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, RingHom.FormalCoord.of_postcomp_bijective hr (bijective_stalk_open ..)⟩

lemma SmoothAt.of_open (h : (f ≫ g).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))

lemma Chart.of_open (h : (f ≫ g).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, RingHom.FormalChart.of_postcomp_bijective hr (bijective_stalk_open ..)⟩

lemma EtaleAt.of_open (h : (f ≫ g).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))

lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ (U.ι ≫ f).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ (U.ι ≫ f).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩

lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩

lemma SmoothAt.baseChange (sq : IsPullback i f' f j) (hf : f.SmoothAt (i x')) :
    f'.SmoothAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : Smooth ((i ⁻¹ᵁ U).ι ≫ f') := MorphismProperty.of_isPullback (P := @Smooth)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (smoothAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs
    (hV : IsAffineOpen V) (hx : x ∈ V) : (X.germOs V x hx).FormallyEtale := by
  let := (X.germOs V x hx).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact RingHom.FormallyEtale.localization (R := Γ(X, V)) (A := X.Os x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

lemma comp_germOs_appLE (f : X ⟶ Y) (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.mapOs x).comp (Y.germOs U (f x) (e hx)) =
      (X.germOs V x hx).comp (f.appLE U V e).hom :=
  RingHom.ext fun a ↦ (f.mapOs_germOs _ _ _ _).trans
    (X.germOs_res (CategoryTheory.homOfLE e) x hx (f.app U a)).symm

lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩

lemma formallyUnramified_mapOs_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V e).hom.toAlgebra
    (f.mapOs x).FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  let := (X.germOs V x hx).toAlgebra
  let := ((X.germOs V x hx).comp (f.appLE U V e).hom).toAlgebra
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsScalarTower Γ(Y, U) Γ(X, V) (X.Os x) := .of_algebraMap_eq' rfl
  refine Iff.trans (b := ((f.mapOs x).comp (Y.germOs U (f x) (e hx))).FormallyUnramified)
    ⟨(AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs hU _).formallyUnramified.comp, .of_comp⟩ ?_
  rw [comp_germOs_appLE f e hx]
  exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
    p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y, U))

lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)

lemma eventually_formallyUnramified_mapOs [LocallyOfFiniteType f]
    (h : (f.mapOs x).FormallyUnramified) :
    ∀ᶠ y in 𝓝 x, (f.mapOs y).FormallyUnramified := by
  obtain ⟨U, V, hU, hV, e, hx⟩ := f.exists_affine_pair_nhds x
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have op : IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)) :=
    Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
    ⟨⟨x, hx⟩, (formallyUnramified_mapOs_iff hU hV e hx).mp h, rfl⟩)
  rintro _ ⟨⟨y, hy⟩, h', rfl⟩
  exact (formallyUnramified_mapOs_iff hU hV e hy).mpr h'

end affine

lemma etaleAt_iff :
    f.EtaleAt x ↔ f.SmoothAt x ∧ (f.mapOs x).FormallyUnramified :=
  ⟨fun h ↦ ⟨h.smoothAt, h.formal.formallyUnramified⟩,
    fun ⟨s, u⟩ ↦ ⟨s.fpAt, RingHom.formallyEtale_iff.mpr ⟨s.formal, u⟩⟩⟩

lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _

lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  letI : CommRing (U.toScheme.Os ⟨x,hx⟩) := Scheme.instCommRingOs U.toScheme ⟨x,hx⟩
  have atU : ((U.ι ≫ f).mapOs ⟨x, hx⟩).FormallyUnramified := ((U.ι.etaleAt ⟨x, hx⟩).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)

lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩

lemma EtaleAt.baseChange (sq : IsPullback i f' f j) (hf : f.EtaleAt (i x')) :
    f'.EtaleAt x' := by
  obtain ⟨U, hx, hU⟩ := hf.nhds
  have : AlgebraicGeometry.Etale ((i ⁻¹ᵁ U).ι ≫ f') :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((isPullback_morphismRestrict i U).paste_vert sq) hU
  exact (etaleAt ((i ⁻¹ᵁ U).ι ≫ f') ⟨x', hx⟩).of_open

lemma FPAt.essFiniteType (h : f.FPAt x) : (f.mapOs x).EssFiniteType := by
  obtain ⟨U, hx, hU⟩ := h
  letI : CommRing (U.toScheme.Os ⟨x,hx⟩) := Scheme.instCommRingOs U.toScheme ⟨x,hx⟩
  letI : IsIso (U.ι.stalkMap ⟨x, hx⟩) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι ⟨x, hx⟩
  refine (RingHom.EssFiniteType.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι ⟨x, hx⟩)) (U.ι.stalkMap ⟨x, hx⟩)).mp ?_
  have : ((U.ι ≫ f).mapOs ⟨x, hx⟩).EssFiniteType := LocallyOfFiniteType.stalkMap _ _
  erw [comp_mapOs] at this
  exact this

lemma SmoothAt.flat (h : f.SmoothAt x) : (f.mapOs x).Flat := by
  obtain ⟨U, hx, hU⟩ := h.nhds
  letI : CommRing (U.toScheme.Os ⟨x,hx⟩) := Scheme.instCommRingOs U.toScheme ⟨x,hx⟩
  letI : IsIso (U.ι.stalkMap ⟨x, hx⟩) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap U.ι ⟨x, hx⟩
  refine (RingHom.Flat.respectsIso.cancel_right_isIso
    (f.stalkMap (U.ι ⟨x, hx⟩)) (U.ι.stalkMap ⟨x, hx⟩)).mp ?_
  have : ((U.ι ≫ f).mapOs ⟨x, hx⟩).Flat := Flat.stalkMap _ _
  erw [comp_mapOs] at this
  exact this

end Scheme.Hom

end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Point.SFT
section

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

/-- Separated and of finite type. -/
class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

lemma isSFT_iff (f : X ⟶ S) :
    IsSFT f ↔ IsSeparated f ∧ QuasiCompact f ∧ LocallyOfFiniteType f :=
  ⟨fun h => ⟨h.toIsSeparated, h.toQuasiCompact, h.toLocallyOfFiniteType⟩,
    fun ⟨a,b,c⟩ => @IsSFT.mk _ _ _ a b c⟩

lemma isSFT_eq : @IsSFT =
    (@IsSeparated ⊓ (@QuasiCompact ⊓ @LocallyOfFiniteType) :
      MorphismProperty Scheme) := by
  ext X Y f
  exact isSFT_iff f

instance : MorphismProperty.IsMultiplicative @IsSFT := by
  rw [isSFT_eq]
  letI : MorphismProperty.IsMultiplicative (@QuasiCompact ⊓ @LocallyOfFiniteType : MorphismProperty Scheme) := MorphismProperty.IsMultiplicative.inf
  exact MorphismProperty.IsMultiplicative.inf

instance : MorphismProperty.IsStableUnderBaseChange @IsSFT := by
  rw [isSFT_eq]
  letI : MorphismProperty.IsStableUnderBaseChange (@QuasiCompact ⊓ @LocallyOfFiniteType : MorphismProperty Scheme) := MorphismProperty.IsStableUnderBaseChange.inf
  exact MorphismProperty.IsStableUnderBaseChange.inf

instance : IsZariskiLocalAtTarget @IsSFT := by
  rw [isSFT_eq]
  letI : IsZariskiLocalAtTarget @LocallyOfFiniteType :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget _ _
      instHasRingHomPropertyLocallyOfFiniteTypeFiniteType
  letI : IsZariskiLocalAtTarget @QuasiCompact :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  letI : IsZariskiLocalAtTarget (@QuasiCompact ⊓ @LocallyOfFiniteType : MorphismProperty Scheme) := MorphismProperty.IsLocalAtTarget.inf _ _
  exact MorphismProperty.IsLocalAtTarget.inf _ _

instance : IsSFT (𝟙 S) where

instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT f] [IsSFT g] : IsSFT (f ≫ g) :=
  @IsSFT.mk _ _ _ inferInstance inferInstance inferInstance

instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT f] : IsSFT (pullback.snd f g) :=
  @IsSFT.mk _ _ _ inferInstance inferInstance inferInstance

instance (f : X ⟶ S) (g : Y ⟶ S) [IsSFT g] : IsSFT (pullback.fst f g) :=
  @IsSFT.mk _ _ _ inferInstance inferInstance inferInstance

lemma IsSFT.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSFT (f ≫ g)]
    [QuasiSeparated g] : IsSFT f where
  toIsSeparated := IsSeparated.of_comp f g
  toQuasiCompact := QuasiCompact.of_comp f g
  toLocallyOfFiniteType := locallyOfFiniteType_of_comp f g

/-- Point over a base point. -/
abbrev Scheme.Hom.fiberPt (π : X ⟶ S) (s : S.pt R) :=
  {x : X.pt R // π.pt x = s}

/-- Separated schemes of finite type over S. -/
structure SFT (S : Scheme.{u}) where
  X : Scheme.{u}
  π : X ⟶ S
  [sft : IsSFT π]

abbrev SchFT (R : Type u) [CommRing R] := SFT (Sp R)

namespace SFT

instance fieldb564p0 : OAI.projectionType (@sft) := @sft

/-- Point of an SFT scheme over a base point. -/
abbrev pt (A : SFT S) (s : S.pt R) := A.π.fiberPt s

structure Hom (A B : SFT S) where
  hom : A.X ⟶ B.X
  over : hom ≫ B.π = A.π

variable {A B C : SFT S}

lemma Hom.ext' (f g : Hom A B) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (SFT S) where
  Hom := Hom
  id A := ⟨𝟙 A.X, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc,g.over,f.over]⟩
  id_comp f := Hom.ext' _ _ (Category.id_comp _)
  comp_id f := Hom.ext' _ _ (Category.comp_id _)
  assoc f g h := Hom.ext' _ _ (Category.assoc _ _ _)

lemma Hom.ext {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext' f g h

@[simp] lemma id_hom : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl
@[simp] lemma comp_hom (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp] alias projb564p1 := Hom.over

instance (f : A ⟶ B) : IsSFT f.hom :=
  have : IsSFT (f.hom ≫ B.π) := f.over.symm ▸ A.sft
  IsSFT.of_comp _ B.π

variable {s : S.pt R}

@[simp] lemma Hom.pt_over (f : A ⟶ B) (x : A.X.pt R) :
    B.π.pt (f.hom.pt x) = A.π.pt x := by
  rw [← Scheme.pt.pt_comp, f.over]

def Hom.pt (f : A ⟶ B) (x : A.pt s) : B.pt s :=
  ⟨f.hom.pt x.val, by rw [f.pt_over]; exact x.property⟩

@[simp] lemma pt_id (x : A.pt s) : (𝟙 A : A ⟶ A).pt x = x :=
  Subtype.ext (Scheme.pt.pt_id _)

@[simp] lemma pt_comp (f : A ⟶ B) (g : B ⟶ C) (x : A.pt s) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_comp _ _ _)

lemma pt_val (f : A ⟶ B) (x : A.pt s) : (f.pt x).val = f.hom.pt x.val := rfl

def forget (S : Scheme.{u}) : SFT S ⥤ Scheme where
  obj := SFT.X
  map := Hom.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget S).Faithful := ⟨fun e => Hom.ext e⟩

instance (f : A ⟶ B) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso ((forget S).map f))

theorem isIso_of_hom (f : A ⟶ B) [IsIso f.hom] : IsIso f :=
  ⟨⟨⟨inv f.hom, by rw [← f.over, IsIso.inv_hom_id_assoc]⟩,
    Hom.ext (IsIso.hom_inv_id _), Hom.ext (IsIso.inv_hom_id _)⟩⟩

instance : (forget S).ReflectsIsomorphisms :=
  ⟨fun f h => @isIso_of_hom _ _ _ f h⟩

@[simp] lemma inv_hom (f : A ⟶ B) [IsIso f] : (inv f).hom = inv f.hom :=
  (forget S).map_inv f

def isoMk (e : A.X ≅ B.X) (he : e.hom ≫ B.π = A.π) : A ≅ B where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

lemma hom_inv_hom (e : A ≅ B) :
    e.hom.hom ≫ e.inv.hom = 𝟙 _ := by rw [← comp_hom, e.hom_inv_id, id_hom]

lemma inv_hom_hom (e : A ≅ B) :
    e.inv.hom ≫ e.hom.hom = 𝟙 _ := by rw [← comp_hom, e.inv_hom_id, id_hom]

@[simp] lemma hom_inv_pt (e : A ≅ B) (x : A.pt s) :
    e.inv.pt (e.hom.pt x) = x := by rw [← pt_comp, e.hom_inv_id, pt_id]

@[simp] lemma inv_hom_pt (e : A ≅ B) (x : B.pt s) :
    e.hom.pt (e.inv.pt x) = x := by rw [← pt_comp, e.inv_hom_id, pt_id]

end SFT

end AlgebraicGeometry

end
end
end
