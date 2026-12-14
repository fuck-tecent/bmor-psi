import Mathlib.Topology.IsLocalHomeomorph
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part011Finite
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part037PushCx
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part069DiagramRG
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part083GodExcision

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Topos.Pull
section

/-!
# Pulling coefficients back

An arrow is `IsPull` (cartesian) when it identifies the target coefficients
with the pullback of the source, tested as pointwise bijection on stalks.
We give its universal property: arrows `factor` when their bases do.
(With our directions this is really cocartesianness.)

We also construct pullback for `Coeffs` along a map of diagrams of sites.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory
variable {K L : Type*} [Ring K] [Ring L]

namespace Cx.Hom
variable {A : Cx} {B : Cx} (u : (OAI.NumberTheory.Transcendence.Cx.Hom (A) (B))) (hu : ∀ i, Function.Bijective (u.f i))

def binv (h : ∀ i, Function.Bijective (u.f i)) : (OAI.NumberTheory.Transcendence.Cx.Hom (B) (A)) where
  f i := (AddEquiv.ofBijective _ (h i)).symm.toAddMonoidHom
  comm {i j} e x := by
    let v k := AddEquiv.ofBijective _ (h k)
    apply (h j).1
    rw [← u.comm]
    change B.d e (v i ((v i).symm x)) = v j ((v j).symm (B.d e x))
    simp

@[simp] lemma binv_f_right (i) (x) : u.f i ((u.binv hu).f i x) = x :=
  (AddEquiv.ofBijective _ (hu i)).apply_symm_apply x

@[simp] lemma binv_f_left (i) (x) : (u.binv hu).f i (u.f i x) = x :=
  (AddEquiv.ofBijective _ (hu i)).symm_apply_apply x

@[simp] lemma comp_binv : u.comp (u.binv hu) = .id _ := by apply Cx.Hom.ext; intro i x; simp
@[simp] lemma binv_comp : (u.binv hu).comp u = .id _ := by apply Cx.Hom.ext; intro i x; simp

end Cx.Hom

section
variable {S : Site} {T : Site} {R : Site}

namespace CxSh

namespace Hom
variable {A : CxSh S} {B : CxSh S}
variable (u : A.Hom B) (hu : ∀ p i, Function.Bijective ((u.app p).f i))

/-- Inverse of a chain map of sheaf complexes, given bijectivity on stalks. -/
def binv (h : ∀ p i, Function.Bijective ((u.app p).f i)) : B.Hom A where
  app p := (u.app p).binv (h p)
  map i _ _ hs := (u.map i).reflect (fun p => (h p i).1) (by simpa)

@[simp] lemma binv_app (p) : (u.binv hu).app p = (u.app p).binv (hu p) := rfl
@[simp] lemma comp_binv : u.comp (u.binv hu) = .id _ := by apply CxSh.Hom.ext; intro p; simp
@[simp] lemma binv_comp : (u.binv hu).comp u = .id _ := by apply CxSh.Hom.ext; intro p; simp

end Hom

namespace Arrow

variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {u : A.Arrow B} {v w : B.Arrow C}

def IsPull (u : A.Arrow B) : Prop :=
  ∀ p i, Function.Bijective ((u.app p).f i)

@[simp] lemma isPull_id : (id A).IsPull := fun _ _ => Function.bijective_id

lemma IsPull.comp (hv : v.IsPull) (hu : u.IsPull) : (v.comp u).IsPull :=
  fun p i => (hv p i).comp (hu (v.base p) i)

lemma IsPull.of_comp (hu : u.IsPull) (h : (v.comp u).IsPull) : v.IsPull :=
  fun p i => ((hu (v.base p) i).of_comp_iff _).mp (h p i)

lemma app_heq_of_eq {u v : A.Arrow B} (h : u = v) (p) : HEq (u.app p) (v.app p) := by cases h; rfl

/-- Cancel a cartesian arrow to prove equality of arrows
(one must also prove agreement on bases). -/
lemma IsPull.cancel (hu : u.IsPull) (hb : v.base = w.base)
    (e : v.comp u = w.comp u) : v = w := by
  rcases v with ⟨g, a, ha⟩
  rcases w with ⟨g', b, hb'⟩
  obtain rfl : g = g' := hb
  have happ (p) : (a p).comp (u.app (g p)) = (b p).comp (u.app (g p)) :=
    eq_of_heq (app_heq_of_eq e p)
  refine ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x => ?_)
  obtain ⟨y, rfl⟩ := (hu (g p) i).2 x
  exact congrArg (fun f => f.f i y) (happ p)

lemma IsPull.semilinear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hu : u.IsPull) (h : (v.comp u).Semilinear σ) (hl : u.Linear K) : v.Semilinear σ := by
  intro p i r x
  obtain ⟨y, rfl⟩ := (hu (v.base p) i).2 x
  rw [← hl]
  exact h p i r y

lemma IsPull.linear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hu : u.IsPull) (h : (v.comp u).Linear K) (hl : u.Linear K) : v.Linear K :=
  hu.semilinear_of_comp h.semi hl

namespace IsPull

lemma exists_factorHom (hu : u.IsPull) (k : A.Arrow C) (g : Geom R T)
    (hg : k.base = u.base.comp g) :
    ∃ v' : (g.pullCx B).Hom C, (ofHom g v').comp u = k := by
  rcases k with ⟨f, a, ha⟩
  change f = _ at hg
  subst f
  let lift : (g.pullCx (u.base.pullCx A)).Hom C := {
    app := a
    map i := by
      change (g.pullSheets (u.base.pullSheets (A.sheets i))).Map _ _
      rw [← Geom.pull_comp]
      exact ha i
  }
  refine ⟨lift.comp (g.pullCxHom (u.hom.binv hu)), ?_⟩
  refine ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i x => ?_)
  change (a p).f i (((u.app (g p)).binv (hu (g p))).f i ((u.app (g p)).f i x)) = _
  erw [Cx.Hom.binv_f_left]

variable (hu : u.IsPull) (k : A.Arrow C) (g : Geom R T)
    (hg : k.base = u.base.comp g)

def factorHom : (g.pullCx B).Hom C := (hu.exists_factorHom k g hg).choose

def factor : B.Arrow C := ofHom g (hu.factorHom k g hg)

@[simp] lemma factor_base : (hu.factor k g hg).base = g := rfl

@[simp] lemma factor_comp : (hu.factor k g hg).comp u = k :=
  (hu.exists_factorHom k g hg).choose_spec

lemma isPull_factor (hk : k.IsPull) : (hu.factor k g hg).IsPull :=
  hu.of_comp (by simpa)

lemma factor_semilinear [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hl : u.Linear K) (hk : k.Semilinear σ) : (hu.factor k g hg).Semilinear σ :=
  hu.semilinear_of_comp (by simpa) hl

lemma factor_linear [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hl : u.Linear K) (hk : k.Linear K) : (hu.factor k g hg).Linear K :=
  hu.factor_semilinear k g hg hl hk.semi

end IsPull
end Arrow
end CxSh

namespace Geom

variable (f : Geom T S) (A : CxSh S)

def pullCxArrow : A.Arrow (f.pullCx A) :=
  .ofHom f (.id _)

@[simp] lemma pullCxArrow_base : (f.pullCxArrow A).base = f := rfl
@[simp] lemma isPull_pullCxArrow : (f.pullCxArrow A).IsPull :=
  fun _ _ => Function.bijective_id

@[simp] lemma linear_pullCxArrow [A.Scalar K] : (f.pullCxArrow A).Linear K :=
  fun _ _ _ _ => rfl

end Geom
end

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {R : Sites J}

namespace Coeffs

section Vertical
variable {A : Coeffs S} {B : Coeffs S}

lemma Hom.arrow_injective : Function.Injective (arrow : A.Hom B → _) := by
  intro u v h
  apply Hom.ext
  intro i
  exact CxSh.Hom.arrow_injective (congrArg (fun w => w.app i) h)

/-- Build a Hom using naturality with total arrows. -/
def Hom.ofSquare (u : ∀ i, (A.obj i).Hom (B.obj i))
    (h : ∀ {i j} (f : i ⟶ j), (B.map f).comp (u j).arrow = (u i).arrow.comp (A.map f)) :
    A.Hom B where
  app := u
  commute f p := eq_of_heq (CxSh.Arrow.app_heq_of_eq (h f) p)

def Arrow.vertical (u : A.Arrow B) (h : u.base = .id _) : A.Hom B :=
  .ofSquare
    (fun i => (u.app i).vertical (congrArg (fun g => g.app i) h))
    (fun f => by erw [CxSh.Arrow.arrow_vertical, CxSh.Arrow.arrow_vertical, u.naturality])

@[simp] lemma Arrow.vertical_arrow (u : A.Arrow B) (h : u.base = .id _) :
    (u.vertical h).arrow = u := by
  apply Coeffs.Arrow.ext; funext i; exact CxSh.Arrow.arrow_vertical ..

end Vertical

namespace Arrow

variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R}
variable {u : A.Arrow B} {v w : B.Arrow C}

def IsPull (u : A.Arrow B) : Prop := ∀ i, (u.app i).IsPull

@[simp] lemma isPull_id : (id A).IsPull := fun _ => CxSh.Arrow.isPull_id

lemma IsPull.pre (hu : u.IsPull) (F : I ⥤ J) : (u.pre F).IsPull :=
  fun i => hu (F.obj i)

lemma IsPull.comp (hv : v.IsPull) (hu : u.IsPull) : (v.comp u).IsPull :=
  fun i => (hv i).comp (hu i)

lemma IsPull.of_comp (hu : u.IsPull) (h : (v.comp u).IsPull) : v.IsPull :=
  fun i => (hu i).of_comp (h i)

lemma IsPull.cancel (hu : u.IsPull) (hb : v.base = w.base)
    (e : v.comp u = w.comp u) : v = w := by
  apply Coeffs.Arrow.ext; funext i
  exact (hu i).cancel (congrArg (fun g => g.app i) hb)
    (congrArg (fun k => k.app i) e)

lemma IsPull.semilinear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hu : u.IsPull) (h : (v.comp u).Semilinear σ) (hl : u.Linear K) : v.Semilinear σ :=
  fun i => (hu i).semilinear_of_comp (h i) (hl i)

lemma IsPull.linear_of_comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hu : u.IsPull) (h : (v.comp u).Linear K) (hl : u.Linear K) : v.Linear K :=
  hu.semilinear_of_comp h.semi hl

namespace IsPull
variable (hu : u.IsPull) (k : A.Arrow C) (g : R.Map T)
    (hg : k.base = u.base.comp g)

def factor : B.Arrow C where
  app i := (hu i).factor (k.app i) (g.app i) (congrArg (fun s => s.app i) hg)
  naturality {i j} f := by
    apply (hu j).cancel
    · exact (g.naturality f).symm
    · erw [CxSh.Arrow.comp_assoc, CxSh.Arrow.IsPull.factor_comp,
          CxSh.Arrow.comp_assoc, u.naturality, ← CxSh.Arrow.comp_assoc,
          CxSh.Arrow.IsPull.factor_comp, k.naturality]

@[simp] lemma factor_base : (hu.factor k g hg).base = g := rfl

@[simp] lemma factor_comp : (hu.factor k g hg).comp u = k := by
  apply Coeffs.Arrow.ext; funext i; exact CxSh.Arrow.IsPull.factor_comp ..

lemma isPull_factor (hk : k.IsPull) : (hu.factor k g hg).IsPull :=
  hu.of_comp (by simpa)

lemma factor_semilinear [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hl : u.Linear K) (hk : k.Semilinear σ) : (hu.factor k g hg).Semilinear σ :=
  hu.semilinear_of_comp (by simpa) hl

lemma factor_linear [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hl : u.Linear K) (hk : k.Linear K) : (hu.factor k g hg).Linear K :=
  hu.factor_semilinear k g hg hl hk.semi

end IsPull
end Arrow

namespace Arrow.IsPull
variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs T}
variable {u : A.Arrow B} (hu : u.IsPull) (k : A.Arrow C)
  (hk : k.base = u.base)

lemma cancel_vertical {v w : B.Hom C} (hu : u.IsPull)
    (e : v.arrow.comp u = w.arrow.comp u) : v = w :=
  Hom.arrow_injective (hu.cancel rfl e)

/-- Factor across a cartesian arrow over the same map. -/
def descend : B.Hom C :=
  (hu.factor k (.id T) (by rw [Sites.Map.comp_id, hk])).vertical rfl

@[simp] lemma descend_comp : (hu.descend k hk).arrow.comp u = k := by
  erw [descend, vertical_arrow, factor_comp]

lemma descend_semilinear [A.Scalar K] [B.Scalar K] [C.Scalar L] {σ : K →+* L}
    (hl : u.Linear K) (hs : k.Semilinear σ) : (hu.descend k hk).Semilinear σ :=
  hu.semilinear_of_comp (v := (hu.descend k hk).arrow) (by simpa) hl

lemma descend_linear [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hl : u.Linear K) (hs : k.Linear K) : (hu.descend k hk).Linear K :=
  hu.descend_semilinear k hk hl hs.semi

lemma qiso_descend (hc : k.IsPull) : (hu.descend k hk).Qiso :=
  have h : (hu.descend k hk).arrow.IsPull := hu.of_comp (by simpa)
  fun i p => Cx.Hom.qiso_of_bijective _ (h i p)

end Arrow.IsPull
end Coeffs

namespace Sites.Map

variable (g : T.Map S) (A : Coeffs S)

open CxSh.Arrow (ofHom)

/-- Transition map for pulled-back coefficients. -/
def pullMove {i j} (f : i ⟶ j) :
    ((T.map f).pullCx ((g.app j).pullCx (A.obj j))).Hom ((g.app i).pullCx (A.obj i)) :=
  ((g.app j).isPull_pullCxArrow (A.obj j)).factorHom
    (((g.app i).pullCxArrow (A.obj i)).comp (A.map f)) (T.map f) (g.naturality f)

lemma pullMove_comp {i j} (f : i ⟶ j) :
    (ofHom _ (g.pullMove A f)).comp ((g.app j).pullCxArrow _) =
    ((g.app i).pullCxArrow _).comp (A.map f) :=
  ((g.app j).isPull_pullCxArrow _).factor_comp _ _ (g.naturality f)

/-- Pull back coefficients along a map of sites diagrams. -/
def pullCoeffs : Coeffs T where
  obj i := (g.app i).pullCx (A.obj i)
  move := g.pullMove A
  move_id i := by
    apply ((g.app i).isPull_pullCxArrow _).cancel (T.map_id i)
    rw [pullMove_comp, A.map_id, CxSh.Arrow.id_comp, CxSh.Arrow.comp_id]
  move_comp {i j k} f h := by
    apply ((g.app k).isPull_pullCxArrow _).cancel (T.map_comp f h)
    rw [pullMove_comp, A.map_comp, CxSh.Arrow.comp_assoc, pullMove_comp,
      ← CxSh.Arrow.comp_assoc, ← CxSh.Arrow.comp_assoc, pullMove_comp]

lemma pullCoeffs_obj (i) : (g.pullCoeffs A).obj i = (g.app i).pullCx (A.obj i) := rfl

/-- Universal arrow to pulled-back coefficients. -/
def pullArrow : A.Arrow (g.pullCoeffs A) where
  app i := (g.app i).pullCxArrow (A.obj i)
  naturality f := g.pullMove_comp A f

lemma pullArrow_app (i) : (g.pullArrow A).app i = (g.app i).pullCxArrow (A.obj i) := rfl

@[simp] lemma pullArrow_base : (g.pullArrow A).base = g := rfl
@[simp] lemma isPull_pullArrow : (g.pullArrow A).IsPull :=
  fun i => (g.app i).isPull_pullCxArrow (A.obj i)

instance [A.Scalar K] : (g.pullCoeffs A).Scalar K where
  scalar i := inferInstanceAs (((g.app i).pullCx (A.obj i)).Scalar K)
  linear {i j} f :=
    ((g.app j).isPull_pullCxArrow (A.obj j)).factor_linear
      (((g.app i).pullCxArrow (A.obj i)).comp (A.map f)) _ (g.naturality f)
      ((g.app j).linear_pullCxArrow _)
      (((g.app i).linear_pullCxArrow _).comp (A.linear_map f))

@[simp] lemma linear_pullArrow [A.Scalar K] : (g.pullArrow A).Linear K :=
  fun i => (g.app i).linear_pullCxArrow (A.obj i)

end Sites.Map

namespace Geom

lemma pullCxArrow_square {S : Site} {T : Site} (f : Geom T S)
    {A : CxSh S} {B : CxSh S} (u : A.Hom B) :
    (f.pullCxHom u).arrow.comp (f.pullCxArrow A) =
      (f.pullCxArrow B).comp u.arrow :=
  CxSh.Arrow.ext ((f.comp_id).trans (f.id_comp).symm) fun _ => .refl _

end Geom

namespace Coeffs

/-- Constant-pullback arrow is cartesian. -/
@[simp] lemma Arrow.isPull_const_id (f : T.Map S) (X : Cx) :
    (Arrow.const f (.id X)).IsPull := fun _ _ _ => Function.bijective_id

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}

/-- Pull back a homomorphism. -/
def pull (u : A.Hom B) (g : T.Map S) :
    (g.pullCoeffs A).Hom (g.pullCoeffs B) :=
  ofSquare (fun i => (g.app i).pullCxHom (u.app i)) (by
    intro i j f
    apply (g.isPull_pullArrow A j).cancel
    · exact ((T.map f).id_comp).trans ((T.map f).comp_id).symm
    · have e (i) :
          (((g.app i).pullCxHom (u.app i) :
            ((g.pullCoeffs A).obj i).Hom ((g.pullCoeffs B).obj i)).arrow).comp
              ((g.pullArrow A).app i) =
            ((g.pullArrow B).app i).comp (u.app i).arrow :=
          Geom.pullCxArrow_square ..
      erw [CxSh.Arrow.comp_assoc, e, ← CxSh.Arrow.comp_assoc, Arrow.naturality,
        CxSh.Arrow.comp_assoc, u.naturality]
      symm
      erw [CxSh.Arrow.comp_assoc, Arrow.naturality, ← CxSh.Arrow.comp_assoc,
        e, CxSh.Arrow.comp_assoc])

lemma pull_app (u : A.Hom B) (g : T.Map S) (i) :
    (u.pull g).app i = (g.app i).pullCxHom (u.app i) := rfl

lemma pull_square (u : A.Hom B) (g : T.Map S) :
    (u.pull g).arrow.comp (g.pullArrow A) = (g.pullArrow B).comp u.arrow := by
  apply Coeffs.Arrow.ext; funext i; exact Geom.pullCxArrow_square ..

@[simp] lemma pull_id (g : T.Map S) :
    (id A).pull g = id (g.pullCoeffs A) := rfl

lemma pull_comp (v : B.Hom C) (u : A.Hom B) (g : T.Map S) :
    (v.comp u).pull g = (v.pull g).comp (u.pull g) := rfl

variable {u : A.Hom B}

lemma Qiso.pull (h : u.Qiso) (g : T.Map S) : (u.pull g).Qiso :=
  fun i p => h i (g.app i p)

lemma Semilinear.pull [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    (h : u.Semilinear σ) (g : T.Map S) : (u.pull g).Semilinear σ :=
  fun i p => h i (g.app i p)

lemma Linear.pull [A.Scalar K] [B.Scalar K]
    (h : u.Linear K) (g : T.Map S) : (u.pull g).Linear K :=
  fun i p => h i (g.app i p)

end Hom
end Coeffs

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.SiteTower
section

/-!
# Inverse systems of sites

`SiteTower.Coherent` is a criterion for continuity of cohomology, proved
in subsequent files. It is flexible enough to cover
* inverse limits of quasi-compact quasi-separated schemes (Zariski or
  étale sites);
* spectral inverse limits;
* comparison between a valuation space and a system of geometric sites.
See the docstrings for details.

Tower here does not imply countability: we use (directed) preorders as
index categories, not arbitrary cofiltered categories.

Coherent here expresses a property of the whole diagram. It **does not**
assume that any individual site (or morphism of sites) is coherent in the
usual sense.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v w

/-- Inverse system of sites with a cone (`tip` and `proj`). -/
structure SiteTower (I : Type w) [Preorder I] where
  obj : I → Site.{u}
  tip : Site.{v}
  step {i j : I} (h : i ≤ j) : Geom (obj j) (obj i)
  proj (i : I) : Geom tip (obj i)
  step_refl (i : I) : step (le_refl i) = Geom.id _
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i

namespace Sh

variable {S : Site} {T : Site} {R : Site}

/-- All points of a sheaf, over all site points. -/
abbrev Total (U : Sh S) := Σ p, U p

namespace Piece

variable {f : Geom T S} {g : Geom R T} {U : Sh S} {V : Sh T} {W : Sh R}

/-- Total map associated to a piece. This is convenient for stating laws
without transporting between stalks. -/
def total (k : Piece f U V) : V.Total → U.Total :=
  fun x => ⟨_, k.app x.1 x.2⟩

theorem trans_total (k : Piece f U V) (l : Piece g V W) :
    (k.trans l).total = k.total ∘ l.total := rfl

theorem total_injective : Function.Injective (total (U := U) (V := V) (f := f)) := by
  intro k k' h
  refine ext fun p x => ?_
  have := congrFun h ⟨p, x⟩
  simpa [total] using this

theorem cast_total {f' : Geom T S} (h : f = f') (k : Piece f U V) :
    (h ▸ k : Piece f' U V).total = k.total := by
  cases h; rfl

end Piece
end Sh

namespace SiteTower

open Sh

variable {I : Type w} [Preorder I]

/-- Presentation of neighborhoods under a particular basis sheaf `U`
at stage `i`. These `V` are again basis sheaves, live at later stages,
and map to the inverse image of `U`. The three consistency conditions are:

* At each stage `j`, binary intersections of neighborhoods (fiber products
  over `U`) are neighborhoods.
* Simultaneous cofinality at points, with respect to an arbitrary chart
  at a stage and a refinement at the tip.
* If some neighborhoods (at various stages) jointly cover `U` at the
  tip, then there is a finite family of neighborhoods over these which is
  already a cover at a finite stage. (Formally we work with a sieve-like
  predicate instead of an arbitrary family.)

The neighborhood presentations at two different basis sheaves are completely
independent of each other. -/
structure Presentation (D : SiteTower.{u, v} I) (B : ∀ i, Sh.{u, 0} (D.obj i) → Prop)
    {i : I} (U : Sh.{u, 0} (D.obj i)) where
  N {j} (h : i ≤ j) : Type u
  V {j} {h : i ≤ j} (s : N h) : Sh.{u, 0} (D.obj j)
  map {j} {h : i ≤ j} (s : N h) : Piece (D.step h) U (V s)
  mem {j} {h : i ≤ j} (s : N h) : B j (V s)

  inter {j} {h : i ≤ j} (s t : N h) :
    ∃ (r : N h) (a : (V r).Hom (V s)) (b : (V r).Hom (V t)),
      (∀ p z, (map s).app p (a p z) = (map r).app p z) ∧
      (∀ p z, (map t).app p (b p z) = (map r).app p z) ∧
      (∀ p x y, (map s).app p x = (map t).app p y → ∃! z, a p z = x ∧ b p z = y)
  germ {j} (h : i ≤ j) (T : (D.obj j).Obj) (W : D.tip.Obj)
      (a : Piece (D.step h) U ((D.obj j).yon T))
      (b : Piece (D.proj j) ((D.obj j).yon T) (D.tip.yon W))
      (p : D.tip.pt) (x : D.tip.ptOver W p) :
    ∃ (k : I) (e : j ≤ k) (s : N (h.trans e))
      (c : Piece (D.step e) ((D.obj j).yon T) (V s))
      (d : ((D.proj k).pullSh (V s)).Hom (D.tip.yon W))
      (y : V s (D.proj k p)),
      (∀ z, a.total (c.total z) = (map s).total z) ∧
      (∀ q z, b.total ⟨q, d q z⟩ = c.total ⟨D.proj k q, z⟩) ∧
      d p y = x

  compact {j₀} (h₀ : i ≤ j₀) (r : ∀ {j} {h : i ≤ j}, N h → Prop)
      (stable : ∀ {j k} {h : i ≤ j} (e : j ≤ k)
        (s : N h) (t : N (h.trans e)) (c : Piece (D.step e) (V s) (V t)),
        (∀ z, (map s).total (c.total z) = (map t).total z) → r s → r t)
      (cover : ∀ (p : D.tip.pt) (x : U (D.proj i p)),
        ∃ (j : I) (h : i ≤ j) (s : N h) (y : V s (D.proj j p)),
          r s ∧ (map s).total ⟨_, y⟩ = ⟨_, x⟩) :
    ∃ (k : I) (e : j₀ ≤ k) (n : ℕ) (t : Fin n → N (h₀.trans e)),
      (∀ l, r (t l)) ∧
      (∀ (p : (D.obj k).pt) (x : U (D.step (h₀.trans e) p)),
        ∃ l y, (map (t l)).app p y = x)

def WithBasis (D : SiteTower.{u, v} I) (B : ∀ i, Sh.{u, 0} (D.obj i) → Prop) : Prop :=
  ∀ ⦃i U⦄, B i U → Nonempty (D.Presentation B U)

/-- Continuity criterion: presentations of neighborhoods at a family of basis
sheaves including (a representative of) the terminal sheaf at each stage. -/
def Coherent (D : SiteTower.{u, v} I) : Prop :=
  ∃ B, D.WithBasis B ∧ ∀ i, ∃ U, B i U ∧ ∀ p, Nonempty (Unique (U p))

def const (I : Type*) [Preorder I] (S : Site) : SiteTower I where
  obj _ := S
  tip := S
  step _ := Geom.id _
  proj _ := Geom.id _
  step_refl _ := rfl
  step_trans _ _ := (Geom.id_comp _).symm
  step_proj _ := Geom.id_comp _

end SiteTower

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
section

/-!
# Slice lemmas on topological spaces: specification

For an arrow identifying coefficients along a local homeomorphism, the maps on
Godement data are also bijective. Hence if a piece identifies the spaces of points
of two sheaves, the induced map on cochains is bijective as well.
-/

section

namespace OAI.NumberTheory.Transcendence.TopSite

universe a b

class LocalSlice : Prop where
  dataMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : CxSh.{0,a} (TopSite X)} {B : CxSh.{0,b} (TopSite Y)} (u : A.Arrow B)
    (he : IsLocalHomeomorph (u.base : Y → X)) (hu : u.IsPull)
    (p : Y) (i : ℤ) :
    Function.Bijective (u.dataMap p i)
  onCochains {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : CxSh.{0,a} (TopSite X)} {B : CxSh.{0,b} (TopSite Y)} (u : A.Arrow B)
    (he : IsLocalHomeomorph (u.base : Y → X)) (hu : u.IsPull)
    {U : Sh.{0,0} (TopSite X)} {V : Sh.{0,0} (TopSite Y)}
    (k : Sh.Piece u.base U V) (hb : Function.Bijective k.total)
    (i : ℤ) :
    Function.Bijective ((u.onCochains k).f i)

end OAI.NumberTheory.Transcendence.TopSite

end
end

-- OAI.NumberTheory.Transcendence.Geo.Topos.SliceBasic
section

/-!
# A slice criterion

Given a piece `k` over a geometric morphism f : S → T (so a map
V → f*U), we give a sufficient criterion `IsSlice` for it to behave
like an iso on the corresponding slices *including* their points:

* bijection on total points;
* common refinements: for any sub-piece (commutative square with
  k) between charts and any point of the source chart, there's a
  smaller piece between charts, still containing the point, with
  bijective total map.

By taking stalks, a morphism over f which induces bijections on
sections over all these smaller pieces induces bijections on stalks
at points of V. This applies automatically for skyscrapers (with
values matching over V). Thus germs of discontinuous data are
identified too, which shows that section maps over k are bijective
whenever we have such stalk isos.
-/

section

noncomputable section
open Function CategoryTheory

namespace OAI.NumberTheory.Transcendence.Sh.Piece

open Site (G)
variable {S : Site} {T : Site} {f : Geom S T} {U : Sh T} {V : Sh S}
variable {P : Sh T} {Q : Sh S} {P' : Sh T} {Q' : Sh S}
variable {k : Piece f U V}
variable {A : T.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}

/-- A sub-piece (refining `k`). -/
def Subpiece (k : Piece f U V) (l : Piece f P Q) : Prop :=
  ∃ (i : P.Hom U) (j : Q.Hom V), ∀ p x, k.app p (j p x) = i _ (l.app p x)

lemma Subpiece.trans {l : Piece f P Q} {m : Piece f P' Q'}
    (h : k.Subpiece l) (g : l.Subpiece m) : k.Subpiece m := by
  obtain ⟨i,j,h⟩ := h
  obtain ⟨s,t,g⟩ := g
  exact ⟨i.comp s, j.comp t, fun p x =>
    (h _ _).trans (congrArg (i _) (g p x))⟩

/-- The slice criterion. -/
structure IsSlice (k : Piece f U V) : Prop where
  bijective : Bijective k.total
  refine (X : T.Obj) (l : (T.yon X).Hom U)
    (J : S.Obj) (m : (S.yon J).Hom V)
    (a : Piece f (T.yon X) (S.yon J))
    (comm : ∀ p j, k.app p (m p j) = l _ (a.app p j))
    (p : S.pt) (j : S.ptOver J p) :
    ∃ (Y : T.Obj) (W : S.Obj)
      (s : (T.yon Y).Hom (T.yon X)) (t : (S.yon W).Hom (S.yon J))
      (b : Piece f (T.yon Y) (S.yon W)) (w : S.ptOver W p),
      Bijective b.total ∧ t p w = j ∧ ∀ q z, a.app q (t q z) = s _ (b.app q z)

lemma IsSlice.subpiece (h : k.IsSlice) {l : Piece f P Q} (hs : k.Subpiece l)
    (hl : Bijective l.total) : l.IsSlice where
  bijective := hl
  refine X i J j m comm := by
    obtain ⟨i',j',e⟩ := hs.trans (show l.Subpiece m from ⟨i,j,comm⟩)
    exact h.refine X i' J j' m e

/-- Action on arbitrary stalk data. -/
def act (k : Piece f U V) (u : ∀ p, A (f p) → B p)
    (s : ∀ p, U p → A p) : ∀ p, V p → B p :=
  fun p x => u p (s _ (k.app p x))

variable {u : ∀ p, A (f p) → B p}

lemma total_surj_forall (hk : Surjective k.total)
    {D : ∀ p, U p → Prop}
    (d : ∀ q z, D (f q) (k.app q z)) (p x) : D p x := by
  obtain ⟨⟨q,z⟩,h⟩ := hk ⟨p,x⟩
  cases h
  exact d q z

lemma injective_act (hk : Surjective k.total)
    (hi : ∀ p, V p → Injective (u p)) : Injective (act (A := A) k u) := by
  intro s t e
  funext p x
  refine total_surj_forall (D := fun p x => s p x = t p x) hk ?_ p x
  exact fun q z => hi q z (congrFun (congrFun e q) z)

lemma surjective_act (hk : Bijective k.total)
    (hs : ∀ p, V p → Surjective (u p)) : Surjective (act (A := A) k u) := by
  intro t
  choose s e using fun (p) (x : V p) => hs p x (t p x)
  obtain ⟨s',rfl'⟩ := (Equiv.piCongrLeft (fun z : U.Total => A z.1)
    (Equiv.ofBijective k.total hk)).symm.surjective (fun z => s z.1 z.2)
  refine ⟨fun p x => s' ⟨p,x⟩, funext fun p => funext fun x => ?_⟩
  change u p (s' (k.total ⟨p,x⟩)) = _
  exact (congrArg (u p) (congrFun rfl' ⟨p,x⟩)).trans (e p x)

lemma bijective_act (hk : Bijective k.total)
    (hu : ∀ p, V p → Bijective (u p)) : Bijective (act (A := A) k u) :=
  ⟨injective_act hk.2 (fun p x => (hu p x).1),
   surjective_act hk (fun p x => (hu p x).2)⟩

def actHom (k : Piece f U V) (hu : (f.pullSheets a).Map b u) (s : U.sheets.Hom a) :
    V.sheets.Hom b :=
  ⟨k.act u s, (hu.comp (f.pull_map s.map)).comp k.map⟩

lemma injective_actHom (hu : (f.pullSheets a).Map b u) (hk : Surjective k.total)
    (hi : ∀ p, V p → Injective (u p)) : Injective (k.actHom hu) :=
  fun _ _ e => Sheets.Hom.ext <| injective_act hk hi (congrArg Sheets.Hom.app e)

/-- Find a square through given germs y, x, also dominated by a
prescribed pointed chart on S. -/
lemma square_at (k : Piece f U V)
    {p : S.pt} (x : V p) (i : P.Hom U) (y : P (f p)) (e : k.app p x = i _ y)
    {W : S.Obj} (w : S.ptOver W p) :
    ∃ (J : S.Obj) (z : S.ptOver J p)
      (j : (S.yon J).Hom V) (l : Piece f P (S.yon J)) (t : J ⟶ W),
      (∀ q z', k.app q (j q z') = i _ (l.app q z')) ∧
      j p z = x ∧ l.app p z = y ∧ S.map t p z = w := by
  obtain ⟨J,z,t,rfl,_,hj,rfl⟩ := V.sheets.exists_good_over w x
  obtain ⟨D,d,m,rfl,_,hl,rfl⟩ := (f.pullSheets P.sheets).exists_good_over z y
  obtain ⟨J',z',n,rfl,g⟩ := (f.pullSheets U.sheets).local_eq
    (k.map (hj.res m)) (f.pull_map i.map hl) d e
  exact ⟨J',z', V.sheets.mkSec _ ((hj.res m).res n),
    .ofMap ((f.pullSheets P.sheets).mkSec _ (hl.res n)), n ≫ m ≫ t,
    g,rfl,rfl,by simp⟩

lemma IsSlice.surjective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Surjective (l.actHom hu))
    (p : S.pt) (x : V p) : Surjective (u p) := by
  intro c
  obtain ⟨D,d,r,hr,rfl⟩ := b.exists_good c
  obtain ⟨X,y,i,hi,e⟩ := U.sheets.exists_good (k.app p x)
  obtain ⟨J,z,j,l,g,e,_,_,rfl⟩ :=
    k.square_at (P := T.yon X) x (U.sheets.mkSec i hi) y e.symm d
  obtain ⟨Y,W,s,t,l',w,bij,rfl,e'⟩ := hk.refine X (U.sheets.mkSec i hi) J j l e p z
  obtain ⟨v,hv⟩ := h Y W l'
    (Subpiece.trans (m := l') (l := l) ⟨U.sheets.mkSec i hi,j,e⟩ ⟨s,t,e'⟩) bij
    ((b.mkSec _ (hr.res g)).comp t)
  exact ⟨v _ (l'.app p w), congrArg (fun r => Sheets.Hom.app r p w) hv⟩

private lemma anchor_pair (a : Sheets A) {q : T.pt} (x : U q) (r s : A q) :
    ∃ (X : T.Obj) (y : T.ptOver X q) (i : (T.yon X).Hom U)
      (r' s' : a.Sec X), i q y = x ∧ r' q y = r ∧ s' q y = s := by
  obtain ⟨_,z,_,hi,rfl⟩ := U.sheets.exists_good x
  obtain ⟨_,z',m,rfl,_,hr,rfl⟩ := a.exists_good_over z r
  obtain ⟨X,y,n,rfl,_,hs,rfl⟩ := a.exists_good_over z' s
  exact ⟨X,y,U.sheets.mkSec _ ((hi.res m).res n),
    a.mkSec _ (hr.res n),a.mkSec _ hs,rfl,rfl,rfl⟩

lemma IsSlice.injective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Injective (l.actHom hu))
    (p : S.pt) (x : V p) : Injective (u p) := by
  intro c d hcd
  obtain ⟨X,y,i,r,s,e,rfl,rfl⟩ := anchor_pair a (U := U) (k.app p x) c d
  obtain ⟨_,⟨w⟩⟩ := S.inhabited p
  obtain ⟨J,z,j,l,_,g,_,rfl,_⟩ := k.square_at x i y e.symm w
  obtain ⟨D,z',m,rfl,h'⟩ := b.local_eq
    ((l.actHom hu r).map (S.chart_good_id J)) ((l.actHom hu s).map (S.chart_good_id J)) z hcd
  obtain ⟨Y,W,n,t,l',w',bij,rfl,e'⟩ := hk.refine X i D
    (j.comp (S.yonMap m)) (l.pre (S.yonMap m)) (fun q _ => g q _) p z'
  change ∀ q z, l.app q (S.map m q (t q z)) = n _ (l'.app q z) at e'
  have eq : r.comp n = s.comp n := by
    apply h Y W l'
      (Subpiece.trans (l := l) ⟨i,j,g⟩ ⟨n,(S.yonMap m).comp t,e'⟩) bij
    refine Sheets.Hom.ext (funext fun q => funext fun z => ?_)
    change u q (r _ (n _ (l'.app q z))) = u q (s _ (n _ (l'.app q z)))
    rw [← e']
    exact h' q _
  erw [e']
  exact congrArg (fun r => Sheets.Hom.app r _ (l'.app p w')) eq

lemma IsSlice.bijective_of_sections (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (h : ∀ (X : T.Obj) (J : S.Obj) (l : Piece f (T.yon X) (S.yon J)),
      k.Subpiece l → Bijective l.total → Bijective (l.actHom hu))
    (p : S.pt) (x : V p) : Bijective (u p) :=
  ⟨hk.injective_of_sections hu (fun _ _ _ s e => (h _ _ _ s e).1) p x,
   hk.surjective_of_sections hu (fun _ _ _ s e => (h _ _ _ s e).2) p x⟩

lemma actHom_gOver (k : Piece f U V) (u : ∀ p, A (f p) → B p) :
    k.actHom (f.sheets_gOver (A := A) u) =
      (G.skyEquiv V.sheets B).symm ∘ k.act u ∘ G.skyEquiv U.sheets A := by
  funext s
  apply (G.skyEquiv V.sheets B).injective
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  funext p x
  exact f.extract_gOver (A := A) u _

lemma IsSlice.injective_gOver (hk : k.IsSlice)
    (hi : ∀ p, V p → Injective (u p)) (p : S.pt) (x : V p) :
    Injective (f.gOver (A := A) (p := p) u) := by
  refine hk.injective_of_sections (f.sheets_gOver _) ?_ p x
  rintro _ _ _ ⟨_,j,_⟩ bij
  rw [actHom_gOver]
  exact (Equiv.injective _).comp
    ((injective_act bij.2 (fun q z => hi q (j q z))).comp (Equiv.injective _))

lemma IsSlice.surjective_gOver (hk : k.IsSlice)
    (hs : ∀ p, V p → Surjective (u p)) (p : S.pt) (x : V p) :
    Surjective (f.gOver (A := A) (p := p) u) := by
  refine hk.surjective_of_sections (f.sheets_gOver _) ?_ p x
  rintro _ _ _ ⟨_,j,_⟩ bij
  rw [actHom_gOver]
  exact (Equiv.surjective _).comp
    ((surjective_act bij (fun q z => hs q (j q z))).comp (Equiv.surjective _))

lemma IsSlice.bijective_gOver (hk : k.IsSlice)
    (hb : ∀ p, V p → Bijective (u p)) (p : S.pt) (x : V p) :
    Bijective (f.gOver (A := A) (p := p) u) :=
  ⟨hk.injective_gOver (fun q z => (hb q z).1) p x,
   hk.surjective_gOver (fun q z => (hb q z).2) p x⟩

lemma IsSlice.map_iff (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (hi : ∀ p, V p → Injective (u p)) (s : ∀ p, U p → A p) :
    U.sheets.Map a s ↔ V.sheets.Map b (k.act u s) := by
  refine ⟨fun hs => (k.actHom hu ⟨s,hs⟩).map, fun ht => ?_⟩
  rw [Sheets.map_iff_coact]
  refine total_surj_forall hk.bijective.2 ?_
  intro p x
  apply hk.injective_gOver hi p x
  rw [← (f.map_pull_iff_coact _ _ _).mp hu, Geom.gOver_map]
  change b.coact p (k.act u s p x) = _
  rw [ht.coact, Geom.gOver, ← Geom.coact_pull, k.map.coact, G.map_map]
  rfl

lemma IsSlice.bijective_actHom (hk : k.IsSlice)
    (hu : (f.pullSheets a).Map b u)
    (hb : ∀ p, V p → Bijective (u p)) :
    Bijective (k.actHom hu) := by
  have hi := fun p x => (hb p x).1
  refine ⟨injective_actHom hu hk.bijective.2 hi, fun t => ?_⟩
  obtain ⟨s,hs⟩ := (bijective_act hk.bijective hb).2 t.app
  exact ⟨⟨s, (hk.map_iff hu hi s).mpr (hs.symm ▸ t.map)⟩, Sheets.Hom.ext hs⟩

end OAI.NumberTheory.Transcendence.Sh.Piece

end
end
end
