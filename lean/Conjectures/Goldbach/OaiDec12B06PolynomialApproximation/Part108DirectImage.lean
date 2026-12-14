import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part017Pi
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part057PushTop
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part090SliceBasic
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part095SectionsBC
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part096Slice
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part103AbExactOn
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part106AbLES

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.QC.Cohom
section

/-!
# Cohomology for sheaves of modules

Wrappers around the `AbSh` cohomology API; `M.H i` is `M.ab.H i`.
Use `letI := M.scalar α`, where `α : A →+* R.Sections`, to get a module
structure over `A` (also on `M.HOn U i`).

Maps on cohomology are additive homs by default; see also `HLinear`,
`HOnLinear`. For long exact sequences see `ShortExact`.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace ModSh

variable {S T Z : Site}
variable {R : RingSh S} {P : RingSh T} {Q : RingSh Z}
variable {f : Geom T S} {g : Geom Z T}
variable {φ : RingSh.Map f R P} {ψ : RingSh.Map g P Q}
variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}
variable {U : Sh S} {U' : Sh S} {U'' : Sh S}
variable {V : Sh T} {V' : Sh T} {W : Sh Z}

section
variable (M : ModSh R)

/-- Module cohomology (over any sheet). -/
abbrev HOn := M.ab.HOn

/-- Module cohomology. -/
abbrev H := M.ab.H

lemma HOn_neg (U : Sh S) {i : ℤ} (h : i < 0) : Subsingleton (M.HOn U i) :=
  M.ab.HOn_neg U h

lemma H_neg {i : ℤ} (h : i < 0) : Subsingleton (M.H i) := M.ab.H_neg h

abbrev AcyclicOn := M.ab.AcyclicOn
abbrev Acyclic := M.ab.Acyclic

def resH (k : U'.Hom U) (i : ℤ) : M.HOn U i →+ M.HOn U' i := M.ab.resH k i

@[simp] lemma resH_id (U : Sh S) (i : ℤ) : M.resH U.sheets.id i = .id _ :=
  AbSh.resH_id i

lemma resH_comp (k : U'.Hom U) (l : U''.Hom U') (i : ℤ) :
    M.resH (k.comp l) i = (M.resH l i).comp (M.resH k i) :=
  M.ab.resH_comp k l i

lemma resH_smul (α : A →+* R.Sections) (k : U'.Hom U) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    M.resH k i (a • x) = a • M.resH k i x :=
  letI := M.scalar α
  AbSh.resH_smul k i a x

/-- Use `hZeroOnSec` for cohomology over an object. -/
def hZeroOn (U : Sh S) : M.Over U.sheets ≃+ M.HOn U 0 := M.ab.hZeroOn U

def hZeroOnSec (U : S.Obj) : M.Sec U ≃+ M.HOn (S.yon U) 0 := M.hZeroOn (S.yon U)

def hZero : M.Sections ≃+ M.H 0 := M.ab.hZero

lemma resH_hZeroOn (k : U'.Hom U) (s) :
    M.resH k 0 (M.hZeroOn U s) = M.hZeroOn U' (M.pre k s) :=
  M.ab.resH_hZeroOn k s

variable (α : A →+* R.Sections)

lemma hZeroOn_smul (U : Sh S) (a : A) (s) :
    letI := M.scalar α
    M.hZeroOn U (R.toOver U.sheets (α a) • s) = a • M.hZeroOn U s :=
  letI := M.scalar α
  M.ab.hZeroOn_smul U a s

lemma hZeroOnSec_smul (U : S.Obj) (a : A) (s) :
    letI := M.scalar α
    M.hZeroOnSec U (R.toSec U (α a) • s) = a • M.hZeroOnSec U s :=
  M.hZeroOn_smul α (S.yon U) a s

lemma hZero_smul (a : A) (s) :
    letI := M.scalar α
    M.hZero (α a • s) = a • M.hZero s :=
  letI := M.scalar α
  M.ab.hZero_smul a s

def hZeroLinear :
    letI := Module.compHom M.Sections α
    letI := M.scalar α
    M.Sections ≃ₗ[A] M.H 0 :=
  letI := Module.compHom M.Sections α
  letI := M.scalar α
  { M.hZero with map_smul' := M.hZero_smul α }

lemma hZeroLinear_apply (s) :
    letI := Module.compHom M.Sections α
    letI := M.scalar α
    M.hZeroLinear α s = M.hZero s := rfl

end

variable {M : ModSh R} {M' : ModSh R} {M'' : ModSh R}
variable {N : ModSh P} {N' : ModSh P} {L : ModSh Q}

namespace Hom

def HOn (u : M.Hom M') (U : Sh S) (i : ℤ) : M.HOn U i →+ M'.HOn U i :=
  u.ab.HOn U i

def H (u : M.Hom M') (i : ℤ) : M.H i →+ M'.H i :=
  u.ab.H i

lemma HOn_hZeroOn (u : M.Hom M') (U : Sh S) (s) :
    u.HOn U 0 (M.hZeroOn U s) = M'.hZeroOn U (u.over _ s) :=
  u.ab.HOn_hZeroOn U s

lemma HOn_hZeroOnSec (u : M.Hom M') (U : S.Obj) (s) :
    u.HOn _ 0 (M.hZeroOnSec U s) = M'.hZeroOnSec U (u.sec U s) :=
  u.HOn_hZeroOn (S.yon U) s

lemma H_hZero (u : M.Hom M') (s) :
    u.H 0 (M.hZero s) = M'.hZero (u.sections s) :=
  u.ab.H_hZero s

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn U i = .id _ :=
  AbSh.Hom.id_HOn U i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Hom.id_H i

lemma comp_HOn (v : M'.Hom M'') (u : M.Hom M') (U : Sh S) (i : ℤ) :
    (v.comp u).HOn U i = (v.HOn U i).comp (u.HOn U i) :=
  v.ab.comp_HOn u.ab U i

lemma comp_H (v : M'.Hom M'') (u : M.Hom M') (i : ℤ) :
    (v.comp u).H i = (v.H i).comp (u.H i) :=
  v.ab.comp_H u.ab i

lemma HOn_res (u : M.Hom M') (k : U'.Hom U) (i : ℤ) :
    (u.HOn U' i).comp (M.resH k i) = (M'.resH k i).comp (u.HOn U i) :=
  u.ab.HOn_res k i

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : M.Hom M').HOn U i = 0 :=
  AbSh.Hom.zero_HOn U i

@[simp] lemma zero_H (i : ℤ) : (0 : M.Hom M').H i = 0 := AbSh.Hom.zero_H i

lemma add_HOn (u v : M.Hom M') (U : Sh S) (i : ℤ) :
    (u + v).HOn U i = u.HOn U i + v.HOn U i :=
  u.ab.add_HOn v.ab U i

lemma add_H (u v : M.Hom M') (i : ℤ) : (u + v).H i = u.H i + v.H i :=
  u.ab.add_H v.ab i

def HOnAdd (U : Sh S) (i : ℤ) : M.Hom M' →+ (M.HOn U i →+ M'.HOn U i) where
  toFun u := u.HOn U i
  map_zero' := zero_HOn U i
  map_add' u v := add_HOn u v U i

def HAdd (i : ℤ) : M.Hom M' →+ (M.H i →+ M'.H i) where
  toFun u := u.H i
  map_zero' := zero_H i
  map_add' u v := add_H u v i

lemma sum_HOn {ι : Type*} (s : Finset ι) (u : ι → M.Hom M') (U : Sh S) (i : ℤ) :
    (∑ j ∈ s, u j).HOn U i = ∑ j ∈ s, (u j).HOn U i :=
  map_sum (HOnAdd U i) u s

lemma sum_H {ι : Type*} (s : Finset ι) (u : ι → M.Hom M') (i : ℤ) :
    (∑ j ∈ s, u j).H i = ∑ j ∈ s, (u j).H i :=
  map_sum (HAdd i) u s

variable (u : M.Hom M') (α : A →+* R.Sections)

lemma HOn_smul (U : Sh S) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HOn U i (a • x) = a • u.HOn U i x :=
  letI := M.scalar α
  letI := M'.scalar α
  (u.linear_ab α).HOn_smul U i a x

def HOnLinear (U : Sh S) (i : ℤ) :
    letI := M.scalar α
    letI := M'.scalar α
    M.HOn U i →ₗ[A] M'.HOn U i :=
  letI := M.scalar α
  letI := M'.scalar α
  ⟨u.HOn U i, u.HOn_smul α U i⟩

lemma HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HOnLinear α U i x = u.HOn U i x := rfl

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.H i (a • x) = a • u.H i x :=
  letI := M.scalar α
  letI := M'.scalar α
  (u.linear_ab α).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := M'.scalar α
    M.H i →ₗ[A] M'.H i :=
  letI := M.scalar α
  letI := M'.scalar α
  ⟨u.H i, u.H_smul α i⟩

lemma HLinear_apply (i : ℤ) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HLinear α i x = u.H i x := rfl

end Hom

/-- Multiply a sheaf by a global section. -/
def smulEnd (M : ModSh R) (a : R.Sections) : M.Hom M where
  stalk p := a p () • LinearMap.id
  good _ _ hx := M.good_smul (a.isGlobal _) hx

lemma smulEnd_apply (a : R.Sections) (p : S.pt) (x : M p) :
    M.smulEnd a p x = a p () • x := rfl

lemma smulEnd_HOn (α : A →+* R.Sections) (a : A) (U : Sh S) (i : ℤ) (x) :
    letI := M.scalar α
    (M.smulEnd (α a)).HOn U i x = a • x :=
  letI := M.scalar α
  M.ab.smulMap_HOn a U i x

lemma smulEnd_H (α : A →+* R.Sections) (a : A) (i : ℤ) (x) :
    letI := M.scalar α
    (M.smulEnd (α a)).H i x = a • x :=
  letI := M.scalar α
  M.ab.smulMap_H a i x

namespace Map

def arrow (u : Map φ M N) : M.ab.Arrow N.ab :=
  .ofHom f u.ab

lemma arrow_app (u : Map φ M N) (p : T.pt) (x : M (f p)) :
    u.arrow.app p x = u p x := rfl

def HOn (u : Map φ M N) (k : Sh.Piece f U V) (i : ℤ) :
    M.HOn U i →+ N.HOn V i := u.arrow.HOn k i

def H (u : Map φ M N) (i : ℤ) : M.H i →+ N.H i := u.arrow.H i

lemma HOn_hZeroOn (u : Map φ M N) (k : Sh.Piece f U V) (s) :
    u.HOn k 0 (M.hZeroOn U s) = N.hZeroOn V (u.over k.hom s) :=
  u.arrow.HOn_hZeroOn k s

lemma H_hZero (u : Map φ M N) (s) :
    u.H 0 (M.hZero s) = N.hZero (u.sections s) :=
  u.arrow.H_hZero s

lemma ofId_HOn (u : M.Hom M') (U : Sh S) (i : ℤ) :
    (ofId u).HOn (.id U) i = u.HOn U i :=
  u.ab.arrow_HOn U i

lemma ofId_H (u : M.Hom M') (i : ℤ) : (ofId u).H i = u.H i := u.ab.arrow_H i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn (.id U) i = .id _ :=
  AbSh.Arrow.id_HOn i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Arrow.id_H i

lemma id_HOn_ofHom (k : U'.Hom U) (i : ℤ) :
    (id M).HOn (.ofHom k) i = M.resH k i :=
  AbSh.Arrow.id_HOn_ofHom k i

lemma comp_HOn (v : Map ψ N L) (u : Map φ M N)
    (k : Sh.Piece f U V) (l : Sh.Piece g V W) (i : ℤ) :
    (v.comp u).HOn (k.trans l) i = (v.HOn l i).comp (u.HOn k i) :=
  v.arrow.comp_HOn u.arrow k l i

lemma comp_H (v : Map ψ N L) (u : Map φ M N) (i : ℤ) :
    (v.comp u).H i = (v.H i).comp (u.H i) :=
  v.arrow.comp_H u.arrow i

section
variable {f' : Geom T S} {φ' : RingSh.Map f' R P}
variable (u : Map φ M N) (u' : Map φ' M N) (e : f = f')
variable (h : ∀ s, u.rawMap s = u'.rawMap s)
include e h

lemma arrow_congr : u.arrow = u'.arrow := by
  subst f'
  exact AbSh.Arrow.ext_apply rfl <| fun p _ x =>
    u.stalk'_eq_of_rawMap u' h p _ rfl rfl x

lemma HOn_congr {k : Sh.Piece f U V} {k' : Sh.Piece f' U V}
    (hk : ∀ p (e : f p = f' p) x, e ▸ k.app p x = k'.app p x)
    (i : ℤ) : u.HOn k i = u'.HOn k' i :=
  AbSh.Arrow.HOn_congr (u.arrow_congr u' e h) hk i

lemma H_congr (i : ℤ) : u.H i = u'.H i :=
  congrArg (fun v => v.H i) (u.arrow_congr u' e h)

end

lemma precomp_HOn (u : Map φ M N) (v : M'.Hom M) (k : Sh.Piece f U V) (i : ℤ) :
    (u.precomp v).HOn k i = (u.HOn k i).comp (v.HOn U i) := by
  rw [← ofId_HOn, ← comp_HOn]
  exact HOn_congr _ _ (Geom.id_comp _).symm (fun _ => rfl) (fun _ _ _ => rfl) _

lemma precomp_H (u : Map φ M N) (v : M'.Hom M) (i : ℤ) :
    (u.precomp v).H i = (u.H i).comp (v.H i) :=
  u.precomp_HOn v (.unit f _) i

lemma postcomp_HOn (u : Map φ M N) (v : N.Hom N') (k : Sh.Piece f U V) (i : ℤ) :
    (u.postcomp v).HOn k i = (v.HOn V i).comp (u.HOn k i) := by
  rw [← ofId_HOn, ← comp_HOn]
  exact HOn_congr _ _ (Geom.comp_id _).symm (fun _ => rfl) (fun _ _ _ => rfl) _

lemma postcomp_H (u : Map φ M N) (v : N.Hom N') (i : ℤ) :
    (u.postcomp v).H i = (v.H i).comp (u.H i) :=
  u.postcomp_HOn v (.unit f _) i

lemma HOn_pre (u : Map φ M N) (k : Sh.Piece f U V) (l : V'.Hom V) (i : ℤ) :
    u.HOn (k.pre l) i = (N.resH l i).comp (u.HOn k i) :=
  u.arrow.HOn_pre k l i

lemma HOn_post (u : Map φ M N) (k : Sh.Piece f U V) (l : U.Hom U') (i : ℤ) :
    u.HOn (k.post l) i = (u.HOn k i).comp (M.resH l i) :=
  u.arrow.HOn_post k l i

variable (u : Map φ M N)
variable {α : A →+* R.Sections} {β : B →+* P.Sections}
variable (h : φ.LiesOver σ α β)
include h

lemma semilinear_arrow :
    letI := M.scalar α
    letI := N.scalar β
    u.arrow.Semilinear σ :=
  u.semilinear_ab h

lemma HOn_smul (k : Sh.Piece f U V) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.HOn k i (a • x) = σ a • u.HOn k i x :=
  letI := M.scalar α
  letI := N.scalar β
  (u.semilinear_arrow h).HOn_smul k i a x

def HOnLinear (k : Sh.Piece f U V) (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    M.HOn U i →ₛₗ[σ] N.HOn V i :=
  letI := M.scalar α
  letI := N.scalar β
  ⟨u.HOn k i, u.HOn_smul h k i⟩

lemma HOnLinear_apply (k : Sh.Piece f U V) (i : ℤ) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.HOnLinear h k i x = u.HOn k i x := rfl

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.H i (a • x) = σ a • u.H i x :=
  letI := M.scalar α
  letI := N.scalar β
  (u.semilinear_arrow h).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    M.H i →ₛₗ[σ] N.H i :=
  letI := M.scalar α
  letI := N.scalar β
  ⟨u.H i, u.H_smul h i⟩

lemma HLinear_apply (i : ℤ) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.HLinear h i x = u.H i x := rfl

end Map

/-! ### Isomorphisms -/

lemma Hom.bijective_HOn (u : M.Hom M') (U : Sh S)
    (h : ∀ p, U p → Bijective (u p)) (i : ℤ) :
    Bijective (u.HOn U i) :=
  u.ab.bijective_HOn U h i

lemma Hom.bijective_H (u : M.Hom M') (h : ∀ p, Bijective (u p)) (i : ℤ) :
    Bijective (u.H i) :=
  u.ab.bijective_H h i

lemma acyclicOn_iff_of_bijective (u : M.Hom M')
    (h : ∀ p, U p → Bijective (u p)) :
    M.AcyclicOn U ↔ M'.AcyclicOn U :=
  AbSh.acyclicOn_iff_of_bijective u.ab h

lemma acyclic_iff_of_bijective (u : M.Hom M')
    (h : ∀ p, Bijective (u p)) :
    M.Acyclic ↔ M'.Acyclic :=
  AbSh.acyclic_iff_of_bijective u.ab h

/-! ### Exact sequences -/

structure ShortExact (u : M.Hom M') (v : M'.Hom M'') : Prop where
  inj (p : S.pt) : Injective (u p)
  exact (p : S.pt) : Exact (u p) (v p)
  surj (p : S.pt) : Surjective (v p)

lemma Hom.shortExact_ker (u : M.Hom M') (h : ∀ p, Surjective (u p)) :
    ShortExact u.ker.subtype u where
  inj _ := Subtype.val_injective
  exact p x := ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩
  surj := h

lemma Sub.shortExact (D : M.Sub) : ShortExact D.subtype D.mkQ where
  inj _ := Subtype.val_injective
  exact p := by
    rw [LinearMap.exact_iff]
    rw [← Hom.ker_stalk, ← Hom.range_stalk, ker_mkQ, range_subtype]
  surj p := (D p).mkQ_surjective

namespace ShortExact

variable {u : M.Hom M'} {v : M'.Hom M''}
variable (s : ShortExact u v)
include s

lemma comp_eq_zero : v.comp u = 0 := by
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x
  exact (s.exact p).apply_apply_eq_zero _

lemma ab : AbSh.ShortExact u.ab v.ab := ⟨s.inj, s.exact, s.surj⟩

/-- Boundary map (take differential of a lift in Godement cochains). -/
def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.HOn U i →+ M.HOn U j :=
  s.ab.connOn U h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.H i →+ M.H j :=
  s.ab.conn h

lemma lesOn (U : Sh S) : Cx.LES (u.HOn U) (v.HOn U) (s.connOn U) := s.ab.lesOn U

lemma les : Cx.LES u.H v.H s.conn := s.ab.les

variable {i j : ℤ}

section
variable (α : A →+* R.Sections)

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connOn U h (a • x) = a • s.connOn U h x :=
  letI := M.scalar α
  letI := M'.scalar α
  letI := M''.scalar α
  s.ab.connOn_smul (u.linear_ab α) (v.linear_ab α) U h a x

lemma conn_smul (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.conn h (a • x) = a • s.conn h x :=
  s.connOn_smul α (Sh.const S Unit) h a x

def connOnLinear (U : Sh S) (h : i + 1 = j) :
    letI := M.scalar α
    letI := M''.scalar α
    M''.HOn U i →ₗ[A] M.HOn U j :=
  letI := M.scalar α
  letI := M''.scalar α
  ⟨s.connOn U h, s.connOn_smul α U h⟩

lemma connOnLinear_apply (U : Sh S) (h : i + 1 = j) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connOnLinear α U h x = s.connOn U h x := rfl

def connLinear (h : i + 1 = j) :
    letI := M.scalar α
    letI := M''.scalar α
    M''.H i →ₗ[A] M.H j :=
  letI := M.scalar α
  letI := M''.scalar α
  ⟨s.conn h, s.conn_smul α h⟩

lemma connLinear_apply (h : i + 1 = j) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connLinear α h x = s.conn h x := rfl

end

lemma mapsRes (k : U'.Hom U) :
    (s.lesOn U).Maps (s.lesOn U') (M.resH k) (M'.resH k) (M''.resH k) :=
  s.ab.mapsRes k

lemma connOn_res (k : U'.Hom U) (h : i + 1 = j) (x) :
    s.connOn U' h (M''.resH k i x) = M.resH k j (s.connOn U h x) :=
  s.ab.connOn_res k h x

section
variable {D : ModSh R} {D' : ModSh R} {D'' : ModSh R}
variable {u' : D.Hom D'} {v' : D'.Hom D''} (t : ShortExact u' v')
variable (a : M.Hom D) (b : M'.Hom D') (c : M''.Hom D'')
variable (hu : u'.comp a = b.comp u) (hv : v'.comp b = c.comp v)
include hu hv

lemma mapsOn (U : Sh S) :
    (s.lesOn U).Maps (t.lesOn U) (a.HOn U) (b.HOn U) (c.HOn U) :=
  s.ab.mapsOn t.ab a.ab b.ab c.ab (congrArg Hom.ab hu) (congrArg Hom.ab hv) U

lemma maps : s.les.Maps t.les a.H b.H c.H :=
  s.mapsOn t a b c hu hv (Sh.const S Unit)

lemma connOn_natural (U : Sh S) (h : i + 1 = j) (x) :
    t.connOn U h (c.HOn U i x) = a.HOn U j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsOn t a b c hu hv U).comm_δ h) x

lemma conn_natural (h : i + 1 = j) (x) :
    t.conn h (c.H i x) = a.H j (s.conn h x) :=
  DFunLike.congr_fun ((s.maps t a b c hu hv).comm_δ h) x

end

section
variable {N'' : ModSh P}
variable {u' : N.Hom N'} {v' : N'.Hom N''} (t : ShortExact u' v')
variable (a : Map φ M N) (b : Map φ M' N') (c : Map φ M'' N'')
variable (hu : a.postcomp u' = b.precomp u) (hv : b.postcomp v' = c.precomp v)
include hu hv

omit s hv in
lemma arrow_square : u'.ab.arrow.comp a.arrow = b.arrow.comp u.ab.arrow := by
  refine AbSh.Arrow.ext_apply ((Geom.comp_id f).trans (Geom.id_comp f).symm) ?_
  intro p _ x
  exact congrArg (fun w => w.stalk p x) hu

lemma mapsArrowOn (k : Sh.Piece f U V) :
    (s.lesOn U).Maps (t.lesOn V) (a.HOn k) (b.HOn k) (c.HOn k) :=
  s.ab.mapsArrowOn t.ab a.arrow b.arrow c.arrow (arrow_square a b hu) (arrow_square b c hv)
    k k k (fun _ _ _ => rfl) (fun _ _ _ => rfl)

lemma mapsArrow : s.les.Maps t.les a.H b.H c.H :=
  s.mapsArrowOn t a b c hu hv (.unit f (Sh.const T Unit))

lemma connOn_arrow (k : Sh.Piece f U V) (h : i + 1 = j) (x) :
    t.connOn V h (c.HOn k i x) = a.HOn k j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsArrowOn t a b c hu hv k).comm_δ h) x

lemma conn_arrow (h : i + 1 = j) (x) :
    t.conn h (c.H i x) = a.H j (s.conn h x) :=
  DFunLike.congr_fun ((s.mapsArrow t a b c hu hv).comm_δ h) x

end

lemma acyclicOn_mid (l : M.AcyclicOn U) (r : M''.AcyclicOn U) : M'.AcyclicOn U :=
  s.ab.acyclicOn_mid l r

lemma acyclicOn_right (l : M.AcyclicOn U) (m : M'.AcyclicOn U) : M''.AcyclicOn U :=
  s.ab.acyclicOn_right l m

lemma acyclic_mid (l : M.Acyclic) (r : M''.Acyclic) : M'.Acyclic :=
  s.ab.acyclic_mid l r

lemma acyclic_right (l : M.Acyclic) (m : M'.Acyclic) : M''.Acyclic :=
  s.ab.acyclic_right l m

lemma surjective_sections (h : M.Acyclic) : Surjective v.sections :=
  s.ab.surjective_onSection_of_acyclicOn h

lemma surjective_sec (U : S.Obj) (h : M.AcyclicOn (S.yon U)) : Surjective (v.sec U) :=
  s.ab.surjective_onSection_of_acyclicOn h

end ShortExact

end ModSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
section

/-!
# Direct-image and slice criteria for cohomology

* The `IsPush` condition on arrows of (complexes of) sheaves, via
  `Geom.IsPush` on sheets. Thus `IsPush` says that the arrow identifies
  its source with the (termwise) direct image.
* The induced map on cohomology is bijective if there is a basis over
  whose preimages the target is acyclic, or along a closed embedding.
* Consequently the same holds for sheaves of modules.
* Also slice wrappers. On spaces, the slice criterion of `Geo.Topos.Slice`
  is equivalent to homeomorphism on the étalé spaces via `k.etaleMap`.
  This gives the `TopSite.LocalSlice` assembly step.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

section General

variable {S T : Site}

namespace AbSh.Arrow

variable {A : AbSh S} {B : AbSh T} {u : A.Arrow B}

/-- An arrow identifies its source with direct image. -/
def IsPush (u : A.Arrow B) : Prop :=
  u.base.IsPush (a := B.sheets) (b := A.sheets) ⟨fun p => u.app p, u.map⟩

lemma IsPush.bijective_onSection (h : u.IsPush) (U : Sh S) :
    Bijective (u.onSection (.canonical _ U)) :=
  Geom.IsPush.bijective h U.sheets

lemma isPush_iff_chart :
    u.IsPush ↔ ∀ U, Bijective (u.onSection (U := S.yon U)
      (V := u.base.overSh U) (.chart ((u.base.over U).id))) :=
  Geom.isPush_iff_sec

end AbSh.Arrow

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T} {u : A.Arrow B}

/-- An arrow identifies its source with termwise direct image. -/
def IsPush (u : A.Arrow B) : Prop :=
  ∀ i, (u.term i).IsPush

lemma IsPush.bijective_onSection (h : u.IsPush) (U : Sh S) (i : ℤ) :
    Bijective ((u.onSection (.canonical _ U)).f i) :=
  (h i).bijective_onSection U

private lemma cong {u v : A.Arrow B} (e : u = v) (p : T.pt) : HEq (u.app p) (v.app p) := by
  cases e; rfl

lemma counit_adjoint_app (u : A.Arrow B) (p : T.pt) :
    ((u.base.counitCx B).app p).comp ((u.base.adjoint u rfl).app (u.base p)) = u.app p :=
  eq_of_heq (cong (u.base.counit_adjoint u rfl) p)

lemma isPush_iff_adjoint :
    u.IsPush ↔ ∀ i q, Bijective (((u.base.adjoint u rfl).app q).f i) := by
  refine forall_congr' fun i => ?_
  let a : (u.base.pullSheets (A.sheets i)).Hom (B.sheets i) :=
    ⟨fun p => (u.term i).app p, (u.term i).map⟩
  let b : (A.sheets i).Hom (u.base.pushSheets (B.sheets i)) :=
    ⟨fun q => ((u.base.adjoint u rfl).app q).f i, (u.base.adjoint u rfl).map i⟩
  have e : u.base.transpose a = b :=
    u.base.transpose_unique _ _ fun p x => Cx.Hom.congr_f (u.counit_adjoint_app p) x
  change (∀ q, Bijective (u.base.transpose a q)) ↔ _
  rw [e]
  rfl
lemma IsPush.qiso_adjoint (h : u.IsPush) :
    (u.base.adjoint u rfl).Qiso :=
  fun q => Cx.Hom.qiso_of_bijective _ fun i => isPush_iff_adjoint.mp h i q

lemma IsPush.boundedBelow (h : u.IsPush) (hb : B.BoundedBelow) : A.BoundedBelow := by
  obtain ⟨m,hm⟩ := hb.pushCx u.base
  refine ⟨m,fun q i hi => ?_⟩
  have := hm q i hi
  exact (isPush_iff_adjoint.mp h i q).1.subsingleton

lemma IsPush.qiso_Radjoint (h : u.IsPush) (hp : (u.base.pushToR B).Qiso) :
    (u.base.Radjoint u rfl).Qiso :=
  hp.comp h.qiso_adjoint

end CxSh.Arrow

lemma AbSh.Arrow.IsPush.single {A : AbSh S} {B : AbSh T} {u : A.Arrow B}
    (h : u.IsPush) (n : ℤ) : (u.single n).IsPush := by
  intro i
  rw [isPush_iff_chart]
  intro U
  let k : Sh.Piece u.base (S.yon U) (u.base.overSh U) := .chart ((u.base.over U).id)
  change Bijective (((u.single n).onSection k).f i)
  apply ((A.singleSections_bijective (S.yon U) n i).of_comp_iff _).mp
  change Bijective ((((u.single n).onSection k).comp (A.singleSections _ n)).f i)
  rw [singleSections]
  have b : Bijective (u.onSection k) := isPush_iff_chart.mp h U
  exact (B.singleSections_bijective _ n i).comp
    ⟨Cx.single.map_f_injective n i _ b.1, Cx.single.map_f_surjective n i _ b.2⟩

variable {U : Sh S} {V : Sh T}

/-- Over any piece exhibiting the target sheet as inverse image of the
source sheet, derived counit induces a qiso on cochains. -/
lemma Geom.Rcounit_qiso_onCochains (f : Geom T S)
    {B : CxSh T} (hb : B.BoundedBelow)
    (k : Sh.Piece f U V) (hk : ∀ p, Bijective (k.app p)) :
    ((f.Rcounit B).onCochains k).Qiso := by
  apply (f.Rpush_intoCochains_qiso hb U).cancel_right
  rw [← CxSh.Arrow.intoCochains]
  apply (B.god_intoCochains_qiso hb V).comp
  apply Cx.Hom.qiso_of_bijective
  intro i
  exact (k.hom.precomp_bijective hk (B.god.sheets i)).comp
    (f.pushSection_bijective B.god U i)

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T}

lemma Radjoint_onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    ((u.base.Rcounit B).onCochains k).comp ((u.base.Radjoint u rfl).onCochains U) =
      (B.augment.onCochains V).comp (u.onCochains k) := by
  rw [← Hom.onCochains_arrow, ← Hom.onCochains_arrow, ← onCochains_comp, ← onCochains_comp]
  exact onCochains_congr (u.base.Rcounit_Radjoint u rfl) (fun _ _ _ => rfl)

lemma qiso_onCochains_of_Radjoint (u : A.Arrow B) (hb : B.BoundedBelow)
    (h : (u.base.Radjoint u rfl).Qiso)
    (k : Sh.Piece u.base U V) (hk : ∀ p, Bijective (k.app p)) :
    (u.onCochains k).Qiso := by
  apply ((B.augment_qiso hb).onCochains V).cancel_left
  rw [← Radjoint_onCochains]
  exact (u.base.Rcounit_qiso_onCochains hb k hk).comp (h.onCochains U)

lemma qisoRg_of_Radjoint (u : A.Arrow B) (hb : B.BoundedBelow)
    (h : (u.base.Radjoint u rfl).Qiso) : u.rg.Qiso :=
  u.qiso_onCochains_of_Radjoint hb h (.unit _ _) (fun _ => bijective_id)

lemma IsPush.qiso_onCochains {u : A.Arrow B} (h : u.IsPush)
    (hb : B.BoundedBelow) (hp : (u.base.pushToR B).Qiso)
    (k : Sh.Piece u.base U V) (hk : ∀ p, Bijective (k.app p)) :
    (u.onCochains k).Qiso :=
  u.qiso_onCochains_of_Radjoint hb (h.qiso_Radjoint hp) k hk

lemma IsPush.qiso_rg {u : A.Arrow B} (h : u.IsPush)
    (hb : B.BoundedBelow) (hp : (u.base.pushToR B).Qiso) : u.rg.Qiso :=
  u.qisoRg_of_Radjoint hb (h.qiso_Radjoint hp)

end CxSh.Arrow

namespace AbSh

/-- Acyclic for direct image: direct image computes derived direct image. -/
def AcyclicFor (B : AbSh T) (f : Geom T S) : Prop :=
  (f.pushToR (B.single 0)).Qiso

lemma acyclicFor_of_often {B : AbSh T} {f : Geom T S}
    (h : ∀ q, Site.OftenChart q (fun U => B.AcyclicOn (f.overSh U))) :
    B.AcyclicFor f :=
  f.pushToR_qiso_of_often fun q => (h q).mono fun _ hu => (B.acyclicOn_iff_qiso _ 0).mp hu

variable {A : AbSh S} {B : AbSh T} {u : A.Arrow B}

lemma Arrow.IsPush.bijective_HOn (h : u.IsPush) (hb : B.AcyclicFor u.base)
    (k : Sh.Piece u.base U V) (hk : ∀ p, Bijective (k.app p)) (i : ℤ) :
    Bijective (u.HOn k i) :=
  (h.single 0).qiso_onCochains (single.boundedBelow B 0) hb k hk i

lemma Arrow.IsPush.bijective_H (h : u.IsPush) (hb : B.AcyclicFor u.base) (i : ℤ) :
    Bijective (u.H i) :=
  (h.single 0).qiso_rg (single.boundedBelow B 0) hb i

end AbSh

namespace ModSh

variable {R : RingSh S} {P : RingSh T} {f : Geom T S}
variable {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P}
variable {u : Map φ M N}

abbrev AcyclicFor (N : ModSh P) (f : Geom T S) := N.ab.AcyclicFor f

lemma Map.IsPush.arrow (h : u.IsPush) : u.arrow.IsPush := h

lemma Map.IsPush.bijective_HOn (h : u.IsPush) (hn : N.AcyclicFor f)
    (k : Sh.Piece f U V) (hk : ∀ p, Bijective (k.app p)) (i : ℤ) :
    Bijective (u.HOn k i) :=
  h.arrow.bijective_HOn hn k hk i

lemma Map.IsPush.bijective_H (h : u.IsPush) (hn : N.AcyclicFor f) (i : ℤ) :
    Bijective (u.H i) :=
  h.arrow.bijective_H hn i

end ModSh

section

variable {U' : Sh S}

lemma CxSh.res_qiso (A : CxSh S) (k : U'.Hom U) (hk : ∀ p, Bijective (k.app p)) :
    (A.res k).Qiso :=
  (A.res k).qiso_of_bijective fun i => k.precomp_bijective hk (A.sheets i)

lemma AbSh.resH_bijective (A : AbSh S) (k : U'.Hom U) (hk : ∀ p, Bijective (k.app p)) (i : ℤ) :
    Bijective (A.resH k i) :=
  (A.single 0).god.res_qiso k hk i

lemma AbSh.acyclicOn_res_iff (A : AbSh S) (k : U'.Hom U) (hk : ∀ p, Bijective (k.app p)) :
    A.AcyclicOn U' ↔ A.AcyclicOn U := by
  constructor
  · intro h i hi; have := h i hi
    exact (A.resH_bijective k hk i).1.subsingleton
  · intro h i hi; have := h i hi
    exact (A.resH_bijective k hk i).2.subsingleton

end

end General

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Acyclicity over a topological space -/

/-- Piece from an inclusion into the preimage of an open. -/
def Geom.pieceLE (f : Geom (TopSite Y) (TopSite X))
    {U : Opens X} {V : Opens Y} (h : V ≤ f.invOpen U) :
    Sh.Piece f ((TopSite X).yon U) ((TopSite Y).yon V) :=
  .chart ⟨fun _ x => ⟨h x.down⟩, fun _ _ _ => TopSite.over_good ..⟩

def Geom.pieceInvOpen (f : Geom (TopSite Y) (TopSite X)) (U : Opens X) :
    Sh.Piece f ((TopSite X).yon U) ((TopSite Y).yon (f.invOpen U)) :=
  f.pieceLE le_rfl

lemma AbSh.acyclicOn_overSh_iff (A : AbSh (TopSite Y))
    (f : Geom (TopSite Y) (TopSite X)) (U : Opens X) :
    A.AcyclicOn (f.overSh U) ↔ A.AcyclicOn ((TopSite Y).yon (f.invOpen U)) :=
  let k : ((TopSite Y).yon (f.invOpen U)).Hom (f.overSh U) :=
    ⟨fun _ x => x, fun _ _ _ => TopSite.over_good ..⟩
  (A.acyclicOn_res_iff k (fun _ => bijective_id)).symm

lemma AbSh.acyclicFor_of_opens (A : AbSh (TopSite Y))
    (f : Geom (TopSite Y) (TopSite X))
    (h : ∀ (x : X) (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ A.AcyclicOn ((TopSite Y).yon (f.invOpen V))) :
    A.AcyclicFor f := by
  apply acyclicFor_of_often
  intro x U hx

  obtain ⟨V,hxV,hle,hV⟩ := h x U hx.down
  exact ⟨V, ⟨hxV⟩, hle.hom, rfl, (A.acyclicOn_overSh_iff f V).mpr hV⟩

lemma AbSh.acyclicOn_top_iff (A : AbSh (TopSite X)) :
    A.AcyclicOn ((TopSite X).yon (⊤ : Opens X)) ↔ A.Acyclic :=
  A.acyclicOn_res_iff (U' := (TopSite X).yon (⊤ : Opens X))
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩
    (fun _ => ⟨fun x y _ => by cases x; cases y; rfl, fun _ => ⟨⟨trivial⟩,rfl⟩⟩)

/-! ### Closed embeddings -/

variable {f : Geom (TopSite Y) (TopSite X)}
variable {B : CxSh (TopSite Y)} {B' : CxSh (TopSite Y)}
variable {A : CxSh (TopSite X)}

lemma Geom.counitCx_bijective (hf : IsInducing f) (y : Y) (i : ℤ) :
    Bijective (((f.counitCx B).app y).f i) :=
  Geom.counit_bijective hf (B.sheets i) y

lemma Geom.counitCx_qiso (hf : IsInducing f) : (f.counitCx B).Qiso :=
  fun y => Cx.Hom.qiso_of_bijective _ (Geom.counitCx_bijective hf y)

lemma Geom.subsingleton_pushCx (f : Geom (TopSite Y) (TopSite X))
    (B : CxSh (TopSite Y)) {x : X} (hx : x ∉ closure (Set.range f)) (i : ℤ) :
    Subsingleton (((f.pushCx B).stalk x).E i) :=
  f.subsingleton_push (B.sheets i) hx

lemma Geom.acyclic_pushCx (f : Geom (TopSite Y) (TopSite X))
    (B : CxSh (TopSite Y)) {x : X} (hx : x ∉ closure (Set.range f)) :
    ((f.pushCx B).stalk x).Acyclic := by
  intro i
  have := f.subsingleton_pushCx B hx i
  infer_instance

private lemma qiso_into_push_closed (hf : IsClosedEmbedding f)
    (u : A.Hom (f.pushCx B)) (h : ((f.counitCx B).comp u.arrow).Qiso)
    (ha : ∀ x ∉ Set.range f, (A.stalk x).Acyclic) : u.Qiso := by
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := hx
    exact (Geom.counitCx_qiso (B := B) hf.isInducing y).cancel_left (h y)
  · intro i
    have h₁ := ha x hx i
    have h₂ := f.acyclic_pushCx B (by rwa [hf.isClosed_range.closure_eq]) (x := x) i
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma CxSh.Hom.Qiso.push_closed {u : B.Hom B'} (h : u.Qiso)
    (hf : IsClosedEmbedding f) : (u.push f).Qiso := by
  apply qiso_into_push_closed hf
  · rw [counit_push]
    exact fun y => (h y).comp (Geom.counitCx_qiso hf.isInducing y)
  · intro x hx
    exact f.acyclic_pushCx B (by rwa [hf.isClosed_range.closure_eq])

lemma Geom.qiso_pushToR_closed (hf : IsClosedEmbedding f) (hb : B.BoundedBelow) :
    (f.pushToR B).Qiso :=
  (B.augment_qiso hb).push_closed hf

namespace CxSh.Arrow
variable (u : A.Arrow B) (hf : IsClosedEmbedding u.base)
variable (hu : u.Qiso) (ha : ∀ x ∉ Set.range u.base, (A.stalk x).Acyclic)
include hf hu ha

lemma qiso_adjoint_of_closed :
    (u.base.adjoint u rfl).Qiso :=
  qiso_into_push_closed hf _ (by rwa [Geom.counit_adjoint]) ha

lemma qiso_Radjoint_of_closed (hb : B.BoundedBelow) :
    (u.base.Radjoint u rfl).Qiso :=
  (Geom.qiso_pushToR_closed hf hb).comp (u.qiso_adjoint_of_closed hf hu ha)

lemma qiso_rg_of_closed (hb : B.BoundedBelow) :
    u.rg.Qiso :=
  u.qisoRg_of_Radjoint hb (u.qiso_Radjoint_of_closed hf hu ha hb)

end CxSh.Arrow

lemma AbSh.acyclicFor_closed (M : AbSh (TopSite Y)) (hf : IsClosedEmbedding f) :
    M.AcyclicFor f :=
  Geom.qiso_pushToR_closed hf (single.boundedBelow M 0)

lemma ModSh.Map.IsPush.bijective_H_closed
    {R : RingSh (TopSite X)} {P : RingSh (TopSite Y)} {φ : RingSh.Map f R P}
    {M : ModSh R} {N : ModSh P} {u : Map φ M N} (h : u.IsPush)
    (hf : IsClosedEmbedding f) (i : ℤ) :
    Bijective (u.H i) :=
  h.bijective_H (N.ab.acyclicFor_closed hf) i

/-! ### Slice invariance on spaces -/

/-- Identify points of the étalé space with total points of a sheaf. -/
def Sh.etaleTotalEquiv (U : Sh (TopSite X)) : U.sheets.Total ≃ U.Total where
  toFun z := ⟨z.base, z.fiber⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Sh.Piece

variable {U : Sh (TopSite X)} {V : Sh (TopSite Y)}

/-- `total` as a map of étalé spaces. -/
def etaleMap (k : Piece f U V) (z : V.sheets.Total) : U.sheets.Total :=
  ⟨f z.base, k.app _ z.fiber⟩

lemma continuous_etaleMap (k : Piece f U V) : Continuous k.etaleMap := by
  obtain ⟨g,rfl⟩ := TopSite.map_bijective.surjective f
  exact Sheets.Total.continuous_iff.mpr fun _ s =>
    (Sheets.good_pull_iff_continuous g).mp (k.hom.map s.good)

lemma bijective_etaleMap_iff (k : Piece f U V) :
    Bijective k.etaleMap ↔ Bijective k.total := by
  rw [← U.etaleTotalEquiv.bijective.of_comp_iff']
  exact V.etaleTotalEquiv.bijective.of_comp_iff k.total

lemma isHomeomorph_etaleMap (k : Piece f U V)
    (hf : IsLocalHomeomorph f) (hk : Bijective k.total) :
    IsHomeomorph k.etaleMap := by
  have h : IsLocalHomeomorph k.etaleMap :=
    (show IsLocalHomeomorph (Sheets.Total.base ∘ k.etaleMap)
      from hf.comp (Sheets.Total.isLocalHomeomorph_base V.sheets)).of_comp
      (Sheets.Total.isLocalHomeomorph_base U.sheets) k.continuous_etaleMap
  exact ⟨k.continuous_etaleMap, h.isOpenMap, k.bijective_etaleMap_iff.mpr hk⟩

private lemma chart_ext {P : Opens X} (z z' : ((TopSite X).yon P).Total) (e : z.1 = z'.1) :
    z = z' := by
  obtain ⟨x,⟨_⟩⟩ := z
  obtain ⟨y,⟨_⟩⟩ := z'
  obtain rfl : x = y := e
  rfl

lemma chart_bijective {P : Opens X} {Q : Opens Y}
    (k : Piece f ((TopSite X).yon P) ((TopSite Y).yon Q)) (hk : Set.BijOn f Q P) :
    Bijective k.total := by
  constructor
  · intro z z' e
    exact chart_ext _ _ (hk.injOn z.2.down z'.2.down (congrArg Sigma.fst e))
  · intro z
    obtain ⟨y,hy,e⟩ := hk.surjOn z.2.down
    exact ⟨⟨y,⟨hy⟩⟩, chart_ext _ _ e⟩

lemma isSlice_of_homeo {k : Piece f U V} (hk : IsHomeomorph k.etaleMap) :
    k.IsSlice where
  bijective := k.bijective_etaleMap_iff.mp hk.bijective
  refine := by
    intro (P : Opens X) l (Q : Opens Y) m a e y hy
    let s : V.sheets.Sec Q := m
    -- The composite Q → V → U is open embedding. Moreover,
    -- its image lies on the graph of l.
    have ho : IsOpen (f.pt '' Q) := by
      have h := ((Sheets.Total.isOpenMap_base U.sheets).comp hk.isOpenMap)
        _ s.good.isOpen_range_graph
      rw [← Set.range_comp] at h
      change IsOpen (Set.range (f.pt ∘ (Subtype.val : Q → Y))) at h
      rwa [Set.range_comp, Subtype.range_val] at h
    let b (x : Q) : ((TopSite X).yon P).Total := ⟨f x, a.app x ⟨x.property⟩⟩
    let t (z : ((TopSite X).yon P).Total) : U.sheets.Total := ⟨z.1, l _ z.2⟩
    have et (x : Q) : k.etaleMap (V.sheets.graph s x) = t (b x) :=
      congrArg (Sheets.Total.mk _) (e x _)
    have hi : Set.InjOn f Q := by
      intro x hx z hz h
      have h' : V.sheets.graph s ⟨x,hx⟩ = V.sheets.graph s ⟨z,hz⟩ := by
        apply hk.bijective.1
        rw [et, et]
        exact congrArg t (chart_ext _ _ h)
      exact congrArg Sheets.Total.base h'
    let D : Opens X := ⟨_, ho⟩

    have hd : D ≤ P := by
      rintro _ ⟨x,hx,rfl⟩
      exact (a.app x ⟨hx⟩).down
    have hq : Q ≤ f.invOpen D := fun _ hx => ⟨_,hx,rfl⟩
    refine ⟨D,Q,(TopSite X).yonMap hd.hom,Sheets.id _,f.pieceLE hq,hy,
      chart_bijective _ hi.bijOn_image, rfl, ?_⟩
    intro q z
    rfl

lemma IsSlice.homeo {k : Piece f U V} (h : k.IsSlice) :
    IsHomeomorph k.etaleMap := by
  refine ⟨k.continuous_etaleMap, ?_, k.bijective_etaleMap_iff.mpr h.bijective⟩
  intro D hD
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨P,s,hs⟩ := (k.etaleMap z).exists_sec
  obtain ⟨Q,t,y,rfl⟩ := z.exists_sec
  -- Shrink Q so its graph lies in D and maps into the graph of s.
  let E := D ∩ k.etaleMap ⁻¹' Set.range (U.sheets.graph s)
  have ho : IsOpen E := hD.inter (s.good.isOpen_range_graph.preimage k.continuous_etaleMap)
  let J : Opens Y :=
    ⟨_, Q.isOpen.isOpenMap_subtype_val _ (ho.preimage t.good.continuous_graph)⟩
  have hy : y.val ∈ J := ⟨y, ⟨hz,hs⟩, rfl⟩
  have hj : J ≤ Q := by rintro _ ⟨x,-,rfl⟩; exact x.property
  let m : V.sheets.Sec J := t.res hj.hom
  have hm (p) (j : (TopSite Y).ptOver J p) : ⟨p,m p j⟩ ∈ E := by
    obtain ⟨x,hx,rfl⟩ := j.down; exact hx
  have hm' (p) (j : (TopSite Y).ptOver J p) :
      ∃ i, s (f p) i = k.app p (m p j) :=
    Sheets.mem_range_graph.mp (hm p j).2

  let a := f.pieceLE (show J ≤ f.invOpen P from fun p hp => (hm' p ⟨hp⟩).choose.down)
  have comm (p j) : k.app p (m p j) = s (f p) (a.app p j) :=
    (hm' p j).choose_spec.symm
  obtain ⟨P', W, u, v, b, w, bij, _, _⟩ := h.refine P s J m a comm y ⟨hy⟩
  let s' : U.sheets.Sec P' := s.comp u
  refine ⟨_, ?_, s'.good.isOpen_range_graph, ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨⟨p,j⟩,e⟩ := bij.surjective ⟨x,⟨x.property⟩⟩
    have e' : f p = x := congrArg Sigma.fst e
    refine ⟨_, (hm p (v p j)).1, ?_⟩
    rcases x with ⟨x,hx⟩
    obtain rfl : f p = x := e'
    exact congrArg (Sheets.Total.mk _) (comm p _)
  · exact ⟨⟨f y, (b.app y w).down⟩, congrArg (Sheets.Total.mk _) (comm y ⟨hy⟩).symm⟩

lemma isSlice_iff (k : Piece f U V) : k.IsSlice ↔ IsHomeomorph k.etaleMap :=
  ⟨IsSlice.homeo, isSlice_of_homeo⟩

lemma isSlice_of_local (k : Piece f U V)
    (hf : IsLocalHomeomorph f) (hk : Bijective k.total) :
    k.IsSlice :=
  isSlice_of_homeo (k.isHomeomorph_etaleMap hf hk)

end Sh.Piece

lemma CxSh.Arrow.IsPull.dataMap_local {u : A.Arrow B} (hu : u.IsPull)
    (hf : IsLocalHomeomorph u.base) (p : Y) (i : ℤ) :
    Bijective (u.dataMap p i) := by
  obtain ⟨D,hD,hp,hi⟩ := hf.isLocallyInjective p
  let Q : Opens Y := ⟨D,hD⟩
  let P : Opens X := ⟨_, hf.isOpenMap _ hD⟩
  let k := u.base.pieceLE (show Q ≤ u.base.invOpen P from fun _ hx => ⟨_,hx,rfl⟩)
  exact hu.dataMap_of_slice (k.isSlice_of_local hf (k.chart_bijective hi.bijOn_image)) p ⟨hp⟩ i

theorem TopSite.LocalSlice.assemblyStep.{a,b} : TopSite.LocalSlice.{a,b} where
  dataMap _ hf hu := hu.dataMap_local hf
  onCochains _ hf hu _ _ k hk := hu.onCochains_of_slice (k.isSlice_of_local hf hk)

/-! ### Restricting to opens -/

namespace Geom

variable (f : Geom (TopSite Y) (TopSite X))

/-- Piece from global to an open. -/
def pieceOpen {U : Opens X} (h : ∀ y, f y ∈ U) :
    Sh.Piece f ((TopSite X).yon U) (Sh.const (TopSite Y) Unit) :=
  .chart ⟨fun y _ => ⟨h y⟩, fun _ _ _ => TopSite.over_good ..⟩

lemma isSlice_pieceOpen {U : Opens X} (h : ∀ y, f y ∈ U)
    (hf : IsOpenEmbedding f) (hs : (U : Set X) ⊆ Set.range f) :
    (f.pieceOpen h).IsSlice := by
  refine Sh.Piece.isSlice_of_local _ hf.isLocalHomeomorph ⟨?_,?_⟩
  · rintro ⟨y,⟨⟩⟩ ⟨z,⟨⟩⟩ e
    obtain rfl : y = z := hf.injective (congrArg Sigma.fst e)
    rfl
  · rintro ⟨x,⟨hx⟩⟩
    obtain ⟨y,rfl⟩ := hs hx
    exact ⟨⟨y,()⟩, rfl⟩

end Geom

namespace AbSh.Arrow

section
variable {S T : Site}
variable {M : AbSh S} {N : AbSh T}
variable {U : Sh S} {V : Sh T}

lemma bijective_HOn_of_slice (u : M.Arrow N) {k : Sh.Piece u.base U V}
    (hk : k.IsSlice) (h : ∀ p, V p → Bijective (u.app p)) (i : ℤ) :
    Bijective (u.HOn k i) :=
  (u.single 0).qiso_onCochains_of_slice hk (fun p x =>
    Cx.Hom.qiso_of_bijective _ fun _ =>
    ⟨Cx.single.map_f_injective _ _ _ (h p x).1, Cx.single.map_f_surjective _ _ _ (h p x).2⟩) i

lemma acyclicOn_iff_of_slice (u : M.Arrow N) {k : Sh.Piece u.base U V}
    (hk : k.IsSlice) (h : ∀ p, V p → Bijective (u.app p)) :
    M.AcyclicOn U ↔ N.AcyclicOn V := by
  constructor
  · intro hm i hi; have := hm i hi
    exact (u.bijective_HOn_of_slice hk h i).2.subsingleton
  · intro hn i hi; have := hn i hi
    exact (u.bijective_HOn_of_slice hk h i).1.subsingleton

end

variable {M : AbSh (TopSite X)} {N : AbSh (TopSite Y)}
variable {U : Opens X}

lemma bijective_HOn_pieceOpen (u : M.Arrow N) (h : ∀ y, u.base y ∈ U)
    (hf : IsOpenEmbedding u.base) (hs : (U : Set X) ⊆ Set.range u.base)
    (hu : ∀ y, Bijective (u.app y)) (i : ℤ) :
    Bijective (u.HOn (u.base.pieceOpen h) i) :=
  u.bijective_HOn_of_slice (u.base.isSlice_pieceOpen h hf hs) (fun p _ => hu p) i

lemma acyclicOn_iff_open (u : M.Arrow N)
    (hf : IsOpenEmbedding u.base) (hs : Set.range u.base = (U : Set X))
    (hu : ∀ y, Bijective (u.app y)) :
    M.AcyclicOn ((TopSite X).yon U) ↔ N.Acyclic :=
  u.acyclicOn_iff_of_slice
    (u.base.isSlice_pieceOpen (fun y => hs.le (Set.mem_range_self y)) hf hs.ge)
    (fun p _ => hu p)

end AbSh.Arrow

lemma ModSh.Map.acyclicOn_iff_open {R : RingSh (TopSite X)} {P : RingSh (TopSite Y)}
    {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P} {U : Opens X}
    (u : Map φ M N) (hf : IsOpenEmbedding f) (hs : Set.range f = (U : Set X))
    (hu : ∀ y, Bijective (u y)) :
    M.AcyclicOn ((TopSite X).yon U) ↔ N.Acyclic :=
  u.arrow.acyclicOn_iff_open hf hs hu

end Top
end OAI.NumberTheory.Transcendence

end
end
end
