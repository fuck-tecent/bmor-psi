import Mathlib.Algebra.Module.RingHom
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part001Map
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part037PushCx

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.ModSh.IsPush
section

/-!
# Detecting pushforwards

A map `u : f⁻¹B → A` exhibits `B` as `f_* A` iff its transpose is
bijective on stalks. Tests on chart sections, universal property, and
composition for this condition (`Geom.IsPush`). This file doesn't require
any additive structure; later used also for modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}

namespace Sheets.Hom

variable {A : X.pt → Type*} {B : X.pt → Type*} {D : X.pt → Type*}
  {a : Sheets A} {b : Sheets B} (g : a.Hom b)

lemma postcomp_injective (h : ∀ p, Injective (g p)) (d : Sheets D) :
    Injective (fun u : d.Hom a ↦ g.comp u) :=
  fun _ _ e ↦ Hom.ext <| funext fun p ↦ funext fun x ↦
    h p (congrArg (fun u : d.Hom b ↦ u p x) e)

lemma precomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : b.Hom d ↦ u.comp g) := by
  let e p := Equiv.ofBijective (g p) (h p)
  let k : b.Hom a := ⟨fun p ↦ (e p).symm, fun _ _ hs ↦
    g.map.reflect (fun p ↦ (h p).injective)
      (hs.congr fun p _ ↦ ((e p).apply_symm_apply _).symm)⟩
  exact (show b.Hom d ≃ a.Hom d from {
    toFun u := u.comp g
    invFun u := u.comp k
    left_inv u := by apply Sheets.Hom.ext; funext p x; exact congrArg (u p) ((e p).apply_symm_apply x)
    right_inv u := by apply Sheets.Hom.ext; funext p x; exact congrArg (u p) ((e p).symm_apply_apply x)
  }).bijective

lemma postcomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : d.Hom a ↦ g.comp u) := by
  have hi := fun p ↦ (h p).injective
  refine ⟨g.postcomp_injective hi d, fun u ↦ ?_⟩
  choose w hw using fun p x ↦ (h p).surjective (u p x)
  exact ⟨⟨w, fun _ _ hs ↦ g.map.reflect hi ((u.map hs).congr fun p x ↦
    (hw p _).symm)⟩, Hom.ext (funext fun p ↦ funext (hw p))⟩

lemma injective_iff_sec :
    (∀ p, Injective (g p)) ↔ ∀ U, Injective (fun s : a.Sec U ↦ g.comp s) := by
  refine ⟨fun h _ ↦ g.postcomp_injective h _, ?_⟩
  intro h p x y he
  obtain ⟨U, z, s, rfl⟩ := a.exists_sec x
  obtain ⟨V, z, i, rfl, t, rfl⟩ := a.exists_sec_over z y
  obtain ⟨W, z, j, rfl, heW⟩ :=
    local_res_eq z (g.comp (s.res i)) (g.comp t) he
  have he' : (s.res i).res j = t.res j := h W heW
  exact congrArg (fun u : a.Sec W ↦ u p z) he'

lemma bijective_iff_sec :
    (∀ p, Bijective (g p)) ↔ ∀ U, Bijective (fun s : a.Sec U ↦ g.comp s) := by
  refine ⟨fun h _ ↦ g.postcomp_bijective h _, ?_⟩
  intro h p
  refine ⟨g.injective_iff_sec.mpr (fun U ↦ (h U).injective) p, fun y ↦ ?_⟩
  obtain ⟨U, x, t, rfl⟩ := b.exists_sec y
  obtain ⟨s, rfl⟩ := (h U).surjective t
  exact ⟨s p x, rfl⟩

end Sheets.Hom

namespace Geom

variable (f : Geom X Y)
  {A : X.pt → Type*} {B : Y.pt → Type*} {C : Z.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
  {D : Y.pt → Type*} {d : Sheets D}

/-- The morphism `u : f⁻¹ B → A` exhibits `B` as `f_* A`. -/
def IsPush (u : (f.pullSheets b).Hom a) : Prop :=
  ∀ q, Bijective (f.transpose u q)

lemma isPush_counit (a : Sheets A) : f.IsPush (f.counit a) := by
  intro q
  rw [transpose_counit]
  exact bijective_id

variable {f} {u : (f.pullSheets b).Hom a}

lemma IsPush.bijective (hu : f.IsPush u) (d : Sheets D) :
    Bijective (fun v : d.Hom b ↦ u.comp (f.pullHom v)) := by
  have he : (fun v : d.Hom b ↦ u.comp (f.pullHom v)) =
      (f.adj d a).symm ∘ (f.transpose u).comp := by
    funext v
    apply Sheets.Hom.ext; funext p x
    exact (f.counit_transpose u p (v _ x)).symm
  rw [he]
  exact (f.adj d a).symm.bijective.comp ((f.transpose u).postcomp_bijective hu d)

lemma IsPush.ext (hu : f.IsPush u) {v w : d.Hom b}
    (h : ∀ p x, u p (v (f p) x) = u p (w (f p) x)) : v = w :=
  (hu.bijective d).injective (Sheets.Hom.ext <| funext fun p ↦ funext (h p))

lemma isPush_iff_sec :
    f.IsPush u ↔ ∀ U : Y.Obj, Bijective (fun s : b.Sec U ↦ u.comp (f.pullSec s)) := by
  unfold IsPush
  rw [Sheets.Hom.bijective_iff_sec]
  refine forall_congr' fun U ↦ ?_
  have he : (fun s : b.Sec U ↦ u.comp (f.pullSec s)) =
      f.fromPushSec ∘ (f.transpose u).comp := by
    funext s
    apply Sheets.Hom.ext; funext p x
    exact (f.counit_transpose u p (s _ x)).symm
  rw [he]
  symm
  apply Bijective.of_comp_iff'
  exact (show (f.pushSheets a).Sec U ≃ (f.over U).Hom a from {
    toFun := f.fromPushSec
    invFun := f.pushSec
    left_inv := f.pushSec_fromPushSec
    right_inv := f.fromPushSec_pushSec }).bijective

lemma IsPush.bijective_sec (hu : f.IsPush u) (U : Y.Obj) :
    Bijective (fun s : b.Sec U ↦ u.comp (f.pullSec s)) :=
  isPush_iff_sec.mp hu U

/-- Lift a morphism through an arbitrary model of the pushforward. -/
def IsPush.lift (hu : f.IsPush u) (w : (f.pullSheets d).Hom a) : d.Hom b :=
  ((hu.bijective d).surjective w).choose

lemma IsPush.lift_apply (hu : f.IsPush u) (w : (f.pullSheets d).Hom a)
    (p : X.pt) (x : D (f p)) :
    u p (hu.lift w (f p) x) = w p x :=
  congrArg (fun z : (f.pullSheets d).Hom a ↦ z p x)
    ((hu.bijective d).surjective w).choose_spec

lemma IsPush.ext₂ (hu : f.IsPush u)
    {E : Y.pt → Type*} {e : Sheets E} {v w : ∀ q, D q → E q → B q}
    (hv : d.Map₂ e b v) (hw : d.Map₂ e b w)
    (h : ∀ p x y, u p (v (f p) x y) = u p (w (f p) x y))
    (q : Y.pt) (x : D q) (y : E q) : v q x y = w q x y := by
  obtain ⟨U, z, s, rfl⟩ := d.exists_sec x
  obtain ⟨V, z, i, rfl, t, rfl⟩ := e.exists_sec_over z y
  have he : hv.post (s.res i) t = hw.post (s.res i) t := hu.ext (fun _ _ ↦ h _ _ _)
  exact congrArg (fun r : b.Sec V ↦ r q z) he

lemma IsPush.ext₀ (hu : f.IsPush u) {v w : ∀ q, B q}
    (hv : b.Global v) (hw : b.Global w)
    (h : ∀ p, u p (v (f p)) = u p (w (f p))) (q : Y.pt) : v q = w q := by
  have he : b.mkGlobal v hv = b.mkGlobal w hw := hu.ext (fun _ _ ↦ h _)
  exact congrArg (fun r : b.Sections ↦ r q ()) he

lemma IsPush.comp_iff (hu : f.IsPush u)
    {g : Geom Y Z} (v : (g.pullSheets c).Hom b)
    (w : ((g.comp f).pullSheets c).Hom a)
    (hw : ∀ p x, w p x = u p (v (f p) x)) :
    (g.comp f).IsPush w ↔ g.IsPush v := by
  rw [isPush_iff_sec, isPush_iff_sec]
  refine forall_congr' fun U ↦ ?_
  have he : (fun s : c.Sec U ↦ w.comp ((g.comp f).pullSec s)) =
      (fun t : (g.over U).Hom b ↦ u.comp (f.pullHom t)) ∘ (fun s ↦ v.comp (g.pullSec s)) := by
    funext s
    apply Sheets.Hom.ext; funext p x
    exact hw p (s _ x)
  rw [he]
  exact (hu.bijective (g.over U)).of_comp_iff' _

lemma IsPush.precomp_iff (hu : f.IsPush u) (v : d.Hom b) :
    f.IsPush (u.comp (f.pullHom v)) ↔ ∀ q, Bijective (v q) := by
  rw [isPush_iff_sec, Sheets.Hom.bijective_iff_sec]
  exact forall_congr' fun U ↦ (hu.bijective_sec U).of_comp_iff' v.comp

lemma IsPush.lift_bijective (hu : f.IsPush u) {w : (f.pullSheets d).Hom a}
    (hw : f.IsPush w) : ∀ q, Bijective (hu.lift w q) := by
  have he : u.comp (f.pullHom (hu.lift w)) = w :=
    Sheets.Hom.ext (funext fun p ↦ funext (hu.lift_apply w p))
  rw [← hu.precomp_iff, he]
  exact hw

lemma isPush_id_iff (u : ((id Y).pullSheets d).Hom b) :
    (id Y).IsPush u ↔ ∀ q, Bijective (u q) := by
  let v : d.Hom b := ⟨u, by rw (occs := .pos [1]) [← pull_id d]; exact u.map⟩
  exact isPush_iff_sec.trans v.bijective_iff_sec.symm

lemma IsPush.bijective_over (hu : f.IsPush u)
    {E : X.pt → Type*} {e : Sheets E}
    (k : e.Hom (f.pullSheets d)) (hk : ∀ p, Bijective (k p)) :
    Bijective (fun v : d.Hom b ↦ u.comp ((f.pullHom v).comp k)) :=
  (k.precomp_bijective hk _).comp (hu.bijective d)

end Geom

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Restrict
section

/-!
# Restriction of scalars for modules on a site

`σ.restrictMod M` is the restriction of scalars of `M` along
a ring map `σ`. We deliberately use ordinary (`semireducible`)
transparency: different module structures might be placed on the
same underlying sheaf. There is an explicit (identity on stalks)
semilinear map `σ.restrictMap M` to the original module.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {f : Geom X Y}
  {R R' : RingSh X} {S S' : RingSh Y}

namespace RingSh.Hom

variable (σ : R'.Hom R) (M : ModSh R)

/-- Restriction of scalars. -/
def restrictMod : ModSh R' where
  stalk := M
  instModule p := Module.compHom (M p) (σ p)
  sheets := M.sheets
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul h h' := M.good_smul (σ.good h) h'

def restrictStalk (p : X.pt) : σ.restrictMod M p ≃+ M p :=
  AddEquiv.refl _

lemma restrictStalk_smul (p : X.pt) (r : R' p) (x : σ.restrictMod M p) :
    σ.restrictStalk M p (r • x) = σ p r • σ.restrictStalk M p x := rfl

lemma restrictStalk_symm_smul (p : X.pt) (r : R' p) (x : M p) :
    (σ.restrictStalk M p).symm (σ p r • x) = r • (σ.restrictStalk M p).symm x := rfl

def restrictMap : ModSh.Map (Map.ofId σ) (σ.restrictMod M) M where
  stalk p := {
    __ := σ.restrictStalk M p
    map_smul' := σ.restrictStalk_smul M p }
  good := by rw [Geom.pull_id]; exact Sheets.Map.id M.sheets

lemma restrictMap_stalk (p : X.pt) (x : σ.restrictMod M p) :
    σ.restrictMap M p x = σ.restrictStalk M p x := rfl

def restrictOver {A : X.pt → Type*} (a : Sheets A) :
    (σ.restrictMod M).Over a ≃+ M.Over a :=
  AddEquiv.refl _

lemma restrictOver_apply {A : X.pt → Type*} (a : Sheets A)
    (s : (σ.restrictMod M).Over a) (p : X.pt) (x : A p) :
    σ.restrictOver M a s p x = σ.restrictStalk M p (s p x) := rfl

lemma restrictOver_smul {A : X.pt → Type*} (a : Sheets A)
    (r : R'.Over a) (s : (σ.restrictMod M).Over a) :
    σ.restrictOver M a (r • s) = σ.over a r • σ.restrictOver M a s := rfl

variable {M} {M' : ModSh R}

def restrictModHom (u : M.Hom M') :
    (σ.restrictMod M).Hom (σ.restrictMod M') where
  stalk p := {
    toFun := u p
    map_add' := map_add (u p)
    map_smul' := fun r x ↦ map_smul (u p) (σ p r) (σ.restrictStalk M p x) }
  good := u.good

@[simp] lemma restrictStalk_restrictModHom (u : M.Hom M') (p : X.pt)
    (x : σ.restrictMod M p) :
    σ.restrictStalk M' p (σ.restrictModHom u p x) = u p (σ.restrictStalk M p x) := rfl

end RingSh.Hom

namespace ModSh.Map

variable {φ : RingSh.Map f S R} {M : ModSh R} {N : ModSh S}

abbrev toSheets (u : Map φ N M) : (f.pullSheets N.sheets).Hom M.sheets :=
  ⟨_, u.good⟩

/-- A module map is a map from the pulled back module (as a plain sheaf)
to the target with scalars restricted along the ring map. -/
def restrictEquiv (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) :
    Map φ N M ≃ (f.pullMod N).Hom (φ.toHom.restrictMod M) where
  toFun u := {
    stalk p := {
      toFun := u p
      map_add' := map_add (u p)
      map_smul' := (u p).map_smulₛₗ }
    good := u.good }
  invFun u := {
    stalk p := {
      toFun := u p
      map_add' := map_add (u p)
      map_smul' := map_smul (u p) }
    good := u.good }
  left_inv _ := rfl
  right_inv _ := rfl

lemma restrictEquiv_apply (u : Map φ N M) (p : X.pt) (x : N (f p)) :
    φ.toHom.restrictStalk M p (restrictEquiv φ N M u p x) = u p x := rfl

def restrictBoth (u : Map φ N M)
    (τ : S'.Hom S) (σ : R'.Hom R) (ψ : RingSh.Map f S' R')
    (h : ∀ p r, φ p (τ (f p) r) = σ p (ψ p r)) :
    Map ψ (τ.restrictMod N) (σ.restrictMod M) where
  stalk p := {
    toFun := u p
    map_add' := map_add (u p)
    map_smul' := fun r x ↦ by
      let y := τ.restrictStalk N (f p) x
      change u p (τ (f p) r • y) = σ p (ψ p r) • u p y
      rw [LinearMap.map_smulₛₗ, h] }
  good := u.good

lemma restrictBoth_apply (u : Map φ N M)
    (τ : S'.Hom S) (σ : R'.Hom R) (ψ : RingSh.Map f S' R')
    (h : ∀ p r, φ p (τ (f p) r) = σ p (ψ p r))
    (p : X.pt) (x : τ.restrictMod N (f p)) :
    σ.restrictStalk M p (u.restrictBoth τ σ ψ h p x) =
      u p (τ.restrictStalk N (f p) x) := rfl

end ModSh.Map

namespace RingSh.Map

abbrev toSheets (φ : Map f S R) : (f.pullSheets S.sheets).Hom R.sheets :=
  ⟨_, φ.good⟩

/-- A ring map as module map. -/
def toMod (φ : Map f S R) : ModSh.Map φ S.self R.self where
  stalk p := {
    __ := φ p
    map_smul' := map_mul (φ p) }
  good := φ.good

lemma toMod_apply (φ : Map f S R) (p : X.pt) (r : S (f p)) :
    φ.toMod p r = φ p r := rfl

end RingSh.Map

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.ModSh.Push
section

/-!
# Direct images of rings and modules

The direct image functor lifts to rings and modules. Rather than
working with a chosen model of direct image, it's often helpful to use
`ModSh.Map.IsPush` or `RingSh.Map.IsPush`, i.e. that the underlying sheaf
map exhibits the direct image. These have the expected universal property;
in particular, this gives the adjunction between pullback and pushforward
of modules along a morphism of ringed sites (pullback treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {f : Geom X Y} {g : Geom Y Z}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

namespace RingSh.Map

def IsPush (φ : Map f S R) : Prop :=
  f.IsPush φ.toSheets

variable {φ : Map f S R}

lemma IsPush.toSheets (h : φ.IsPush) : f.IsPush φ.toSheets := h

lemma IsPush.comp_iff (h : φ.IsPush) (ψ : Map g T S) :
    (φ.comp ψ).IsPush ↔ ψ.IsPush :=
  h.toSheets.comp_iff ψ.toSheets _ (fun _ _ ↦ rfl)

lemma IsPush.ext (h : φ.IsPush) {ψ ψ' : Map g T S}
    (he : ∀ p x, φ p (ψ (f p) x) = φ p (ψ' (f p) x)) : ψ = ψ' := by
  have : ψ.toSheets = ψ'.toSheets := h.toSheets.ext he
  apply RingSh.Map.ext; funext p; apply RingHom.ext; intro x
  exact congrArg (fun v : (g.pullSheets T.sheets).Hom S.sheets ↦ v p x) this

variable {S' : RingSh Y}

lemma IsPush.ext_hom (h : φ.IsPush) {ψ ψ' : S'.Hom S}
    (he : ∀ p x, φ p (ψ (f p) x) = φ p (ψ' (f p) x)) : ψ = ψ' := by
  have : ψ.toSheets = ψ'.toSheets := h.toSheets.ext he
  apply RingSh.Hom.ext; funext p; apply RingHom.ext; intro x
  exact congrArg (fun v : S'.sheets.Hom S.sheets ↦ v p x) this

def IsPush.lift (h : φ.IsPush) (χ : Map f S' R) : S'.Hom S :=
  let u := h.toSheets.lift χ.toSheets
  have hu : ∀ p x, φ p (u (f p) x) = χ p x := h.toSheets.lift_apply _
  { stalk q :=
      { toFun := u q
        map_zero' := h.toSheets.ext₀ (u.map.global S'.sheets.global_zero)
          S.sheets.global_zero (fun p ↦ by
            change φ p (u (f p) 0) = φ p 0
            rw [hu, map_zero, map_zero]) q
        map_one' := h.toSheets.ext₀ (u.map.global S'.sheets.global_one)
          S.sheets.global_one (fun p ↦ by
            change φ p (u (f p) 1) = φ p 1
            rw [hu, map_one, map_one]) q
        map_add' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x + y)) (w := fun q x y ↦ u q x + u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.add hy))
          (fun _ _ _ hx hy ↦ (u.map hx).add (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x + y)) = φ p (u (f p) x + u (f p) y)
            rw [hu, map_add, map_add, hu, hu]) q
        map_mul' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x * y)) (w := fun q x y ↦ u q x * u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.mul hy))
          (fun _ _ _ hx hy ↦ (u.map hx).mul (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x * y)) = φ p (u (f p) x * u (f p) y)
            rw [hu, map_mul, map_mul, hu, hu]) q }
    good := u.map }

lemma IsPush.lift_apply (h : φ.IsPush) (χ : Map f S' R) (p : X.pt) (x : S' (f p)) :
    φ p (h.lift χ (f p) x) = χ p x :=
  h.toSheets.lift_apply _ _ _

lemma IsPush.lift_bijective (h : φ.IsPush) {χ : Map f S' R} (h' : χ.IsPush) :
    ∀ q, Bijective (h.lift χ q) :=
  h.toSheets.lift_bijective h'.toSheets

def peel (χ : Map (g.comp f) T R) : Map f (g.pullRing T) R where
  stalk := χ
  good := by
    change (f.pullSheets (g.pullSheets T.sheets)).Map _ _
    rw [← g.pull_comp]
    exact χ.good

/-- Lift a morphism over an arbitrary geometric map. -/
def IsPush.liftMap (h : φ.IsPush) (χ : Map (g.comp f) T R) : Map g T S :=
  ofHom (h.lift (peel χ))

lemma IsPush.liftMap_apply (h : φ.IsPush) (χ : Map (g.comp f) T R)
    (p : X.pt) (x : T (g (f p))) :
    φ p (h.liftMap χ (f p) x) = χ p x :=
  h.lift_apply (peel χ) p x

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

/-- `u` exhibits `N` as the direct image of `M`. -/
def IsPush (u : Map φ N M) : Prop :=
  f.IsPush u.toSheets

variable {u : Map φ N M}

lemma IsPush.toSheets (h : u.IsPush) : f.IsPush u.toSheets := h

lemma IsPush.comp_iff (h : u.IsPush) (v : Map ψ P N) :
    (u.comp v).IsPush ↔ v.IsPush :=
  h.toSheets.comp_iff v.toSheets _ (fun _ _ ↦ rfl)

lemma IsPush.comp (h : u.IsPush) {v : Map ψ P N} (h' : v.IsPush) :
    (u.comp v).IsPush :=
  (h.comp_iff v).mpr h'

lemma IsPush.ext (h : u.IsPush) {v v' : Map ψ P N}
    (he : ∀ p x, u p (v (f p) x) = u p (v' (f p) x)) : v = v' := by
  have : v.toSheets = v'.toSheets := h.toSheets.ext he
  apply ModSh.Map.ext; funext p; apply LinearMap.ext; intro x
  exact congrArg (fun z : (g.pullSheets P.sheets).Hom N.sheets ↦ z p x) this

lemma IsPush.ext_hom (h : u.IsPush) {N' : ModSh S} {v v' : N'.Hom N}
    (he : ∀ p x, u p (v (f p) x) = u p (v' (f p) x)) : v = v' := by
  have : v.toSheets = v'.toSheets := h.toSheets.ext he
  apply ModSh.Hom.ext; funext p; apply LinearMap.ext; intro x
  exact congrArg (fun z : N'.sheets.Hom N.sheets ↦ z p x) this

section

variable {S' : RingSh Y} {χ : RingSh.Map f S' R} {N' : ModSh S'}
  (h : u.IsPush) (v : Map χ N' M)

lemma IsPush.lift_add (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ x y, w q (x + y) = w q x + w q y := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := N'.sheets) (e := N'.sheets)
    (v := fun q x y ↦ w q (x + y)) (w := fun q x y ↦ w q x + w q y)
    (fun _ _ _ hx hy ↦ w.map (hx.add hy))
    (fun _ _ _ hx hy ↦ (w.map hx).add (w.map hy)) (fun p x y ↦ by
      change u p (w (f p) (x + y)) = u p (w (f p) x + w (f p) y)
      rw [hw, map_add, map_add, hw, hw]) q

lemma IsPush.lift_smul (τ : S'.Hom S) (he : ∀ p r, χ p r = φ p (τ (f p) r))
    (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ r x, w q (r • x) = τ q r • w q x := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := S'.sheets) (e := N'.sheets)
    (v := fun q r x ↦ w q (r • x)) (w := fun q r x ↦ τ q r • w q x)
    (fun _ _ _ hr hx ↦ w.map (hr.smul hx))
    (fun _ _ _ hr hx ↦ N.good_smul (τ.good hr) (w.map hx)) (fun p r x ↦ by
      change u p (w (f p) (r • x)) = u p (τ (f p) r • w (f p) x)
      rw [hw, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hw, he]) q

end

def peel {χ : RingSh.Map (g.comp f) T R} (w : Map χ P M) :
    Map χ.peel (g.pullMod P) M where
  stalk := w
  good := by
    change (f.pullSheets (g.pullSheets P.sheets)).Map _ _
    rw [← g.pull_comp]
    exact w.good

/-- Lift a morphism through a model of the pushforward, over an arbitrary
additional ringed site morphism `ψ`. -/
def IsPush.liftMap (h : u.IsPush) (w : Map (φ.comp ψ) P M) :
    Map ψ P N where
  stalk q := {
    toFun := h.toSheets.lift w.peel.toSheets q
    map_add' := h.lift_add w.peel q
    map_smul' := h.lift_smul w.peel ψ.toHom (fun _ _ ↦ rfl) q }
  good := (h.toSheets.lift w.peel.toSheets).map

lemma IsPush.liftMap_apply (h : u.IsPush) (w : Map (φ.comp ψ) P M)
    (p : X.pt) (x : P (g (f p))) :
    u p (h.liftMap w (f p) x) = w p x :=
  h.toSheets.lift_apply w.peel.toSheets p x

variable {N' : ModSh S}

/-- Universal property. -/
def IsPush.lift (h : u.IsPush) (w : Map φ N' M) : N'.Hom N where
  stalk q := {
    toFun := h.toSheets.lift w.toSheets q
    map_add' := h.lift_add w q
    map_smul' := h.lift_smul w (RingSh.Hom.id S) (fun _ _ ↦ rfl) q }
  good := (h.toSheets.lift w.toSheets).map

lemma IsPush.lift_apply (h : u.IsPush) (w : Map φ N' M) (p : X.pt) (x : N' (f p)) :
    u p (h.lift w (f p) x) = w p x :=
  h.toSheets.lift_apply _ _ _

def IsPush.homEquiv (h : u.IsPush) (N' : ModSh S) : N'.Hom N ≃ Map φ N' M where
  toFun := u.precomp
  invFun := h.lift
  left_inv v := h.ext_hom (h.lift_apply (u.precomp v))
  right_inv w := by apply ModSh.Map.ext; funext p; apply LinearMap.ext; intro x; exact h.lift_apply ..

lemma IsPush.precomp_iff (h : u.IsPush) (v : N'.Hom N) :
    (u.precomp v).IsPush ↔ ∀ q, Bijective (v q) :=
  h.toSheets.precomp_iff v.toSheets

lemma IsPush.lift_bijective (h : u.IsPush) {w : Map φ N' M} (hw : w.IsPush) :
    ∀ q, Bijective (h.lift w q) :=
  h.toSheets.lift_bijective hw.toSheets

lemma isPush_castBase (u : Map φ N M) {f' : Geom X Y} (φ' : RingSh.Map f' S R)
    (e : f = f') (h : ∀ s, φ'.rawMap s = φ.rawMap s) :
    (u.castBase φ' e h).IsPush ↔ u.IsPush := by
  subst f'; obtain rfl := RingSh.Map.ext_raw h; rfl

lemma isPush_ofId_iff (v : N'.Hom N) :
    (ofId v).IsPush ↔ ∀ q, Bijective (v q) :=
  Geom.isPush_id_iff _

lemma IsPush.bijective_over (h : u.IsPush)
    {D : Y.pt → Type*} {d : Sheets D} {E : X.pt → Type*} {e : Sheets E}
    (k : e.Hom (f.pullSheets d)) (hk : ∀ p, Bijective (k p)) :
    Bijective (u.over k) :=
  h.toSheets.bijective_over k hk

lemma IsPush.bijective_sections (h : u.IsPush) : Bijective u.sections := by
  apply h.bijective_over
  exact fun _ ↦ bijective_id

end ModSh.Map

/-! ## Construction -/

namespace Geom

variable (f)
  {V : Y.Obj} {q : Y.pt}

namespace PushStructure

lemma mul (R : RingSh X) :
    R.sheets.Map₂ R.sheets R.sheets (fun _ ↦ (· * ·)) :=
  fun _ _ _ ↦ R.good_mul

local instance : Mul (f.Push R.sheets q) :=
  ⟨f.pushOp₂ (mul R) q⟩

local instance : One (f.Push R.sheets q) :=
  ⟨f.pushGlobal R.sheets.global_one q ()⟩

lemma pushGerm_mul (x : Y.ptOver V q) (s t : R.Over (f.over V)) :
    f.pushGerm x (s * t) = f.pushGerm x s * f.pushGerm x t :=
  (f.pushOp₂_germ (mul R) x s t).symm

lemma pushGerm_one (R : RingSh X) (x : Y.ptOver V q) :
    f.pushGerm (a := R.sheets) x 1 = 1 :=
  (f.pushGlobal_app R.sheets.global_one x).symm

local instance pushCommRing : CommRing (f.Push R.sheets q) where
  __ := (inferInstance : AddCommGroup (f.Push R.sheets q))

  mul_assoc a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨_, _, _, _, rfl, rfl⟩ := f.pushGerm_surj₂ a b
    rw [← pushGerm_mul, ← pushGerm_mul, mul_comm]
  one_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, one_mul]
  mul_one a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, mul_one]
  zero_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, zero_mul]
  mul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, mul_zero]
  left_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, mul_add]
  right_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, add_mul]

lemma smul (M : ModSh R) :
    R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
  fun _ _ _ ↦ M.good_smul

local instance : SMul (f.Push R.sheets q) (f.Push M.sheets q) :=
  ⟨f.pushOp₂ (smul M) q⟩

lemma pushGerm_smul (x : Y.ptOver V q) (s : R.Over (f.over V))
    (t : M.Over (f.over V)) :
    f.pushGerm x (s • t) = f.pushGerm x s • f.pushGerm x t :=
  (f.pushOp₂_germ (smul M) x s t).symm

local instance pushModule : Module (f.Push R.sheets q) (f.Push M.sheets q) := {
  mul_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_mul, mul_smul]
  one_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_smul, one_smul]
  smul_add a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, smul_add]
  , add_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, add_smul]
  smul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, smul_zero]
  zero_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, zero_smul, pushGerm_zero] }

end PushStructure

open PushStructure

/-- Direct image as ring. -/
def pushRing (R : RingSh X) : RingSh Y where
  stalk := f.Push R.sheets
  instCommRing _ := pushCommRing f
  sheets := f.pushSheets R.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := (f.pushGlobal R.sheets.global_one).isGlobal _
  good_mul := fun h ↦ f.map_pushOp₂ (mul R) h

/-- Direct image as module over `f.pushRing R`. -/
def pushMod (M : ModSh R) : ModSh (f.pushRing R) where
  stalk := f.Push M.sheets
  instModule _ := pushModule f
  sheets := f.pushSheets M.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h ↦ f.map_pushOp₂ (smul M) h

def counitRing (R : RingSh X) : RingSh.Map f (f.pushRing R) R where
  stalk p := {
    toFun := f.counit R.sheets p
    map_zero' := f.counit_zero p
    map_add' := f.counit_add
    map_one' := by
      obtain ⟨V, ⟨x⟩⟩ := Y.inhabited (f p)
      exact congrArg (f.counit R.sheets p) (pushGerm_one f R x).symm
    map_mul' := f.counit_pushOp₂ (mul R) }
  good := (f.counit _).map

lemma isPush_counitRing (R : RingSh X) : (f.counitRing R).IsPush :=
  f.isPush_counit _

def counitMod (M : ModSh R) : ModSh.Map (f.counitRing R) (f.pushMod M) M where
  stalk p := {
    toFun := f.counit M.sheets p
    map_add' := f.counit_add
    map_smul' := f.counit_pushOp₂ (smul M) }
  good := (f.counit _).map

lemma isPush_counitMod (M : ModSh R) : (f.counitMod M).IsPush :=
  f.isPush_counit _

def pushGermRing (R : RingSh X) (x : Y.ptOver V q) :
    R.Over (f.over V) →+* f.pushRing R q where
  toFun := f.pushGerm x
  map_zero' := f.pushGerm_zero x
  map_add' := f.pushGerm_add x
  map_one' := pushGerm_one f R x
  map_mul' := pushGerm_mul f x

def pushGermMod (M : ModSh R) (x : Y.ptOver V q) :
    M.Over (f.over V) →ₛₗ[f.pushGermRing R x] f.pushMod M q where
  toFun := f.pushGerm x
  map_add' := f.pushGerm_add x
  map_smul' := pushGerm_smul f x

lemma counitRing_germ {p : X.pt} (x : Y.ptOver V (f p)) (s : R.Over (f.over V)) :
    f.counitRing R p (f.pushGermRing R x s) = s p x := rfl

lemma counitMod_germ {p : X.pt} (x : Y.ptOver V (f p)) (s : M.Over (f.over V)) :
    f.counitMod M p (f.pushGermMod M x s) = s p x := rfl

end Geom

namespace RingSh.Map

variable (φ)

/-- Adjunct ring map. -/
def transpose : S.Hom (f.pushRing R) :=
  (f.isPush_counitRing R).lift φ

lemma counitRing_transpose (p : X.pt) (x : S (f p)) :
    f.counitRing R p (φ.transpose (f p) x) = φ p x :=
  (f.isPush_counitRing R).lift_apply φ p x

/-- Direct image of a module. -/
def pushMod (M : ModSh R) : ModSh S :=
  φ.transpose.restrictMod (f.pushMod M)

def counitMod (M : ModSh R) : ModSh.Map φ (φ.pushMod M) M where
  stalk p := {
    toFun := f.counitMod M p
    map_add' := map_add (f.counitMod M p)
    map_smul' := fun r z ↦ by
      let z' : f.pushMod M (f p) := z
      change f.counitMod M p (φ.transpose (f p) r • z') = φ p r • f.counitMod M p z'
      rw [LinearMap.map_smulₛₗ, counitRing_transpose] }
  good := (f.counitMod M).good

lemma isPush_counitMod (M : ModSh R) : (φ.counitMod M).IsPush :=
  f.isPush_counit _

def pushHom {M' : ModSh R} (v : M.Hom M') :
    (φ.pushMod M).Hom (φ.pushMod M') :=
  (φ.isPush_counitMod M').lift ((φ.counitMod M).postcomp v)

lemma counitMod_pushHom {M' : ModSh R} (v : M.Hom M') (p : X.pt)
    (z : φ.pushMod M (f p)) :
    φ.counitMod M' p (φ.pushHom v (f p) z) = v p (φ.counitMod M p z) :=
  (φ.isPush_counitMod M').lift_apply _ _ _

lemma pushHom_id (M : ModSh R) : φ.pushHom (ModSh.Hom.id M) = ModSh.Hom.id _ :=
  (φ.isPush_counitMod M).ext_hom (φ.counitMod_pushHom _)

lemma pushHom_comp {M' : ModSh R} {M'' : ModSh R}
    (v : M'.Hom M'') (w : M.Hom M') :
    φ.pushHom (v.comp w) = (φ.pushHom v).comp (φ.pushHom w) :=
  (φ.isPush_counitMod M'').ext_hom (by simp [counitMod_pushHom])

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

/-- Adjunct module map. -/
def transpose : N.Hom (φ.pushMod M) :=
  (φ.isPush_counitMod M).lift u

lemma counitMod_transpose (p : X.pt) (x : N (f p)) :
    φ.counitMod M p (u.transpose (f p) x) = u p x :=
  (φ.isPush_counitMod M).lift_apply u p x

lemma isPush_iff_bijective_transpose :
    u.IsPush ↔ ∀ q, Bijective (u.transpose q) := by
  have he : (φ.counitMod M).precomp u.transpose = u := by
    apply ModSh.Map.ext; funext p; apply LinearMap.ext; intro x; exact u.counitMod_transpose ..
  rw [← (φ.isPush_counitMod M).precomp_iff, he]

/-- Conversely, a morphism with the universal property exhibits the
direct image. Only need the test objects `N` and `φ.pushMod M`. -/
lemma isPush_of_precomp
    (hi : Injective (fun v : N.Hom N ↦ u.precomp v))
    (hs : Surjective (fun v : (φ.pushMod M).Hom N ↦ u.precomp v)) :
    u.IsPush := by
  obtain ⟨v, hv⟩ := hs (φ.counitMod M)
  have he (p : X.pt) (x) : u p (v (f p) x) = φ.counitMod M p x :=
    congrArg (fun w : Map φ (φ.pushMod M) M ↦ w p x) hv
  have hl : v.comp u.transpose = Hom.id _ := hi (by
    apply ModSh.Map.ext; funext p; apply LinearMap.ext; intro x; simp [he, counitMod_transpose])

  have hr : u.transpose.comp v = Hom.id _ :=
    (φ.isPush_counitMod M).ext_hom (by simp [counitMod_transpose, he])
  rw [isPush_iff_bijective_transpose]
  intro q
  exact bijective_iff_has_inverse.mpr ⟨v q,
    fun x ↦ congrArg (fun w : N.Hom N ↦ w q x) hl,
    fun x ↦ congrArg (fun w : (φ.pushMod M).Hom (φ.pushMod M) ↦ w q x) hr⟩

end ModSh.Map

end OAI.NumberTheory.Transcendence

end
end
end
