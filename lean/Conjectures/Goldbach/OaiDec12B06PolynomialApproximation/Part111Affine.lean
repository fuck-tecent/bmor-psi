import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part082SingleColumns
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part083GodExcision
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part089Acyclic
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part095SectionsBC
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part108DirectImage

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.QC.AffineExact
section

/-!
# Godement exactness for quasi-coherent modules on affines

Here we prove the exactness on single abelian Godement columns. For
each cocycle, choosing local primitives and inducting by binary covers
shows that it admits a primitive. The base case uses the affine-model
calculation of decomposition on binary basic covers.

This file works with an explicit `AffineModel`; see also the
`AcyclicOn` results for scheme affine opens.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

open CategoryTheory

variable {X : Type} [TopologicalSpace X]

namespace Primitive

/-! ### Local primitives by the sky contraction -/

open Cx.Semi

section

variable {S : Site} {A : AbSh S} {U : Sh S}

lemma δ_eval {n : ℕ} (s : A.Cell U n) (p : S.pt) (x : U p) :
    A.δ U n s p x = alt (fun a => (A.coface a).app p (s p x)) := by
  rw [AbSh.δ_apply]
  let e : A.Cell U (n+1) →+ (A.step (n+1)).stalk p := ⟨⟨fun t => t p x, rfl⟩, fun _ _ => rfl⟩
  exact map_alt e _

lemma extract_cycle {n : ℕ} {s : A.Cell U (n+1)} (hs : A.δ U (n+1) s = 0)
    (p : S.pt) (x : U p) :
    ∃ t, alt (fun a : Fin (n+2) => (A.coface a).app p t) = s p x := by
  have h := δ_eval s p x
  rw [hs, alt_succ, AbSh.coface_zero] at h
  let ex (m : ℕ) : (A.step (m+1)).stalk p →+ (A.step m).stalk p :=
    show Site.G (fun q => (A.step m).stalk q) p →+ (A.step m).stalk p from Site.G.extractAddHom
  have h' := congrArg (ex (n+1)) (sub_eq_zero.mp h.symm)
  rw [map_alt] at h'
  refine ⟨ex n (s p x), Eq.symm ?_⟩
  refine ((A.step (n+1)).sheets.extract_coact p _).symm.trans (h'.trans ?_)
  refine alt_congr fun a => ?_
  rw [AbSh.coface_succ]
  exact Site.G.extract_map (fun q => (A.coface a).app q) _

end

/-! ### Columns on opens, gluing of primitives -/

variable (F : AbSh (TopSite X))

abbrev Col (U : Opens X) (n : ℕ) := F.Cell ((TopSite X).yon U) n

def d (U : Opens X) (n : ℕ) : Col F U n →+ Col F U (n+1) := F.δ _ n

variable {F} {U V W : Opens X} {n : ℕ}

lemma dd (t : Col F U n) : d F U (n+1) (d F U n t) = 0 :=
  F.δ_δ _ n t

def res (h : V ≤ U) : Col F U n →+ Col F V n :=
  (F.step n).res ((TopSite X).yonMap (homOfLE h))

lemma d_res (h : V ≤ U) (t : Col F U n) : d F V n (res h t) = res h (d F U n t) :=
  F.δ_res _ n t

lemma surjective_res (h : V ≤ U) : Surjective (res (F := F) (n := n) h) :=
  F.flatCx.res_step_surj n ((TopSite X).yonMap (homOfLE h))
    (by rintro _ ⟨⟩ ⟨⟩ _; rfl) 0

def Has (s : Col F U (n+1)) (V : Opens X) : Prop :=
  ∃ (h : V ≤ U), ∃ t, d F V n t = res h s

variable {s : Col F U (n+1)}

lemma has_empty : Has s ⊥ :=
  ⟨bot_le, 0, AbSh.sectionsOn_ext (fun _ hx => hx.down.elim)⟩

lemma Has.mono (hs : Has s V) (h : W ≤ V) : Has s W := by
  obtain ⟨le,t,e⟩ := hs
  exact ⟨h.trans le, res h t, (d_res _ _).trans <| congrArg (res h) e⟩

lemma has_local (hs : d F U (n+1) s = 0) (x : X) (hx : x ∈ U) :
    ∃ V, x ∈ V ∧ Has s V := by
  obtain ⟨t,ht⟩ := extract_cycle hs x ⟨hx⟩
  obtain ⟨V,hv,i,-,v,rfl⟩ := (F.step n).sheets.exists_sec_over (U := U) ⟨hx⟩ t
  obtain ⟨W,hw,j,-,e⟩ := Sheets.local_res_eq hv (d F V n v)
    (res (leOfHom i) s) ((δ_eval (show Col F V n from v) x hv).trans ht)
  exact ⟨W, hw.down, (leOfHom j).trans (leOfHom i), res (leOfHom j) v,
    (d_res _ _).trans e⟩

def Splits (F : AbSh (TopSite X)) (n : ℕ) (V W : Opens X) : Prop :=
  ∀ t : Col F (V ⊓ W) n, d F _ _ t = 0 → ∃ v w,
    d F V n v = 0 ∧ d F W n w = 0 ∧ t = res inf_le_left v + res inf_le_right w

lemma Has.sup (hv : Has s V) (hw : Has s W) (split : Splits F n V W) : Has s (V ⊔ W) := by
  obtain ⟨i,v,hv⟩ := hv
  obtain ⟨j,w,hw⟩ := hw
  obtain ⟨v',w',dv,dw,e⟩ := split (res inf_le_left v - res inf_le_right w) (by
    rw [map_sub, d_res, d_res, hv, hw, sub_eq_zero]; rfl)
  have hi : res (V := V ⊓ W) inf_le_left (v-v') = res inf_le_right (w+w') := by
    rw [map_sub, map_add]
    exact sub_eq_iff_eq_add.mpr <| by rw [sub_eq_iff_eq_add.mp e]; abel
  obtain ⟨t,tv,tw⟩ := Sheets.glue_two (v-v') (w+w')
    (fun x a b => congrArg (fun s => s x ⟨a,b⟩) hi)
  refine ⟨sup_le i j,t,AbSh.sectionsOn_ext ?_⟩
  have h₁ : res (V := V) le_sup_left (d F _ n t) = res i s := by
    erw [← d_res, show res _ t = _ from tv, map_sub, hv, dv, sub_zero]
  have h₂ : res (V := W) le_sup_right (d F _ n t) = res j s := by
    erw [← d_res, show res _ t = _ from tw, map_add, hw, dw, add_zero]
  rintro x ⟨hx|hx⟩
  · exact congrArg (fun s => s x ⟨hx⟩) h₁
  · exact congrArg (fun s => s x ⟨hx⟩) h₂

lemma splits_succ (he : Exact (d F (V ⊓ W) n) (d F (V ⊓ W) (n+1))) :
    Splits F (n+1) V W := by
  intro t ht
  obtain ⟨t, rfl⟩ := (he t).mp ht
  obtain ⟨v, rfl⟩ := surjective_res inf_le_left t
  exact ⟨d F V n v, 0, dd v, map_zero _, by rw [map_zero, add_zero, d_res]⟩

/-! ### Basic opens of a spectrum -/

variable {A : Type*} [CommRing A]
variable {p : X ≃ₜ PrimeSpectrum A}

lemma exact_of_split
    (split : ∀ a b c, basic p a = basic p b ⊔ basic p c →
      Splits F n (basic p b) (basic p c))
    (a : A) :
    Exact (d F (basic p a) n) (d F (basic p a) (n+1)) := by
  intro t
  constructor
  · intro ht
    obtain ⟨_,s,hs⟩ := basic_binary p (Has t) (a := a) has_empty
      (fun _ _ le h => h.mono le)
      (fun a b c e hb hc => by rw [e]; exact hb.sup hc (split _ _ _ e))
      (fun x hx => by
        obtain ⟨V,hv,ht⟩ := has_local ht x hx
        obtain ⟨b,hb,i⟩ := exists_basic p (V.isOpen.mem_nhds hv)
        exact ⟨b,hb,ht.mono i⟩)
    exact ⟨s,hs⟩
  · rintro ⟨s,rfl⟩
    exact dd _

variable {D : Type*} [AddCommGroup D] [Module A D]
variable [∀ x, Module A (F.stalk x)] {i : ∀ x, D →ₗ[A] F.stalk x}

lemma split_zero (h : AffineModel p F.sheets i)
    (a b c : A) (e : basic p a = basic p b ⊔ basic p c) :
    Splits F 0 (basic p b) (basic p c) := by
  intro t ht
  obtain ⟨s,rfl⟩ := (F.exact_aug _ _).mp ht
  obtain ⟨u,v,hu,hv,hs⟩ := h.decompose e (s := s.extend)
    (by rw [basic_mul]; exact s.regOn_extend)
  rw [basic_mul] at hs
  let su := F.sheets.mkSec _ hu.good
  let sv := F.sheets.mkSec _ hv.good
  have se : s = su.res (homOfLE inf_le_left) + sv.res (homOfLE inf_le_right) := by
    apply AbSh.sectionsOn_ext; intro x hx
    exact (s.extend_of_mem hx.down).symm.trans (hs x hx.down)
  refine ⟨F.aug _ su,F.aug _ sv,F.δ_aug _ _,F.δ_aug _ _,?_⟩
  exact (congrArg (F.aug _) se).trans (map_add (F.aug _) _ _)

lemma exact_affine (h : AffineModel p F.sheets i) (n : ℕ) (a : A) :
    Exact (d F (basic p a) n) (d F (basic p a) (n+1)) := by
  induction n generalizing a with
  | zero => exact exact_of_split (split_zero h) a
  | succ n ih =>
    exact exact_of_split (fun _ _ _ _ => splits_succ (by rw [← basic_mul]; exact ih _)) a

end Primitive
end QC
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.QC.Affine
section

/-!
# Acyclicity and bounds for quasi-coherent modules

* `QC.AffineModel.acyclic` for sheaves of the explicit affine form.
* `ModSh.QC.acyclic`, `acyclicOn` on a scheme.
* `CxSh.intoCochains_qiso_affine` for termwise quasi-coherent complexes.
* Compatibility with direct image along affine morphisms.
* Tools for vanishing on open covers; cohomological dimension bounds
  for quasi-coherent modules on qcqs schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open AlgebraicGeometry CategoryTheory

section
variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A] {D : Type*} [AddCommGroup D] [Module A D]
variable {p : X ≃ₜ PrimeSpectrum A}
variable {F : AbSh (TopSite X)} [∀ x, Module A (F.stalk x)]
variable {i : ∀ x, D →ₗ[A] F.stalk x}

namespace QC.AffineModel

lemma acyclicOn_basic (h : AffineModel p F.sheets i) (a : A) :
    F.AcyclicOn ((TopSite X).yon (basic p a)) :=
  AbSh.ExactOn.acyclicOn fun n => Primitive.exact_affine h n a

lemma acyclic (h : AffineModel p F.sheets i) :
    F.Acyclic := by
  rw [← F.acyclicOn_top_iff, ← basic_one p]
  exact h.acyclicOn_basic 1

end QC.AffineModel

variable {R : RingSh (TopSite X)} {M : ModSh R} {U : Opens X}

lemma ModSh.SecModels.acyclicOn (h : M.SecModels U) (w : R.AffineData U) :
    M.AcyclicOn ((TopSite X).yon U) := by
  apply ((Map.pull (TopSite.subtype U) M).acyclicOn_iff_open
    U.isOpen.isOpenEmbedding_subtypeVal Subtype.range_val (fun _ => bijective_id)).mpr
  let G := ((TopSite.subtype U).pullMod M).ab
  let : ∀ x, Module (R.Sec U) (G.stalk x) := M.germModule U
  exact OAI.NumberTheory.Transcendence.QC.AffineModel.acyclic
    (F := G) (i := M.germLinear U) (Models.affineModel h w)

end

/-! ### Schemes -/

section
variable {X Y : Scheme.{0}} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {U : X.Opens}

lemma ModSh.acyclicOn_affine (hU : IsAffineOpen U) (h : ∀ x ∈ U, M.QCAt x) :
    M.AcyclicOn ((TopSite X).yon U) :=
  ((secModels_iff_qcAt hU).mpr h).acyclicOn hU.affineData

lemma ModSh.QC.acyclicOn (h : M.QC) (hU : IsAffineOpen U) :
    M.AcyclicOn ((TopSite X).yon U) :=
  acyclicOn_affine hU fun x _ => h x

lemma ModSh.QC.acyclic [IsAffine X] (h : M.QC) :
    M.Acyclic :=
  M.ab.acyclicOn_top_iff.mp (h.acyclicOn (isAffineOpen_top X))

variable (A : CxSh (TopSite X))

lemma CxSh.intoCochains_qiso_affine (hb : A.BoundedBelow)
    (h : ∀ i, ∃ a : (A.term i).Action X.𝒪, a.modSh.QC) (hU : IsAffineOpen U) :
    (A.intoCochains ((TopSite X).yon U)).Qiso := by
  refine A.intoCochains_qiso_of_acyclicOn hb _ ?_
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ha.acyclicOn hU

lemma CxSh.intoRsections_qiso_affine [IsAffine X] (hb : A.BoundedBelow)
    (h : ∀ i, ∃ a : (A.term i).Action X.𝒪, a.modSh.QC) :
    A.intoRsections.Qiso := by
  refine A.intoRsections_qiso_of_acyclic hb ?_
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ha.acyclic

lemma TopSite.oftenChart_affine (x : X) :
    Site.OftenChart (S := TopSite X) x IsAffineOpen := by
  intro U hx
  obtain ⟨V,hV,hxV,hle⟩ := exists_isAffineOpen_mem_and_subset (X := X) hx.down
  exact ⟨V, ⟨hxV⟩, homOfLE hle, rfl, hV⟩

variable {f : X ⟶ Y} [IsAffineHom f]

lemma ModSh.QC.acyclicOn_overSh (h : M.QC) {V : Y.Opens} (hV : IsAffineOpen V) :
    M.AcyclicOn ((TopSite.map f.cts).overSh V) :=
  (M.ab.acyclicOn_overSh_iff ..).mpr (h.acyclicOn (hV.preimage f))

lemma ModSh.QC.acyclicFor_affine (h : M.QC) (f : X ⟶ Y) [IsAffineHom f] :
    M.AcyclicFor (TopSite.map f.cts) :=
  AbSh.acyclicFor_of_often fun y =>
    (TopSite.oftenChart_affine y).mono fun _ => h.acyclicOn_overSh

lemma ModSh.Map.IsPush.bijective_H_affine {u : Map f.map𝒪 N M} (hu : u.IsPush)
    (h : M.QC) (i : ℤ) : Bijective (u.H i) :=
  hu.bijective_H (h.acyclicFor_affine f) i

lemma CxSh.pushToR_qiso_affine (f : X ⟶ Y) [IsAffineHom f]
    (hb : A.BoundedBelow) (h : ∀ i, ∃ a : (A.term i).Action X.𝒪, a.modSh.QC) :
    ((TopSite.map f.cts).pushToR A).Qiso := by
  apply Geom.pushToR_qiso_of_often
  intro y
  refine (TopSite.oftenChart_affine y).mono fun V hV => ?_
  refine A.intoCochains_qiso_of_acyclicOn hb _ fun i => ?_
  obtain ⟨a,ha⟩ := h i
  exact ha.acyclicOn_overSh hV

end

/-! ### Mayer–Vietoris tools on opens of spaces -/

namespace CxSh

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (A : CxSh (TopSite X)) {B : CxSh (TopSite Y)} {C : CxSh (TopSite Z)}
variable {U U' U'' : Opens X} {V V' : Opens Y} {W : Opens Z}
variable {R T : Type*} [Ring R] [Ring T]

/-- Derived sections over an open. -/
abbrev openCx (U : Opens X) := A.cochains ((TopSite X).yon U)

def resOpen (i : U' ≤ U) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.openCx U) (A.openCx U')) :=
  A.god.res ((TopSite X).yonMap i.hom)

lemma linear_resOpen [A.Scalar R] (i : U' ≤ U) : (A.resOpen i).Linear R :=
  A.god.res_linear _

lemma resOpen_comp (i : U' ≤ U) (j : U'' ≤ U') :
    A.resOpen (j.trans i) = (A.resOpen j).comp (A.resOpen i) := rfl

@[simp] lemma resOpen_refl (U : Opens X) : A.resOpen (le_refl U) = .id _ :=
  res_id

def topRes (U : Opens X) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.Rsections) (A.openCx U)) :=
  A.god.res ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩

lemma linear_topRes [A.Scalar R] (U : Opens X) : (A.topRes U).Linear R :=
  A.god.res_linear _

lemma resOpen_topRes (i : U' ≤ U) : (A.resOpen i).comp (A.topRes U) = A.topRes U' := rfl

lemma topRes_qiso : (A.topRes ⊤).Qiso :=
  A.god.res_qiso _ (fun _ => ⟨fun x y _ => by cases x; cases y; rfl,
    fun _ => ⟨⟨trivial⟩, rfl⟩⟩)

namespace Arrow

variable {A}

/-- Map on derived sections over opens. -/
def onOpen (u : A.Arrow B) (h : V ≤ u.base.invOpen U) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.openCx U) (B.openCx V)) :=
  u.onCochains (u.base.pieceLE h)

lemma Semilinear.onOpen {σ : R →+* T} [A.Scalar R] [B.Scalar T] {u : A.Arrow B}
    (hu : u.Semilinear σ) (h : V ≤ u.base.invOpen U) : (u.onOpen h).Semilinear σ :=
  hu.onCochains _

lemma Linear.onOpen [A.Scalar R] [B.Scalar R] {u : A.Arrow B}
    (hu : u.Linear R) (h : V ≤ u.base.invOpen U) : (u.onOpen h).Linear R :=
  hu.onCochains _

lemma onOpen_comp (v : B.Arrow C) (u : A.Arrow B)
    (h : V ≤ u.base.invOpen U) (k : W ≤ v.base.invOpen V) :
    (v.comp u).onOpen (fun _ hx => h (k hx)) = (v.onOpen k).comp (u.onOpen h) :=
  v.onCochains_comp u _ _

lemma onOpen_id (i : U' ≤ U) :
    (id A).onOpen (U := U) i = A.resOpen i :=
  id_onCochains_ofHom _

lemma onOpen_res (u : A.Arrow B)
    (h : V ≤ u.base.invOpen U) (h' : V' ≤ u.base.invOpen U')
    (i : U' ≤ U) (j : V' ≤ V) :
    (u.onOpen h').comp (A.resOpen i) = (B.resOpen j).comp (u.onOpen h) := rfl

lemma onOpen_topRes (u : A.Arrow B) (h : V ≤ u.base.invOpen U) :
    (u.onOpen h).comp (A.topRes _) = (B.topRes _).comp u.rg := rfl

end Arrow

private lemma pt_sub {x : X} (a b : ((TopSite X).yon U) x) : a = b := by
  cases a; cases b; rfl

lemma shortExact_opens {D P Q I : Opens X}
    (l : P ≤ D) (r : Q ≤ D) (a : I ≤ P) (b : I ≤ Q) (c : D ≤ P ⊔ Q) (d : P ⊓ Q ≤ I) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen l) (A.resOpen r))
      (Cx.MV.diff (A.resOpen a) (A.resOpen b)) := by
  apply A.shortExact_excision
  intro x
  exact {
    comm _ := pt_sub _ _
    mono _ _ _ := pt_sub _ _
    mono' _ _ _ := pt_sub _ _
    pull hp hq _ := ⟨⟨d ⟨hp.down,hq.down⟩⟩, pt_sub _ _, pt_sub _ _⟩
    lifts hx h := by
      rcases c hx.down with hp|hq
      · exact (h ⟨⟨hp⟩, pt_sub _ _⟩).elim
      · exact ⟨⟨hq⟩, pt_sub _ _, fun _ _ => pt_sub _ _⟩ }

lemma shortExact_sup (P Q : Opens X) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right))
      (Cx.MV.diff (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right)) :=
  A.shortExact_opens _ _ _ _ le_rfl le_rfl

lemma cart_sup (P Q : Opens X) :
    Cx.IsCart (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right)
      (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right) :=
  .of_shortExact (A.shortExact_sup P Q)

lemma vanishes_sup (P Q : Opens X) (i : ℤ)
    (hP : Subsingleton ((A.openCx P).H i))
    (hQ : Subsingleton ((A.openCx Q).H i))
    (hi : Subsingleton ((A.openCx (P ⊓ Q)).H (i-1))) :
    Subsingleton ((A.openCx (P ⊔ Q)).H i) :=
  Cx.zero_of_exact_zero ((A.shortExact_sup P Q).les.left (sub_add_cancel i 1)) hi
    (Cx.prod.HEquiv _ _ _).injective.subsingleton

lemma subsingleton_open_bot (i : ℤ) : Subsingleton ((A.openCx ⊥).E i) :=
  ⟨fun _ _ => section_ext fun _ hx => hx.down.elim⟩

lemma vanishes_bot (i : ℤ) : Subsingleton ((A.openCx ⊥).H i) := by
  have := A.subsingleton_open_bot i
  infer_instance

variable {ι : Type*}

/-- A finite cover by `n` opens, whose nonempty intersections have cohomology
bounded above by `b`, gives vanishing from degree `b+n` onwards. -/
lemma vanishes_finset_sup (P : ι → Opens X) (b : ℤ)
    (h : ∀ t : Finset ι, t.Nonempty → ∀ i > b, Subsingleton ((A.openCx (t.inf P)).H i))
    (s : Finset ι) (i : ℤ) (hi : b + s.card ≤ i) :
    Subsingleton ((A.openCx (s.sup P)).H i) := by
  classical
  induction s using Finset.induction_on generalizing P i with
  | empty => rw [Finset.sup_empty]; exact A.vanishes_bot i
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hi
    rw [Finset.sup_insert]
    refine A.vanishes_sup _ _ _ ?_ (ih P h i (by omega)) ?_
    · simpa using h {j} (by simp) i (by omega)
    rw [Finset.sup_inf_distrib_left]
    refine ih _ (fun t ht k hk => ?_) _ (by omega)
    change Subsingleton ((A.openCx (t.inf ((fun _ => P j) ⊓ P))).H k)
    rw [Finset.inf_inf, Finset.inf_const ht, ← Finset.inf_insert]
    exact h _ (Finset.insert_nonempty ..) _ hk

lemma vanishes_cover [Finite ι] (P : ι → Opens X) (hc : (⨆ j, P j) = ⊤) (b : ℤ)
    (h : ∀ t : Finset ι, t.Nonempty → ∀ i > b, Subsingleton ((A.openCx (t.inf P)).H i))
    (i : ℤ) (hi : b + Nat.card ι ≤ i) :
    Subsingleton (A.Rsections.H i) := by
  let := Fintype.ofFinite ι
  have := A.vanishes_finset_sup P b h Finset.univ i (by simpa [Nat.card_eq_fintype_card] using hi)
  rw [show Finset.univ.sup P = ⊤ by simpa [Finset.sup_eq_iSup] using hc] at this
  exact (A.topRes_qiso i).1.subsingleton

end CxSh

lemma AbSh.vanishes_cover {X : Type} [TopologicalSpace X] (F : AbSh (TopSite X))
    {ι : Type*} [Finite ι] (P : ι → Opens X) (hc : (⨆ j, P j) = ⊤)
    (h : ∀ t : Finset ι, t.Nonempty → F.AcyclicOn ((TopSite X).yon (t.inf P)))
    (i : ℤ) (hi : (Nat.card ι : ℤ) ≤ i) :
    Subsingleton (F.H i) :=
  (F.single 0).vanishes_cover P hc 0 h i (by simpa using hi)

/-! ### A uniform dimension bound for qcqs schemes -/

namespace QC

variable {X : Scheme.{0}}

/-- A certificate that binary gluing gives a cohomological dimension
bound for quasi-coherent modules. This certificate makes the (not
optimal) bound independent of module universe. -/
inductive DimBound : X.Opens → ℕ → Prop
  | affine {U} : IsAffineOpen U → DimBound U 0
  | glue {U V a b c} : DimBound U a → DimBound V b → DimBound (U ⊓ V) c →
      DimBound (U ⊔ V) (max (max a b) (c+1))

lemma exists_dimBound {U : X.Opens} (hc : IsCompact (U : Set X))
    (hs : IsQuasiSeparated (U : Set X)) : ∃ d, DimBound U d := by
  refine mv_binary (fun U => ∃ d, DimBound U d) hc hs (fun _ _ ha => ⟨0,.affine ha⟩) ?_
  rintro V W ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  exact ⟨_,.glue ha hb hc⟩

lemma DimBound.vanishes {U : X.Opens} {d : ℕ} (hd : DimBound U d)
    (A : CxSh (TopSite X)) (m : ℤ)
    (h : ∀ V ≤ U, IsAffineOpen V → ∀ i > m, Subsingleton ((A.openCx V).H i))
    (i : ℤ) (hi : m + d < i) : Subsingleton ((A.openCx U).H i) := by
  induction hd generalizing i with
  | affine ha => exact h _ le_rfl ha _ (by simpa using hi)
  | glue _ _ _ ih₁ ih₂ ih₃ =>
    refine A.vanishes_sup _ _ _
      (ih₁ (fun _ e => h _ (e.trans le_sup_left)) i (by omega))
      (ih₂ (fun _ e => h _ (e.trans le_sup_right)) i (by omega))
      (ih₃ (fun _ e => h _ (e.trans (inf_le_left.trans le_sup_left))) _ (by omega))

variable (X) [CompactSpace X] [QuasiSeparatedSpace X]

lemma exists_dimBound_top : ∃ d, DimBound (⊤ : X.Opens) d :=
  exists_dimBound isCompact_univ isQuasiSeparated_univ

def dimBound : ℕ := (exists_dimBound_top X).choose

lemma dimBound_spec : DimBound (⊤ : X.Opens) (dimBound X) :=
  (exists_dimBound_top X).choose_spec

end QC

section

variable {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]

lemma CxSh.vanishes_dimBound (A : CxSh (TopSite X)) (m : ℤ)
    (h : ∀ V, IsAffineOpen V → ∀ i > m, Subsingleton ((A.openCx V).H i))
    (i : ℤ) (hi : m + QC.dimBound X < i) : Subsingleton (A.Rsections.H i) := by
  have := (QC.dimBound_spec X).vanishes A m (fun V _ => h V) i hi
  exact (A.topRes_qiso i).1.subsingleton

lemma ModSh.QC.vanishes {M : ModSh X.𝒪} (h : M.QC) (i : ℤ)
    (hi : (OAI.NumberTheory.Transcendence.QC.dimBound X : ℤ) < i) :
    Subsingleton (M.H i) :=
  (M.ab.single 0).vanishes_dimBound 0 (fun _ => h.acyclicOn) i (by simpa using hi)

end

end OAI.NumberTheory.Transcendence

end
end
end
