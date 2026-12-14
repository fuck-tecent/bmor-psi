import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part045Criterion
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part046Smooth

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
section

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

abbrev active (x : X) (D : ι → X.IdealSheafData) :=
  {i // x ∈ (D i).support}

/-- Relative strict normal crossings at a point. -/
structure SNCAt (f : X ⟶ S) (x : X) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  fgAt (i : ι) : FGAt x (D i).stalk
  coord : ∃ z : active x D → X.Os x, f.Coord x z ∧
    ∀ i : active x D, (D i).stalk x = Ideal.span {z i}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma SNC.sncAt (h : f.SNC D) (x : X) : f.SNCAt x D :=
  ⟨h.finite, fun i ↦ (h.fg i).fgAt x, h.coord x⟩

lemma SNCAt.smoothAt (h : f.SNCAt x D) : f.SmoothAt x :=
  let ⟨_, hc, _⟩ := h.coord
  hc.smoothAt

lemma snc_iff [Finite ι] : f.SNC D ↔ ∀ x, f.SNCAt x D :=
  ⟨SNC.sncAt, fun h ↦ ⟨inferInstance,
    smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt),
    fun i ↦ fg_iff.mpr (fun x ↦ (h x).fgAt i), fun x ↦ (h x).coord⟩⟩

lemma sncAt_empty [IsEmpty ι] : f.SNCAt x D ↔ f.SmoothAt x :=
  ⟨SNCAt.smoothAt, fun h ↦
    ⟨inferInstance, isEmptyElim, isEmptyElim, coord_empty.mpr h, isEmptyElim⟩⟩

lemma snc_empty [IsEmpty ι] : f.SNC D ↔ Smooth f := by
  simp only [snc_iff, sncAt_empty, smooth_iff_forall_smoothAt]

private lemma fg_inactive {I : X.IdealSheafData} (hi : x ∉ I.support) :
    FGAt x I.stalk := by
  have ht : I.stalk x = ⊤ :=
    not_ne_iff.mp ((mem_support_iff_stalk_ne_top I).not.mp hi)
  exact (fgAt_top x).congr (((I.qcAt_stalk x).eventually_top ht).mono fun _ ↦ Eq.symm)

lemma SNCAt.of_coord [Finite ι] (fg : ∀ i : active x D, FGAt x (D i).stalk)
    {z : κ → X.Os x} (hc : f.Coord x z)
    {e : active x D → κ} (he : Function.Injective e)
    (hz : ∀ i : active x D, (D i).stalk x = Ideal.span {z (e i)}) :
    f.SNCAt x D := by
  refine ⟨inferInstance, fun i ↦ ?_, _, hc.restrict he, hz⟩
  by_cases hi : x ∈ (D i).support
  · exact fg ⟨i, hi⟩
  · exact fg_inactive hi

lemma SNCAt.of_inactive [Finite ι] (hi : ∀ i, x ∉ (D i).support)
    (hf : f.SmoothAt x) : f.SNCAt x D := by
  have : IsEmpty (active x D) := ⟨fun i ↦ hi _ i.property⟩
  exact ⟨inferInstance, fun i ↦ fg_inactive (hi i), isEmptyElim, coord_empty.mpr hf,
    isEmptyElim⟩

variable {E : κ → X.IdealSheafData}

lemma SNCAt.of_stalk_eq [FinitePi45 κ] (h : f.SNCAt x D)
    (fg : ∀ i : active x E, FGAt x (E i).stalk)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, (E i).stalk x = (D (e i)).stalk x) :
    f.SNCAt x E := by
  obtain ⟨z, hc, hz⟩ := h.coord
  have ha (i : active x E) : x ∈ (D (e i)).support := by
    rw [mem_support_iff_stalk_ne_top, ← heq, ← mem_support_iff_stalk_ne_top]
    exact i.property
  exact of_coord fg hc (e := fun i ↦ ⟨_, ha i⟩)
    (fun _ _ hij ↦ he (congrArg Subtype.val hij)) fun i ↦ (heq i).trans (hz ⟨_, ha i⟩)

lemma SNCAt.of_eventually_eq [FinitePi45 κ] (h : f.SNCAt x D)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, ∀ᶠ y in 𝓝 x, (E i).stalk y = (D (e i)).stalk y) :
    f.SNCAt x E :=
  h.of_stalk_eq (fun i ↦ (h.fgAt _).congr ((heq i).mono fun _ ↦ Eq.symm))
    he fun i ↦ (heq i).self_of_nhds

lemma SNCAt.restrict (h : f.SNCAt x D) {e : κ → ι} (he : Function.Injective e) :
    f.SNCAt x (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact h.of_eventually_eq (he.comp Subtype.val_injective) fun _ ↦ .of_forall fun _ ↦ rfl

lemma SNC.restrict (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SNC (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact snc_iff.mpr fun x ↦ (h.sncAt x).restrict he

lemma SNCAt.of_raw [Finite ι] (z : κ → X.Raw)
    (hc : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i))
    {e : active x D → κ} (he : Function.Injective e)
    (h : ∀ i : active x D, ∀ᶠ y in 𝓝 x, (D i).stalk y = Ideal.span {z (e i) y}) :
    f.SNCAt x D :=
  of_coord (fun i ↦ (fgAt_span_singleton (hz _)).congr ((h i).mono fun _ ↦ Eq.symm))
    hc he fun i ↦ (h i).self_of_nhds

lemma SNCAt.exists_raw (h : f.SNCAt x D) :
    ∃ z : active x D → X.Raw,
      ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) ∧
        (∀ i : active x D, X.RegAt y (z i) ∧ (D i).stalk y = Ideal.span {z i y}) ∧
        (∀ i, y ∈ (D i).support → x ∈ (D i).support) := by
  have := h.finite
  obtain ⟨t, hc, ht⟩ := h.coord
  choose z hz ez using fun i ↦ X.exists_regAt (t i)
  rw [← funext ez] at hc ht
  refine ⟨z, ?_⟩
  rw [eventually_and, eventually_and, eventually_all, eventually_all]
  refine ⟨hc.eventually z hz, fun i ↦ (hz i).eventually.and
    ((h.fgAt i).eventually_eq (fgAt_span_singleton (hz i)) (ht i)), fun i ↦ ?_⟩
  by_cases hx : x ∈ (D i).support
  · exact .of_forall fun _ _ ↦ hx
  · exact mem_of_superset ((D i).support.isClosed.isOpen_compl.mem_nhds hx)
      fun _ hy hy' ↦ (hy hy').elim

lemma SNCAt.eventually (h : f.SNCAt x D) : ∀ᶠ y in 𝓝 x, f.SNCAt y D := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_raw
  have hg := eventually_all.mpr fun i ↦ (h.fgAt i).eventually
  filter_upwards [hz, hg] with y hy hf
  let e (i : active y D) : active x D := ⟨i, hy.2.2 i i.property⟩
  exact of_coord (fun i ↦ hf i) hy.1 (e := e)
    (fun _ _ hij ↦ Subtype.ext (congrArg (fun i : active x D ↦ i.val) hij)) fun i ↦ (hy.2.1 (e i)).2

lemma isOpen_sncAt : IsOpen {x | f.SNCAt x D} :=
  isOpen_iff_mem_nhds.mpr fun _ ↦ SNCAt.eventually

variable {g : S ⟶ T}

lemma SNCAt.postcomp (h : f.SNCAt x D) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SNCAt x D :=
  let ⟨z, hc, hz⟩ := h.coord
  ⟨h.finite, h.fgAt, z, hc.postcomp hg, hz⟩

lemma SNCAt.of_postcomp (h : (f ≫ g).SNCAt x D) (hg : g.EtaleAt (f x)) :
    f.SNCAt x D :=
  let ⟨z, hc, hz⟩ := h.coord
  ⟨h.finite, h.fgAt, z, hc.of_postcomp hg, hz⟩

lemma SNC.postcomp (h : f.SNC D) (g : S ⟶ T) [Smooth g] :
    (f ≫ g).SNC D :=
  have := h.finite
  snc_iff.mpr fun x ↦ (h.sncAt x).postcomp (g.smoothAt _)

lemma SNC.of_postcomp (h : (f ≫ g).SNC D) [Etale g] :
    f.SNC D :=
  have := h.finite
  snc_iff.mpr fun x ↦ (h.sncAt x).of_postcomp (g.etaleAt _)

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

/-- Active labels for the pullback family. -/
def activeComap (i : Y ⟶ X) (y : Y) (D : ι → X.IdealSheafData) :
    active y (fun k ↦ (D k).comap i) ≃ active (i y) D :=
  Equiv.subtypeEquivRight fun k ↦ by rw [support_comap]; rfl

private lemma fg_comap {I : X.IdealSheafData} (h : FGAt (i y) I.stalk) :
    FGAt y (I.comap i).stalk :=
  (h.comap i y).congr (.of_forall fun _ ↦ (stalk_comap ..).symm)

lemma SNCAt.comap_of_coord (h : f.SNCAt (i y) D)
    (hc : ∀ z : active (i y) D → X.Os (i y),
      f.Coord (i y) z → p.Coord y (i.mapOs y ∘ z)) :
    p.SNCAt y (fun k ↦ (D k).comap i) := by
  have := h.finite
  obtain ⟨z, hz, ez⟩ := h.coord
  refine of_coord (fun k ↦ fg_comap (h.fgAt k)) (hc z hz)
    (activeComap i y D).injective fun k ↦ ?_
  have hk : (D k).stalk (i y) = _ := ez (activeComap i y D k)
  rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
  rfl

lemma SNCAt.precomp (h : f.SNCAt (i y) D) (hi : i.SmoothAt y) :
    (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.precomp hi

lemma SNC.precomp (h : f.SNC D) (i : Y ⟶ X) [Smooth i] :
    (i ≫ f).SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).precomp (i.smoothAt y)

variable {j : T ⟶ S}

lemma SNCAt.baseChange (sq : IsPullback i p f j) (h : f.SNCAt (i y) D) :
    p.SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.baseChange sq

lemma SNC.baseChange (sq : IsPullback i p f j) (h : f.SNC D) :
    p.SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).baseChange sq

lemma SNCAt.of_comap_bijective
    (h : p.SNCAt y (fun k ↦ (D k).comap i)) (hi : Function.Bijective (i.mapOs y))
    (fg : ∀ k, FGAt (i y) (D k).stalk)
    (hc : ∀ z : active (i y) D → X.Os (i y),
      p.Coord y (i.mapOs y ∘ z) → f.Coord (i y) z) :
    f.SNCAt (i y) D := by
  obtain ⟨z, hz, ez⟩ := h.coord
  let e := (activeComap i y D).symm
  choose t et using fun k ↦ hi.surjective (z (e k))
  have et' : i.mapOs y ∘ t = z ∘ e := funext et
  refine ⟨h.finite, fg, t, hc t (et'.symm ▸ hz.reindex e), fun k ↦ ?_⟩
  have hk : ((D k).comap i).stalk y = Ideal.span {z (e k)} := ez (e k)
  rw [← Ideal.comap_map_of_bijective _ hi (I := (D k).stalk _), ← stalk_comap, hk, ← et k,
    ← Set.image_singleton, ← Ideal.map_span,
    Ideal.comap_map_of_bijective _ hi]

lemma SNCAt.of_open (h : (i ≫ f).SNCAt y (fun k ↦ (D k).comap i)) [IsOpenImmersion i] :
    f.SNCAt (i y) D :=
  h.of_comap_bijective (ConcreteCategory.bijective_of_isIso (i.stalkMap y))
    (fun k ↦ (fgAt_comap_iff ..).mp (h.fgAt k)) fun _ hc ↦ hc.of_open

lemma sncAt_iff_open (i : Y ⟶ X) [IsOpenImmersion i] (y : Y) :
    f.SNCAt (i y) D ↔ (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  ⟨fun h ↦ h.precomp (i.smoothAt y), fun h ↦ h.of_open⟩

lemma snc_iff_on [Finite ι] (U : X.Opens) :
    (U.ι ≫ f).SNC (fun k ↦ (D k).comap U.ι) ↔ ∀ x ∈ U, f.SNCAt x D := by
  rw [snc_iff]
  exact ⟨fun h x hx ↦ (h ⟨x, hx⟩).of_open, fun h y ↦
    (sncAt_iff_open ..).mp (h _ y.property)⟩

lemma SNCAt.nhds (h : f.SNCAt x D) :
    ∃ U : X.Opens, x ∈ U ∧ (U.ι ≫ f).SNC (fun k ↦ (D k).comap U.ι) :=
  have := h.finite
  ⟨⟨_, isOpen_sncAt⟩, h, (snc_iff_on _).mpr fun _ hy ↦ hy⟩

lemma snc_iff_openCover [Finite ι] (𝒰 : X.OpenCover) :
    f.SNC D ↔ ∀ a, ((𝒰.f a) ≫ f).SNC (fun k ↦ (D k).comap (𝒰.f a)) := by
  refine ⟨fun h _ ↦ h.precomp _, fun h ↦ snc_iff.mpr fun x ↦ ?_⟩
  obtain ⟨a, y, rfl⟩ := 𝒰.exists_eq x
  exact ((h a).sncAt y).of_open

section Cartier

open MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] {a : R →+* A} {z : ι → A}

lemma RingHom.FinitePresentation.eval₂Hom [Finite ι]
    (fp : a.FinitePresentation) (z : ι → A) :
    (MvPolynomial.eval₂Hom a z).FinitePresentation :=
  RingHom.FinitePresentation.of_comp_finiteType C
    (by rwa [eval₂Hom_comp_C])
    (by rw [← MvPolynomial.algebraMap_eq, RingHom.finiteType_algebraMap]; infer_instance)

lemma RingHom.FormalChart.etale [Finite ι]
    (h : a.FormalChart z) (fp : a.FinitePresentation) :
    (eval₂Hom a z).Etale :=
  letI := (eval₂Hom a z).toAlgebra
  ⟨h, RingHom.FinitePresentation.eval₂Hom fp z⟩

lemma SNCAt.principal (h : f.SNCAt x D) (k : ι) :
    PrincipalCartier ((D k).stalk x) := by
  by_cases hk : (D k).stalk x = ⊤
  · exact hk.symm ▸ PrincipalCartier.top
  · let i : active x D := ⟨k, (mem_support_iff_stalk_ne_top _).mpr hk⟩
    obtain ⟨w, hw, ew⟩ := h.coord
    exact ⟨w i, hw.mem_nonZeroDivisors i, ew i⟩

lemma SNC.isCartier (h : f.SNC D) (k : ι) : (D k).IsCartier :=
  ⟨h.fg k, fun x ↦ (h.sncAt x).principal k⟩

end Cartier

def activeSum (x : X) (D : ι → X.IdealSheafData) (E : κ → X.IdealSheafData) :
    active x (Sum.elim D E) ≃ active x D ⊕ active x E where
  toFun
    | ⟨.inl k, h⟩ => .inl ⟨k, h⟩
    | ⟨.inr k, h⟩ => .inr ⟨k, h⟩
  invFun
    | .inl k => ⟨.inl k, k.property⟩
    | .inr k => ⟨.inr k, k.property⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

variable {B : κ → S.IdealSheafData}

lemma SNCAt.comp (hf : f.SNCAt x D) (hg : g.SNCAt (f x) B) :
    (f ≫ g).SNCAt x (Sum.elim (fun k ↦ (B k).comap f) D) := by
  have := hf.finite
  have := hg.finite
  obtain ⟨z, hz, ez⟩ := hf.coord
  obtain ⟨w, hw, ew⟩ := hg.coord
  let a := activeComap f x B
  refine of_coord ?_ (hz.comp (hw.reindex a)) (activeSum ..).injective ?_
  · rintro ⟨k | k, _⟩
    · exact fg_comap (hg.fgAt k)
    · exact hf.fgAt k
  · rintro ⟨k | k, h⟩
    · have hk : (B k).stalk (f x) = _ := ew (a ⟨k, h⟩)
      change ((B k).comap f).stalk x = _
      rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
      rfl
    · exact ez ⟨k, h⟩

lemma SNC.comp (hf : f.SNC D) (hg : g.SNC B) :
    (f ≫ g).SNC (Sum.elim (fun k ↦ (B k).comap f) D) :=
  have := hf.finite
  have := hg.finite
  snc_iff.mpr fun x ↦ (hf.sncAt x).comp (hg.sncAt (f x))

lemma SNCAt.exists_affine (h : f.SNCAt x D) {U : S.Opens} (hU : IsAffineOpen U)
    (hx : f x ∈ U) {W : X.Opens} (hxW : x ∈ W) :
    ∃ (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U) (z : active x D → Γ(X, V)),
      x ∈ V.1 ∧ V.1 ≤ W ∧
      (f.appLE U V e).hom.FinitePresentation ∧ (f.appLE U V e).hom.FormalCoord z ∧
      (∀ k : active x D, (D k).ideal V = Ideal.span {z k}) ∧
      (∀ k, x ∉ (D k).support → (D k).ideal V = ⊤) := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_raw
  obtain ⟨V, hxV, hV⟩ := exists_affine_nhds
    (hz.and (show ∀ᶠ y in 𝓝 x, y ∈ W ⊓ f ⁻¹ᵁ U from
      (W ⊓ f ⁻¹ᵁ U).isOpen.mem_nhds ⟨hxW, hx⟩))
  have hr (k) : X.RegOn V.1 (z k) := fun y hy ↦ ((hV y hy).1.2.1 k).1
  have e : V.1 ≤ f ⁻¹ᵁ U := fun y hy ↦ (hV y hy).2.2
  obtain ⟨fp, hc⟩ := (f.forall_coord_iff_affine_raw hU V.property e z hr).mp
    fun y hy ↦ (hV y hy).1.1
  refine ⟨V, e, _, hxV, fun y hy ↦ (hV y hy).2.1, fp, hc,
    fun k ↦ ideal_ext V.property fun y hy ↦ ?_,
    fun k hk ↦ ideal_ext V.property fun y hy ↦ ?_⟩
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, RegOn.germOs_sectionOf]
    exact ((hV y hy).1.2.1 k).2
  · rw [map_germOs_ideal, Ideal.map_top]
    exact not_ne_iff.mp ((mem_support_iff_stalk_ne_top _).not.mp
      (mt ((hV y hy).1.2.2 k) hk))

lemma SNCAt.of_affine [Finite ι] [FinitePi45 κ] {U : S.Opens} (hU : IsAffineOpen U)
    (V : X.affineOpens) (hx : x ∈ V.1) (e : V.1 ≤ f ⁻¹ᵁ U)
    {z : κ → Γ(X, V)}
    (fp : (f.appLE U V e).hom.FinitePresentation)
    (hc : (f.appLE U V e).hom.FormalCoord z)
    {a : active x D → κ} (ha : Function.Injective a)
    (hz : ∀ k : active x D, (D k).ideal V = Ideal.span {z (a k)}) :
    f.SNCAt x D := by
  refine of_coord ?_ ((f.forall_coord_iff_affine hU V.property e z).mpr ⟨fp, hc⟩ x hx) ha ?_
  · intro k
    refine ((fg_ideal_iff V).mp ?_) x hx
    rw [hz]
    exact Submodule.fg_span_singleton _
  · intro k
    rw [← map_germOs_ideal _ V x hx, hz, Ideal.map_span, Set.image_singleton]

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma pt_ext_of_surjective (hf : Function.Surjective (f.mapOs x))
    {a b : X.pt A} (ha : a.support = x) (hb : b.support = x) (he : f.pt a = f.pt b) :
    a = b := by
  apply eq_of_evalOs' _ _ _ ha hb
  have hc : (a.evalOs' x ha).comp (f.mapOs x) = (b.evalOs' x hb).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← pt_ptOs, ← pt_map, ← pt_map,
      ptOs_map_evalOs', ptOs_map_evalOs', he]
  exact RingHom.ext fun z ↦ by obtain ⟨r, rfl⟩ := hf z; exact RingHom.congr_fun hc r

lemma pt_lift_of_bijective (hf : Function.Bijective (f.mapOs x))
    {r : S.pt A} (hr : r.support = f x) :
    ∃ a : X.pt A, a.support = x ∧ f.pt a = r := by
  let h := r.evalOs' _ hr
  let g := h.comp (RingEquiv.ofBijective _ hf).symm.toRingHom
  have : IsLocalHom (RingEquiv.ofBijective _ hf).symm.toRingHom :=
    .of_surjective _ (RingEquiv.ofBijective _ hf).symm.surjective
  have : IsLocalHom g := by unfold g; infer_instance
  have hc : g.comp (f.mapOs x) = h :=
    RingHom.ext fun z ↦ congrArg h ((RingEquiv.ofBijective _ hf).symm_apply_apply z)
  exact ⟨(X.ptOs x).map g, by rw [Scheme.pt.support_map, support_ptOs],
    by rw [pt_map, pt_ptOs, Scheme.pt.map_map, hc]; exact ptOs_map_evalOs' ..⟩

omit [IsLocalRing A] in
private lemma sqPt (sq : IsPullback i p f j) (a : Y.pt A) :
    j.pt (p.pt a) = f.pt (i.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

private lemma sqPt_ext (sq : IsPullback i p f j)
    {t : T} (hj : Function.Surjective (j.mapOs t)) {a b : Y.pt A}
    (ha : p a.support = t) (hb : p b.support = t) (he : i.pt a = i.pt b) :
    a = b := by
  have hp : p.pt a = p.pt b :=
    pt_ext_of_surjective hj ha hb (by rw [sqPt sq, sqPt sq, he])
  exact Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom hp))

private lemma sqLift (sq : IsPullback i p f j)
    {t : T} (hj : Function.Bijective (j.mapOs t)) {x : X} (hx : f x = j t) :
    ∃ a : Y.pt (X.Os x), p a.support = t ∧ i.pt a = X.ptOs x := by
  obtain ⟨r, hr, he⟩ := pt_lift_of_bijective hj (r := f.pt (X.ptOs x))
    (by rw [support_pt, support_ptOs, hx])
  let a : Y.pt (X.Os x) := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he.symm)⟩
  have hp : p.pt a = r := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨a, by rw [← support_pt, hp, hr], Scheme.pt.ext (sq.lift_fst ..)⟩

lemma bijective_mapOs_baseChange (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) : Function.Bijective (i.mapOs y) := by
  obtain ⟨a, hp, hi⟩ := sqLift sq hj (x := i y) (by rw [← comp_apply, sq.w]; rfl)
  have he : a.map (i.mapOs y) = Y.ptOs y :=
    sqPt_ext sq hj.surjective (by rw [Scheme.pt.support_map, hp]) (by rw [support_ptOs])
      (by rw [pt_map, hi, pt_ptOs])
  have hs : a.support = y := by rw [← Scheme.pt.support_map a (i.mapOs y), he, support_ptOs]
  have h₁ : (a.evalOs' y hs).comp (i.mapOs y) = RingHom.id _ := by
    apply ptOs_map_injective (i y)
    rw [← Scheme.pt.map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hi, Scheme.pt.map_id]
  have h₂ : (i.mapOs y).comp (a.evalOs' y hs) = RingHom.id _ := by
    apply ptOs_map_injective y
    rw [← Scheme.pt.map_map, ptOs_map_evalOs', he, Scheme.pt.map_id]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨a.evalOs' y hs, RingHom.congr_fun h₁, RingHom.congr_fun h₂⟩

lemma faithfullyFlat_mapOs (f : X ⟶ S) [Flat f] (x : X) :
    (f.mapOs x).FaithfullyFlat := by
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (S.Os (f x)) (X.Os x) := Flat.stalkMap _ _
  have : IsLocalHom (algebraMap (S.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.mapOs x))
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

lemma bijective_mapOs_flat (f : X ⟶ S) [Flat f] [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ⟨(f.faithfullyFlat_mapOs x).injective, SurjectiveOnStalks.stalkMap_surjective f x⟩

lemma bijective_mapOs_localization {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (M : Submonoid R) [IsLocalization M B] (x : Sp B) :
    Function.Bijective ((Sp.map (algebraMap R B)).mapOs x) := by
  have : IsPreimmersion (Sp.map (algebraMap R B)) := .of_isLocalization M
  have : Flat (Sp.map (algebraMap R B)) := by
    refine Flat.SpecMap_iff.mpr ?_
    change (algebraMap R B).Flat
    unfold RingHom.Flat
    rw [toAlgebra_algebraMap]
    exact IsLocalization.flat B M
  exact bijective_mapOs_flat _ _

lemma Coord.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    {z : ι → X.Os (i y)} (h : p.Coord y (i.mapOs y ∘ z)) :
    f.Coord (i y) z := by
  have hf : ((i ≫ f).mapOs y).FormalCoord (i.mapOs y ∘ z) := by
    rw [sq.w, comp_mapOs]
    exact h.formal.precomp (.of_bijective hj)
  rw [comp_mapOs] at hf
  exact ⟨fp, AlgebraicGeometry.Scheme.Hom.RingHom.FormalCoord.of_postcomp_bijective hf (bijective_mapOs_baseChange sq hj)⟩

lemma SmoothAt.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    (h : p.SmoothAt y) : f.SmoothAt (i y) :=
  (coord_empty (z := Empty.elim)).mp
    (Coord.of_baseChange_bijective sq hj fp (coord_empty.mpr h))

lemma Chart.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    {z : ι → X.Os (i y)} (h : p.Chart y (i.mapOs y ∘ z)) :
    f.Chart (i y) z := by
  have hf : ((i ≫ f).mapOs y).FormalChart (i.mapOs y ∘ z) := by
    rw [sq.w, comp_mapOs]
    exact h.formal.precomp (.of_bijective hj)
  rw [comp_mapOs] at hf
  exact ⟨fp, AlgebraicGeometry.Scheme.Hom.RingHom.FormalChart.of_postcomp_bijective hf (bijective_mapOs_baseChange sq hj)⟩

lemma EtaleAt.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    (h : p.EtaleAt y) : f.EtaleAt (i y) :=
  (chart_empty (z := Empty.elim)).mp
    (Chart.of_baseChange_bijective sq hj fp (chart_empty.mpr h))

lemma SNCAt.of_baseChange_bijective (sq : IsPullback i p f j)
    (hj : Function.Bijective (j.mapOs (p y))) (fp : f.FPAt (i y))
    (fg : ∀ k, FGAt (i y) (D k).stalk)
    (h : p.SNCAt y (fun k ↦ (D k).comap i)) :
    f.SNCAt (i y) D :=
  h.of_comap_bijective (bijective_mapOs_baseChange sq hj) fg
    fun _ ↦ Coord.of_baseChange_bijective sq hj fp

lemma SNC.sncAt_of_baseChange_bijective (sq : IsPullback i p f j)
    {t : T} (hj : Function.Bijective (j.mapOs t)) {x : X} (hx : f x = j t)
    (fp : f.FPAt x) (fg : ∀ k, FGAt x (D k).stalk)
    (h : p.SNC (fun k ↦ (D k).comap i)) :
    f.SNCAt x D := by
  obtain ⟨y, rfl, rfl⟩ := exists_preimage_of_isPullback sq _ _ hx
  exact (h.sncAt y).of_baseChange_bijective sq hj fp fg

lemma snc_restrict_iff [Finite ι] (U : S.Opens) :
    (f ∣_ U).SNC (fun k ↦ (D k).comap (f ⁻¹ᵁ U).ι) ↔
      ∀ x, f x ∈ U → f.SNCAt x D := by
  change _ ↔ ∀ x ∈ f ⁻¹ᵁ U, _
  rw [← snc_iff_on, ← (isPullback_morphismRestrict f U).w]
  exact ⟨fun h ↦ h.postcomp U.ι, fun h ↦ h.of_postcomp⟩

lemma exists_snc_restrict [Finite ι] [UniversallyClosed f] {s : S}
    (h : ∀ x, f x = s → f.SNCAt x D) :
    ∃ U : S.Opens, s ∈ U ∧ (f ∣_ U).SNC (fun k ↦ (D k).comap (f ⁻¹ᵁ U).ι) := by
  let U : S.Opens := ⟨(f '' {x | f.SNCAt x D}ᶜ)ᶜ,
    (f.isClosedMap _ isOpen_sncAt.isClosed_compl).isOpen_compl⟩
  exact ⟨U, fun ⟨x, hx, he⟩ ↦ hx (h _ he),
    (snc_restrict_iff _).mpr fun x hx ↦ by_contra fun hn ↦ hx ⟨x, hn, rfl⟩⟩

lemma SNC.exists_snc_restrict (sq : IsPullback i p f j)
    [UniversallyClosed f] [LocallyOfFinitePresentation f]
    (fg : ∀ k, (D k).FG)
    {t : T} (hj : Function.Bijective (j.mapOs t))
    (h : p.SNC (fun k ↦ (D k).comap i)) :
    ∃ U : S.Opens, j t ∈ U ∧ (f ∣_ U).SNC (fun k ↦ (D k).comap (f ⁻¹ᵁ U).ι) :=
  have := h.finite
  Hom.exists_snc_restrict fun x hx ↦
    h.sncAt_of_baseChange_bijective sq hj hx (f.fpAt x) (fun k ↦ (fg k).fgAt x)

end spread

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
section

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

section
noncomputable section

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B} {ι κ : Type*} {z : ι → A} {t : κ → A}

section Coord

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom g]

/-- Coordinate systems lift along local maps. -/
lemma FormalCoord.of_postcomp
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) :
    f.FormalCoord z := by
  refine (formalCoord_iff_surjective_evalPi hf ft g).mpr fun v => ?_
  obtain ⟨w, hw⟩ := h.surjective_evalPi (RingHom.id B) v
  exact ⟨Tangent.push (RingHom.id R) g rfl rfl w, hw⟩

open IsLocalRing

lemma UnramCoord.of_surjective (h : (g.comp f).UnramCoord (g ∘ z))
    (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) :
    f.UnramCoord (Sum.elim z t) := by
  let r := residue B
  rw [unramCoord_iff_injective_evalPi ft (r.comp g), injective_iff_map_eq_zero]
  intro v hv
  have ker_le : ker g ≤ ker v.dualHom := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have ht : t i ∈ ker g := hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
    exact mem_ker.mpr (TrivSqZeroExt.ext (by simp [mem_ker.mp ht]) (congrFun hv (.inr i)))
  let d := g.liftOfSurjective hg ⟨v.dualHom, ker_le⟩
  have e : d.comp g = v.dualHom := g.liftOfSurjective_comp ..
  obtain ⟨w, hw⟩ := Tangent.exists_dualHom (f := g.comp f) (x := r) d
    ((RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, e, Tangent.red_comp_dualHom]))
    (by rw [← RingHom.comp_assoc, e, Tangent.dualHom_comp, RingHom.comp_assoc])
  rw [← hw] at e
  have he (a : A) : w (g a) = v a :=
    congrArg TrivSqZeroExt.snd (RingHom.congr_fun e a)
  have : w = 0 := h.ext_tangent fun i => (he _).trans (congrFun hv (.inl i))
  rw [this] at he
  exact Tangent.ext fun a => (he a).symm

omit [IsLocalHom g] in
lemma UnramCoord.ker_eq_of_quotient
    (h : f.UnramCoord (Sum.elim z t)) (hb : (g.comp f).FormalCoord (g ∘ z))
    (hg : Function.Surjective g) (fg : (ker g).FG) (ht : ∀ i, t i ∈ ker g) :
    ker g = Ideal.span (Set.range t) := by
  let J := Ideal.span (Set.range t)
  have hj : J ≤ ker g := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ht i)
  let K := J ⊔ ker g * ker g
  let p := Ideal.Quotient.mk K
  have hK : K ≤ ker g := sup_le hj Ideal.mul_le_left
  let q := Ideal.Quotient.lift K g hK
  have e : q.comp p = g := rfl
  have nil : IsNilpotent (ker q) := by
    refine ⟨2, ?_⟩
    have eq : ker q = (ker g).map p := by
      exact (Ideal.map_comap_of_surjective p Ideal.Quotient.mk_surjective (ker q)).symm
    change _ = (⊥ : Ideal _)
    rw [eq, pow_two, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  obtain ⟨b, hp, he, hz⟩ := hb.lift (Ideal.Quotient.lift_surjective_of_surjective _ _ hg)
    nil (a := RingHom.id B) (r := p.comp f) rfl (p ∘ z) (fun _ => rfl)
  have eq : b.comp g = p := by
    refine h.ext nil (by rw [← RingHom.comp_assoc, hp, e]; rfl)
      (by rw [RingHom.comp_assoc, he]) (Sum.rec hz fun i => ?_)
    change b (g (t i)) = p (t i)
    rw [mem_ker.mp (ht i), map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J ≤ K from le_sup_left) (Ideal.subset_span ⟨i, rfl⟩))).symm
  have hk : ker g ≤ K := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p a = 0
    rw [← eq, RingHom.comp_apply, mem_ker.mp ha, map_zero]
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot fg ?_ hk) hj
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  exact le_maximalIdeal (ker_ne_top g)

lemma FormalChart.extract_ker
    (h : (g.comp f).FormalChart (g ∘ z)) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ,
      f.FormalChart (Sum.elim z (t ∘ a)) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨a, ha⟩ := (h.formalCoord.of_postcomp hf ft).exists_chart_of_unramCoord ft
    (h.unramCoord.of_surjective ft hg hk)
  exact ⟨a, ha, ha.unramCoord.ker_eq_of_quotient h.formalCoord hg fg
    (fun i => hk.symm ▸ Ideal.subset_span ⟨_,rfl⟩)⟩

omit [IsLocalHom g] in
lemma FormalCoord.rdim_quotient (h : f.FormalCoord z) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    f.rdim = (g.comp f).rdim + Nat.card ι := by
  obtain ⟨u, hu⟩ := h.exists_chart ft
  rw [(hu.quotient hg hk).rdim_eq, Nat.card_fin, Nat.sub_add_cancel (h.card_le ft)]

lemma FormalChart.of_surjective
    (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [FinitePi45 κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalChart (Sum.elim z t) := by
  have := (h.formalCoord.of_postcomp hf ft).finite ft
  exact (h.unramCoord.of_surjective ft hg hk).chart hf ft (by rw [Nat.card_sum, ← h.rdim_eq]; exact le)

lemma FormalCoord.of_surjective
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [FinitePi45 κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord (Sum.elim z t) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose v hv using fun i => hg (u i)
  have h' : (g.comp f).FormalChart (g ∘ Sum.elim z v) := by
    convert hu using 1
    exact funext (Sum.rec (fun _ => rfl) hv)
  convert (h'.of_surjective hf ft hg hk le).formalCoord.restrict
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩) using 1
  exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma FormallySmooth.formalCoord_ker (h : (g.comp f).FormallySmooth)
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [FinitePi45 κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord t :=
  ((formalCoord_empty.mpr h).of_surjective (z := Empty.elim) hf ft hg hk le).restrict (e := Sum.inr) Sum.inr_injective

lemma FormallySmooth.extract_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - (g.comp f).rdim) → κ,
      f.FormalCoord (t ∘ a) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose z hz using fun i => hg (u i)
  have hc : (g.comp f).FormalChart (g ∘ z) := by convert hu using 1; exact funext hz
  have he := hc.extract_ker hf ft hg fg hk
  rw [Nat.card_fin] at he
  obtain ⟨a, ha, eq⟩ := he
  exact ⟨a, ha.formalCoord.restrict (e := Sum.inr) Sum.inr_injective, eq⟩

lemma FormallySmooth.exists_formalCoord_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG) :
    ∃ t : Fin (f.rdim - (g.comp f).rdim) → A,
      f.FormalCoord t ∧ ker g = Ideal.span (Set.range t) := by
  obtain ⟨a,h⟩ := h.extract_ker hf ft hg fg (t := ((↑) : ker g → A)) (by simp; exact (Ideal.span_eq _).symm)
  exact ⟨_,h⟩

end Coord
end RingHom

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma forall_fpAt_iff_affine {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (∀ x ∈ V, f.FPAt x) ↔ (f.appLE U V e).hom.FinitePresentation := by
  rw [← Sp.fp_map_iff, fp_iff_forall_fpAt]
  constructor
  · intro h x
    apply FPAt.of_comp (g := hU.fromSpec) _ (fpAt ..)
    rw [show Sp.map (f.appLE U V e).hom ≫ hU.fromSpec = hV.fromSpec ≫ f from
      hU.SpecMap_appLE_fromSpec f hV e]
    exact (fpAt ..).comp (h _ (hV.range_fromSpec.le (Set.mem_range_self x)))
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    apply FPAt.of_open
    rw [← hU.SpecMap_appLE_fromSpec f hV e]
    exact (h y).comp (fpAt ..)

private lemma fp_iff_fg {R T : Type*} [CommRing R] [CommRing T] (p : R →+* T)
    (hp : Function.Surjective p) : p.FinitePresentation ↔ (RingHom.ker p).FG := by
  refine ⟨fun h => ?_, RingHom.FinitePresentation.of_surjective _ hp⟩
  algebraize [p]
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R T) hp
private lemma fp_iff_fg_ker_affine (U : X.affineOpens) :
    (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.ker.ideal U).FG := by
  have e : (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.appLE U.1 _ le_rfl).hom.FinitePresentation :=
    forall_fpAt_iff_affine U.2 (U.2.preimage i) le_rfl
  rw [e, i.ker_apply, appLE_eq_app]
  exact fp_iff_fg _ (i.app_surjective _ U.2)

lemma fp_iff_fg_ker : LocallyOfFinitePresentation i ↔ i.ker.FG := by
  rw [fp_iff_forall_fpAt]
  refine ⟨fun h U => (fp_iff_fg_ker_affine U).mp fun z _ => h z, fun h z => ?_⟩
  obtain ⟨U,hz⟩ := exists_mem_affine (i z)
  exact (fp_iff_fg_ker_affine U).mpr (h U) z hz

private lemma refine_affine {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, P y := by
  obtain ⟨t, ht, op, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨U, hU, hx', hu⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨t,op⟩) hx
  exact ⟨⟨U,hU⟩, hx', fun _ hy => ht (hu hy)⟩
lemma fpAt_iff_fgAt_ker {z : Z} : i.FPAt z ↔ FGAt (i z) i.ker.stalk := by
  constructor
  · intro h
    have he := h.eventually
    rw [i.isClosedEmbedding.isInducing.nhds_eq_comap, Filter.eventually_comap] at he
    obtain ⟨U,hz,hu⟩ := refine_affine he
    exact (fg_ideal_iff U).mp ((fp_iff_fg_ker_affine U).mp fun z hz => hu _ hz z rfl) _ hz
  · intro h
    obtain ⟨U,hz,hu⟩ := refine_affine h.eventually
    exact (fp_iff_fg_ker_affine U).mpr ((fg_ideal_iff U).mpr hu) z hz

lemma FPAt.fg_ker_mapOs {z : Z} (h : i.FPAt z) : (RingHom.ker (i.mapOs z)).FG := by
  rw [← i.stalk_ker]
  exact (fpAt_iff_fgAt_ker.mp h).fg

end FP
end Hom

lemma IdealSheafData.fg_iff_fp (I : X.IdealSheafData) :
    I.FG ↔ LocallyOfFinitePresentation I.subschemeι := by
  rw [Hom.fp_iff_fg_ker, I.ker_subschemeι]

namespace Hom

variable {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}
    {ι κ : Type*} {t : ι → X.Os (i z)} {s : κ → X.Os (i z)}

lemma Coord.closed (h : f.Coord (i z) t) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).SmoothAt z := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.formallySmooth_quotient (i.stalkMap_surjective z)
    ((i.stalk_ker z).symm.trans hk)

lemma Coord.closed_sum (h : f.Coord (i z) (Sum.elim t s)) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).Coord z (i.mapOs z ∘ s) := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.quotient (i.stalkMap_surjective z) ((i.stalk_ker z).symm.trans hk)

lemma Coord.closed_set (h : f.Coord (i z) t) (hi : i.FPAt z) {a : Set ι}
    (hk : i.ker.stalk (i z) = Ideal.span (t '' a)) :
    (i ≫ f).Coord z (fun j : ↥(aᶜ) => i.mapOs z (t j)) := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.quotient_set (i.stalkMap_surjective z) ((i.stalk_ker z).symm.trans hk)

lemma Coord.rdim_closed (h : f.Coord (i z) t)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card ι := by
  rw [rdim,rdim,comp_mapOs]
  exact h.formal.rdim_quotient h.fpAt.essFiniteType (i.stalkMap_surjective z) (by rwa [← stalk_ker])

lemma SmoothAt.exists_coord_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z)) :
    ∃ t : Fin (f.rdim (i z) - (i ≫ f).rdim z) → X.Os (i z),
      f.Coord (i z) t ∧ i.ker.stalk (i z) = Ideal.span (Set.range t) := by
  have hh := h.formal
  unfold rdim
  rw [comp_mapOs] at hh ⊢
  obtain ⟨t, ht, he⟩ := hh.exists_formalCoord_ker hf.formal hf.fpAt.essFiniteType
    (i.stalkMap_surjective z) (h.fpAt.of_comp hf.fpAt).fg_ker_mapOs
  exact ⟨t, ⟨hf.fpAt, ht⟩, (i.stalk_ker z).trans he⟩

lemma SmoothAt.rdim_le_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z)) :
    (i ≫ f).rdim z ≤ f.rdim (i z) := by
  obtain ⟨_, ht, he⟩ := h.exists_coord_closed hf
  exact le_trans (Nat.le_add_right _ _) (ht.rdim_closed he).ge

lemma coord_of_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z))
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) [Finite ι]
    (le : (i ≫ f).rdim z + Nat.card ι ≤ f.rdim (i z)) :
    f.Coord (i z) t := by
  have hh := h.formal
  unfold rdim at le
  rw [comp_mapOs] at hh le
  exact ⟨hf.fpAt, hh.formalCoord_ker hf.formal hf.fpAt.essFiniteType
    (i.stalkMap_surjective z) (by rwa [← stalk_ker]) le⟩

omit [IsClosedImmersion i] in
lemma Coord.of_precomp (h : (i ≫ f).Coord z (i.mapOs z ∘ t)) (hf : f.SmoothAt (i z)) :
    f.Coord (i z) t := by
  have hh := h.formal
  rw [comp_mapOs] at hh
  exact ⟨hf.fpAt, hh.of_postcomp hf.formal hf.fpAt.essFiniteType⟩

lemma Coord.of_closed (h : (i ≫ f).Coord z (i.mapOs z ∘ s))
    (ht : f.Coord (i z) t) (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    f.Coord (i z) (Sum.elim t s) := by
  have hh := h.formal
  have eq := ht.rdim_closed hk
  unfold rdim at eq
  rw [comp_mapOs] at hh eq
  have := ht.finite
  rw [i.stalk_ker] at hk
  have hc : f.Coord (i z) (Sum.elim s t) := ⟨ht.fpAt, hh.of_surjective
    ht.smoothAt.formal ht.fpAt.essFiniteType (i.stalkMap_surjective z) hk eq.ge⟩
  convert hc.reindex (Equiv.sumComm _ _) using 1
  exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma smoothIdeal_ker_iff :
    f.SmoothIdeal i.ker ↔ Smooth (i ≫ f) ∧ ∀ z, f.SmoothAt (i z) := by
  have e := i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
  rw [smooth_iff_forall_smoothAt]
  constructor
  · intro h
    have : LocallyOfFinitePresentation i := fp_iff_fg_ker.mpr h.fg
    have hz (z : Z) : i z ∈ i.ker.support := e.ge ⟨z,rfl⟩
    refine ⟨fun z => ?_, fun z => h.smoothAt (hz z)⟩
    obtain ⟨_, _, _, hc, he⟩ := h.coord _ (hz z)
    exact hc.closed (fpAt ..) he
  · rintro ⟨h, hf⟩
    refine ⟨fp_iff_fg_ker.mp (fp_iff_forall_fpAt.mpr fun z =>
      (h z).fpAt.of_comp (hf z).fpAt), fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := e.le hx
    obtain ⟨_, hc, he⟩ := (h z).exists_coord_closed (hf z)
    exact hc.smoothIdeal_coord he

lemma smoothIdeal_iff {I : X.IdealSheafData} :
    f.SmoothIdeal I ↔ Smooth (I.subschemeι ≫ f) ∧ ∀ x ∈ I.support, f.SmoothAt x := by
  have e := I.subschemeι.support_ker.trans
    I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq
  rw [I.ker_subschemeι] at e
  conv_lhs => rw [← I.ker_subschemeι, smoothIdeal_ker_iff]
  exact and_congr_right fun _ => ⟨fun h x hx => by obtain ⟨z,rfl⟩ := e.le hx; exact h z,
    fun h z => h _ (e.ge ⟨z,rfl⟩)⟩

lemma RingHom.FormalCoord.of_same_span
    {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {p : R →+* A} {u : ι → A} {v : κ → A}
    (h : p.FormalCoord u) (ft : p.EssFiniteType)
    (hne : Ideal.span (Set.range u) ≠ ⊤) (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [FinitePi45 κ] (hle : Nat.card κ ≤ Nat.card ι) :
    p.FormalCoord v := by
  let I := Ideal.span (Set.range u)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I) := .of_surjective _ Ideal.Quotient.mk_surjective
  exact (h.formallySmooth_quotient Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := I))).formalCoord_ker
    h.formallySmooth ft Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans he.symm)
    ((Nat.add_le_add_left hle _).trans (h.rdim_quotient ft Ideal.Quotient.mk_surjective Ideal.mk_ker).ge)

lemma Coord.of_same_span {x : X} {u : ι → X.Os x} {v : κ → X.Os x}
    (h : f.Coord x u) (hne : Ideal.span (Set.range u) ≠ ⊤)
    (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [FinitePi45 κ] (hle : Nat.card κ ≤ Nat.card ι) :
    f.Coord x v :=
  ⟨h.fpAt, RingHom.FormalCoord.of_same_span h.formal h.fpAt.essFiniteType hne he hle⟩

end Hom

variable {ι κ : Type*} {x : X}

namespace IdealSheafData

lemma fgAt_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, FGAt x (D i).stalk) : FGAt x (iSup D).stalk := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun I : X.IdealSheafData => FGAt x I.stalk) ?_
    (fun _ a _ b => ?_) (fun i _ => h i)
  · exact (fgAt_bot x).congr (Filter.Eventually.of_forall fun _ => (stalk_bot _).symm)
  · exact (a.sup b).congr (Filter.Eventually.of_forall fun _ => (stalk_sup ..).symm)

lemma fg_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, (D i).FG) : (iSup D).FG :=
  fg_iff.mpr fun _ => fgAt_iSup fun i => (h i).fgAt _

end IdealSheafData

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma SNCAt.exists_coord_range (h : f.SNCAt x D) {e : κ → ι}
    (he : Function.Injective e) (hx : x ∈ (⨆ j, D (e j)).support) :
    ∃ t : κ → X.Os x, f.Coord x t ∧
      (∀ j, (D (e j)).stalk x = Ideal.span {t j}) ∧
      (⨆ j, D (e j)).stalk x = Ideal.span (Set.range t) := by
  simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx
  obtain ⟨u, hu, hh⟩ := h.coord
  let p (j : κ) : active x D := ⟨_, hx j⟩
  have hp : Function.Injective p := fun _ _ h => he (congrArg (fun i => i.val) h)
  refine ⟨_, hu.restrict hp, fun j => hh (p j), ?_⟩
  rw [stalk_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun j => hh (p j)

lemma SNCAt.coord_of_span (h : f.SNCAt x D) {e : κ → ι}
    (he : Function.Injective e) (hx : x ∈ (⨆ j, D (e j)).support)
    {t : κ → X.Os x} (ht : (⨆ j, D (e j)).stalk x = Ideal.span (Set.range t)) :
    f.Coord x t := by
  obtain ⟨_, hc, -, he⟩ := h.exists_coord_range he hx
  have := hc.finite
  exact hc.of_same_span (by rwa [← he, ← mem_support_iff_stalk_ne_top])
    (ht.symm.trans he) le_rfl

lemma SNCAt.coord_of_gens (h : f.SNCAt x D) {t : active x D → X.Os x}
    (ht : ∀ j : active x D, (D j).stalk x = Ideal.span {t j}) :
    f.Coord x t := by
  apply h.coord_of_span (e := fun i : active x D => i.val) Subtype.val_injective
  · simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf]
    exact fun j => j.2
  · rw [stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr ht

lemma SNC.smoothIdeal_range (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SmoothIdeal (⨆ j, D (e j)) := by
  have := h.finite
  have := Finite.of_injective _ he
  refine ⟨fg_iSup (fun _ => h.fg _), fun x hx => ?_⟩
  obtain ⟨_, hc, -, he⟩ := (h.sncAt x).exists_coord_range he hx
  exact hc.smoothIdeal_coord he

lemma SNC.smoothIdeal (h : f.SNC D) (s : Set ι) :
    f.SmoothIdeal (⨆ j : s, D j.val) :=
  h.smoothIdeal_range Subtype.val_injective

lemma SNC.smoothIdeal_mem (h : f.SNC D) (j : ι) : f.SmoothIdeal (D j) := by
  simpa using h.smoothIdeal_range (e := fun _ : Unit => j)
    (Function.injective_of_subsingleton _)

private lemma mem_support_image : i z ∈ i.ker.support :=
  i.support_ker.ge (subset_closure ⟨z,rfl⟩)

lemma SNCAt.rdim_stratum_range (h : f.SNCAt (i z) D)
    {e : κ → ι} (he : Function.Injective e) (hk : i.ker = ⨆ j, D (e j)) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card κ := by
  obtain ⟨_, hc, -, he⟩ := h.exists_coord_range he (hk ▸ mem_support_image)
  exact hc.rdim_closed (by rwa [hk])

lemma SNCAt.stratum_range {σ : Type*} (h : f.SNCAt (i z) D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNCAt z (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ he
  have := Finite.of_injective _ hm
  have fp : i.FPAt z := fpAt_iff_fgAt_ker.mpr (by
    rw [hk]
    exact fgAt_iSup fun j => h.fgAt (e j))
  let E := fun j => (D (m j)).comap i
  let p : κ ⊕ active z E → ι := Sum.elim e (m ∘ Subtype.val)
  have hp : Function.Injective p :=
    Sum.elim_injective.mpr ⟨he, hm.comp Subtype.val_injective, fun a b => hne a b⟩
  have hx : i z ∈ (⨆ j, D (p j)).support := by
    have hx : i z ∈ (⨆ j, D (e j)).support := hk ▸ mem_support_image
    simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx ⊢
    refine Sum.rec hx fun j => ?_
    have hj : z ∈ ((D (m j)).comap i).support := j.2
    rw [support_comap] at hj
    exact hj
  obtain ⟨t, hc, ht, -⟩ := h.exists_coord_range hp hx
  have hc' : f.Coord (i z) (Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
    convert hc using 1
    exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))
  refine ⟨inferInstance, fun j => ((h.fgAt (m j)).comap i z).congr
      (Filter.Eventually.of_forall fun _ => (stalk_comap ..).symm),
    _, hc'.closed_sum fp ?_, fun j => ?_⟩
  · rw [hk, stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr fun j => ht (.inl j)
  · rw [stalk_comap, (show (D (m j)).stalk (i z) = _ from ht (.inr j)),
      Ideal.map_span, Set.image_singleton]
    rfl

lemma SNC.stratum_range {σ : Type*} (h : f.SNC D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNC (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ hm
  exact snc_iff.mpr fun _ => (h.sncAt _).stratum_range he hm hne hk

lemma SNC.rdim_stratum (h : f.SNC D) (s : Set ι)
    (hk : i.ker = ⨆ j : s, D j.val) (z : Z) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card s :=
  (h.sncAt _).rdim_stratum_range Subtype.val_injective hk

lemma SNC.stratum (h : f.SNC D) (s : Set ι) (hk : i.ker = ⨆ j : s, D j.val) :
    (i ≫ f).SNC (fun j : ↥(sᶜ) => (D j.val).comap i) :=
  h.stratum_range Subtype.val_injective Subtype.val_injective
    (fun a b e => b.2 (e ▸ a.2)) hk

lemma SNC.stratum_one (h : f.SNC D) (j : ι) (hk : i.ker = D j) :
    (i ≫ f).SNC (fun j' : {i // i ≠ j} => (D j'.val).comap i) :=
  h.stratum_range (e := fun _ : Unit => j) (Function.injective_of_subsingleton _)
    Subtype.val_injective (fun _ b => b.2.symm) (by simpa)

lemma SNCAt.of_smooth_stratum [Finite ι] (fg : ∀ j, FGAt (i z) (D j).stalk)
    (prin : ∀ j : active (i z) D, ∃ t, (D j).stalk (i z) = Ideal.span {t})
    (hk : i.ker.stalk (i z) = ⨆ j : active (i z) D, (D j).stalk (i z))
    (hf : f.SmoothAt (i z)) (hs : (i ≫ f).SmoothAt z)
    (le : (i ≫ f).rdim z + Nat.card (active (i z) D) ≤ f.rdim (i z)) :
    f.SNCAt (i z) D := by
  choose t ht using prin
  refine ⟨inferInstance, fg, t, coord_of_closed hs hf ?_ le, ht⟩
  rw [hk, Ideal.span_range_eq_iSup]
  exact iSup_congr ht

/-- Criterion by expected dimension of closed strata. -/
lemma snc_iff_strata [Finite ι] : f.SNC D ↔ Smooth f ∧ ∀ s : Set ι,
    let i := (⨆ j : s, D j.val).subschemeι
    Smooth (i ≫ f) ∧ ∀ z, f.rdim (i z) = (i ≫ f).rdim z + Nat.card s := by
  refine ⟨fun h => ⟨h.smooth, fun s =>
    ⟨(h.stratum s (ker_subschemeι _)).smooth, h.rdim_stratum s (ker_subschemeι _)⟩⟩, ?_⟩
  rintro ⟨_, hs⟩
  have hp (j : ι) : (D j).FG ∧ ∀ x ∈ (D j).support, ∃ t, (D j).stalk x = Ideal.span {t} := by
    have he := hs {j}
    rw [show (⨆ p : ({j} : Set ι), D p.val) = D j from iSup_unique _,
      Nat.card_unique] at he
    obtain ⟨h, hd⟩ := he
    refine ⟨(smoothIdeal_iff.mpr ⟨h, fun x _ => f.smoothAt x⟩).fg, fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := (D j).range_subschemeι.ge hx
    have hh := (smooth_iff_forall_smoothAt.mp h z).exists_coord_closed (f.smoothAt _)
    rw [hd, Nat.add_sub_cancel_left, ker_subschemeι] at hh
    obtain ⟨t, -, ht⟩ := hh
    rw [ht, Set.range_unique]
    exact ⟨_, rfl⟩
  apply snc_iff.mpr
  intro x
  let s : Set ι := {j | x ∈ (D j).support}
  let I := ⨆ j : s, D j.val
  have hx : x ∈ I.support := by
    simp only [I, support_iSup, TopologicalSpace.Closeds.mem_iInf]
    exact fun j => j.2
  obtain ⟨z,hz⟩ := I.range_subschemeι.ge hx
  rw [← hz]
  refine SNCAt.of_smooth_stratum (fun j => (hp j).1.fgAt _)
    (fun j => (hp j).2 _ j.2) ?_ (f.smoothAt _)
    (smooth_iff_forall_smoothAt.mp (hs s).1 z) ?_
  · rw [ker_subschemeι, hz]
    exact stalk_iSup ..
  · rw [(hs s).2, hz]
    exact le_rfl

end Hom
end AlgebraicGeometry.Scheme

end
end
end
