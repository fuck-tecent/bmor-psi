import Conjectures.Erdos.MerelFrobeniusDegree.D03
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Etale

-- Intersection.TranslateAction
section

/-!
# Translation and avoidance on an algebraic group over a field

The group laws are given on points of every test scheme, with exactly the
precomposition identity in the Merel hypotheses. No projectivity is needed.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

variable {S : Scheme.{u}} {X : Over S}

/-- Points over the base itself. -/
abbrev SectionPoint (X : Over S) := Over.mk (𝟙 S) ⟶ X

/-- The data carried by the group-law clause of the frozen statement. -/
structure PointLaw (X : Over S) where
  group : ∀ Y : Over S, AddCommGroup (Y ⟶ X)
  natural : ∀ (Y Z : Over S) (f : Y ⟶ Z) (a b : Z ⟶ X),
    f ≫ @Add.add _ (group Z).toAdd a b = @Add.add _ (group Y).toAdd (f ≫ a) (f ≫ b)

variable (G : PointLaw X)

/-- The structure morphism regarded as a morphism over the base. -/
abbrev toBase (X : Over S) : X ⟶ Over.mk (𝟙 S) :=
  Over.homMk X.hom (Category.comp_id _)

theorem toBase_comp {Y : Over S} (f : Y ⟶ X) : f ≫ toBase X = toBase Y :=
  Over.OverMorphism.ext (Over.w f)

/-- Right translation on the represented functor. -/
noncomputable def addSection (a : SectionPoint X) : X ⟶ X :=
  let _ := G.group X
  𝟙 X + (toBase X ≫ a)

theorem comp_addSection {Y : Over S} (v : Y ⟶ X) (a : SectionPoint X) :
    let _ := G.group Y
    v ≫ addSection G a = v + (toBase Y ≫ a) := by
  let _ := G.group X
  let _ := G.group Y
  change v ≫ (𝟙 X + (toBase X ≫ a)) = _
  refine (G.natural Y X v _ _).trans ?_
  rw [Category.comp_id, ← Category.assoc, toBase_comp]
  rfl

theorem addSection_comp (a b : SectionPoint X) :
    let _ := G.group (Over.mk (𝟙 S))
    addSection G a ≫ addSection G b = addSection G (a + b) := by
  let _ := G.group X
  let _ := G.group (Over.mk (𝟙 S))
  rw [comp_addSection]
  change (𝟙 X + (toBase X ≫ a)) + (toBase X ≫ b) = 𝟙 X + (toBase X ≫ (a + b))
  rw [add_assoc]
  exact congrArg (fun e : X ⟶ X => 𝟙 X + e) (G.natural X _ (toBase X) a b).symm

theorem addSection_zero :
    let _ := G.group (Over.mk (𝟙 S))
    addSection G 0 = 𝟙 X := by
  let _ := G.group X
  let _ := G.group (Over.mk (𝟙 S))
  have he : toBase X ≫ ((0 : SectionPoint X) + 0) =
      toBase X ≫ (0 : SectionPoint X) + toBase X ≫ (0 : SectionPoint X) :=
    G.natural _ _ _ _ _
  rw [add_zero] at he
  change 𝟙 X + (toBase X ≫ (0 : SectionPoint X)) = _
  rw [add_eq_left.mp he.symm, add_zero]

/-- The inverse to translation by a is translation by -a. -/
noncomputable def translateIso (a : SectionPoint X) : X ≅ X := by
  let _ := G.group (Over.mk (𝟙 S))
  exact ⟨addSection G a, addSection G (-a),
    by rw [addSection_comp, add_neg_cancel, addSection_zero],
    by rw [addSection_comp, neg_add_cancel, addSection_zero]⟩

noncomputable def translation (a : SectionPoint X) : X.left ≅ X.left :=
  (Over.forget S).mapIso (translateIso G a)

theorem translation_over (a : SectionPoint X) :
    (translation G a).hom ≫ X.hom = X.hom := Over.w (addSection G a)

theorem point_addSection (x a : SectionPoint X) :
    let _ := G.group (Over.mk (𝟙 S))
    x ≫ addSection G a = x + a := by
  let _ := G.group (Over.mk (𝟙 S))
  have he : toBase (Over.mk (𝟙 S)) = 𝟙 _ := Over.OverMorphism.ext rfl
  rw [comp_addSection, he, Category.id_comp]

theorem translation_eval_comm (x a : SectionPoint X) (o : S) :
    (translation G a).hom (x.left o) = (translation G x).hom (a.left o) := by
  let _ := G.group (Over.mk (𝟙 S))
  have h : x ≫ addSection G a = a ≫ addSection G x := by
    rw [point_addSection, point_addSection, add_comm]
  exact congrArg (fun e : SectionPoint X => e.left o) h

/-- Transport the given laws along base extension, including passage to an
algebraic closure. The adjunction identifies points on the two sides. -/
noncomputable def baseChangeLaw {T : Scheme.{u}} (k : T ⟶ S) :
    PointLaw ((Over.pullback k).obj X) := by
  let adj := Over.mapPullbackAdj k
  let e := fun Y : Over T => adj.homEquiv Y X
  let A := fun Y : Over T => G.group ((Over.map k).obj Y)
  refine ⟨fun Y => @Equiv.addCommGroup _ _ (e Y).symm (A Y), ?_⟩
  intro Y Z f a b
  let _ := A Y
  let _ := A Z
  change f ≫ e Z ((e Z).symm a + (e Z).symm b) =
    e Y ((e Y).symm (f ≫ a) + (e Y).symm (f ≫ b))
  have h (z : Z ⟶ (Over.pullback k).obj X) :
      (e Y).symm (f ≫ z) = (Over.map k).map f ≫ (e Z).symm z := by
    apply (e Y).injective
    rw [Equiv.apply_symm_apply]
    symm
    exact (adj.homEquiv_naturality_left f ((e Z).symm z)).trans
      (by rw [show adj.homEquiv Z X = e Z from rfl, Equiv.apply_symm_apply])
  rw [h, h]
  exact (adj.homEquiv_naturality_left f _).symm.trans
    (congrArg (e Y) (G.natural _ _ ((Over.map k).map f) _ _))


/-- Homogeneity on closed points makes each irreducible component open.
In a preconnected space this forces the whole space to be preirreducible. -/
theorem preirreducible_of_closed_transitive {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] [JacobsonSpace T] [PreconnectedSpace T]
    (h : ∀ x y : T, IsClosed ({x} : Set T) → IsClosed ({y} : Set T) →
      ∃ e : T ≃ₜ T, e x = y) : PreirreducibleSpace T := by
  rcases isEmpty_or_nonempty T with he | hone
  · infer_instance
  let o := Classical.choice hone
  obtain ⟨Z, hZ, _⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    ({o} : Set T) isIrreducible_singleton
  have hclosed := isClosed_of_mem_irreducibleComponents _ hZ
  obtain ⟨U, hU, hne, hUZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  have hzo : IsOpen Z := by
    rw [← interior_eq_iff_isOpen]
    refine interior_subset.antisymm ?_
    by_contra hn
    obtain ⟨y, ⟨hy, hyn⟩, hyc⟩ := nonempty_inter_closedPoints
      (Set.sdiff_nonempty.mpr hn) (hclosed.inter isOpen_interior.isClosed_compl).isLocallyClosed
    obtain ⟨e, rfl⟩ := h x y hxc hyc
    have eu : IsOpen (e '' U) := e.isOpenMap _ hU
    have ei := hZ.1.image e e.continuous.continuousOn
    have ec : IsClosed (e '' Z) := e.isClosedMap _ hclosed
    have hsub : Z ⊆ e '' Z :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.1.2 eu
        ⟨_, hy, Set.mem_image_of_mem e hx⟩).trans
        (closure_minimal (Set.inter_subset_right.trans (Set.image_mono hUZ)) ec)
    exact hyn (interior_maximal ((Set.image_mono hUZ).trans (hZ.2 ei hsub)) eu
      (Set.mem_image_of_mem e hx))
  have hu := IsClopen.eq_univ ⟨hclosed, hzo⟩ hZ.1.1
  exact ⟨hu ▸ hZ.1.2⟩

section Field

variable {K : Type u} [Field K] [IsAlgClosed K] {A : Over (Spec (.of K))}

/-- Turn a closed point into a section over an algebraically closed field. -/
theorem section_of_closed [LocallyOfFiniteType A.hom] (x : A.left) (hx : IsClosed {x}) :
    ∃ a : SectionPoint A, a.left (IsLocalRing.closedPoint K) = x :=
  ⟨Over.homMk (pointOfClosedPoint A.hom x hx) (pointOfClosedPoint_comp A.hom x hx),
    pointOfClosedPoint_apply A.hom x hx _⟩

variable (H : PointLaw A)

include H in
theorem translation_transitive [LocallyOfFiniteType A.hom]
    (x y : A.left) (hx : IsClosed {x}) (hy : IsClosed {y}) :
    ∃ a : SectionPoint A, (translation H a).hom x = y := by
  let _ := H.group (Over.mk (𝟙 _))
  obtain ⟨a, rfl⟩ := section_of_closed x hx
  obtain ⟨b, rfl⟩ := section_of_closed y hy
  refine ⟨b - a, ?_⟩
  have he : a ≫ addSection H (b - a) = b := by
    rw [point_addSection, add_comm, sub_add_cancel]
  exact congrArg (fun e : SectionPoint A => e.left (IsLocalRing.closedPoint K)) he

include H in
theorem preirreducible_of_group [LocallyOfFiniteType A.hom]
    [NoetherianSpace A.left] [PreconnectedSpace A.left] :
    PreirreducibleSpace A.left := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  refine preirreducible_of_closed_transitive fun x y hx hy => ?_
  obtain ⟨a, ha⟩ := translation_transitive H x y hx hy
  exact ⟨(translation H a).hom.homeomorph, ha⟩

/-- A finite set of bad points, including nonclosed associated points, is
avoided by every rational translation in a single nonempty open set. -/
theorem translation_good_open [LocallyOfFiniteType A.hom]
    [PreirreducibleSpace A.left] (D : A.left.IdealSheafData)
    (hd : (D.support : Set A.left) ≠ Set.univ) (P : Set A.left) (hp : P.Finite) :
    ∃ U : Set A.left, IsOpen U ∧ U.Nonempty ∧ ∀ a : SectionPoint A,
      a.left (IsLocalRing.closedPoint K) ∈ U →
      Disjoint P ((D.comap (translation H a).hom).support : Set A.left) := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  have hne := Set.nonempty_compl.mpr hd
  induction P, hp using Set.Finite.induction_on with
  | empty => exact ⟨_, D.support.isClosed.isOpen_compl, hne, fun _ _ => Set.empty_disjoint _⟩
  | @insert x P _ _ ih =>
    obtain ⟨U, hu, hun, hgood⟩ := ih
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
    obtain ⟨b, rfl⟩ := section_of_closed y hyc
    let e := (translation H b).hom
    let V := e ⁻¹' (D.support : Set A.left)ᶜ
    have hv : IsOpen V := D.support.isClosed.isOpen_compl.preimage e.continuous
    refine ⟨U ∩ V, hu.inter hv,
      nonempty_preirreducible_inter hu hv hun (hne.preimage e.surjective), ?_⟩
    intro a ha
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · have hm := closure_minimal (Set.singleton_subset_iff.mpr hz')
        (D.comap (translation H a).hom).support.isClosed hy
      rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage] at hm
      change (translation H a).hom (b.left (IsLocalRing.closedPoint K)) ∈ D.support at hm
      exact ha.2 ((congrArg (fun z => z ∈ D.support)
        (translation_eval_comm H b a (IsLocalRing.closedPoint K))).mp hm)
    · exact Set.disjoint_left.mp (hgood a ha.1) hz hz'

/-- The selected translate need only be rational over the algebraically
closed field used for the moving argument. -/
theorem exists_translation_avoiding [LocallyOfFiniteType A.hom]
    [PreirreducibleSpace A.left] (D : A.left.IdealSheafData)
    (hd : (D.support : Set A.left) ≠ Set.univ) (P : Set A.left) (hp : P.Finite) :
    ∃ a : SectionPoint A, Disjoint P ((D.comap (translation H a).hom).support : Set A.left) := by
  have := LocallyOfFiniteType.jacobsonSpace A.hom
  obtain ⟨U, hu, hn, h⟩ := translation_good_open H D hd P hp
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hn hu.isLocallyClosed
  obtain ⟨a, rfl⟩ := section_of_closed x hxc
  exact ⟨a, h a hx⟩

end Field

end MerelFD.Intersection

end

-- Intersection.NormalizedLaw
section

/-!
# Base change of the specified group law on functorial points

Under the pullback adjunction, a base-changed point corresponds to
precomposition by the counit. The naturality of the original law then
implies additivity, even for a non-flat base change.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

variable {S T : Scheme.{u}} {X Y : Over S} (G : PointLaw X) (k : T ⟶ S)

/-- Base extension is additive for the original and transported laws. -/
theorem baseChange_map_add (f g : Y ⟶ X) :
    let _ := G.group Y
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
    (Over.pullback k).map (f + g) = (Over.pullback k).map f + (Over.pullback k).map g := by
  let _ := G.group Y
  let adj := Over.mapPullbackAdj k
  let V := (Over.pullback k).obj Y
  let e := adj.homEquiv V X
  let p := (adj.homEquiv V Y).symm (𝟙 V)
  let _ := G.group ((Over.map k).obj V)
  have h (a : Y ⟶ X) : e.symm ((Over.pullback k).map a) = p ≫ a := by
    simpa only [Category.id_comp] using adj.homEquiv_naturality_right_symm (𝟙 V) a
  change (Over.pullback k).map (f + g) =
    e (e.symm ((Over.pullback k).map f) + e.symm ((Over.pullback k).map g))
  rw [← Equiv.symm_apply_eq, h, h, h]
  exact G.natural _ _ p f g

/-- Base change on all points with a given test object. -/
noncomputable def baseChangeHom (Y : Over S) :
    let _ := G.group Y
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
    (Y ⟶ X) →+ ((Over.pullback k).obj Y ⟶ (Over.pullback k).obj X) := by
  let _ := G.group Y
  let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
  exact AddMonoidHom.mk' (Over.pullback k).map (baseChange_map_add G k)

theorem baseChange_map_zero (Y : Over S) :
    let _ := G.group Y
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
    (Over.pullback k).map (0 : Y ⟶ X) = 0 := by
  intro hY hV
  exact (baseChangeHom G k Y).map_zero

theorem baseChange_map_neg (f : Y ⟶ X) :
    let _ := G.group Y
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
    (Over.pullback k).map (-f) = -(Over.pullback k).map f := by
  intro hY hV
  exact map_neg (baseChangeHom G k Y) f

theorem baseChange_map_sub (f g : Y ⟶ X) :
    let _ := G.group Y
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
    (Over.pullback k).map (f - g) = (Over.pullback k).map f - (Over.pullback k).map g := by
  intro hY hV
  exact map_sub (baseChangeHom G k Y) f g

theorem baseChange_map_nsmul (n : ℕ) (f : Y ⟶ X) :
    let _ := G.group Y
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj Y)
    (Over.pullback k).map (n • f) = n • (Over.pullback k).map f := by
  intro hY hV
  exact map_nsmul (baseChangeHom G k Y) n f

/-- This is the difference appearing in the Frobenius degree formula. -/
theorem baseChange_map_nsmul_id_sub (n : ℕ) (F : X ⟶ X) :
    let _ := G.group X
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj X)
    (Over.pullback k).map (n • (𝟙 X : X ⟶ X) - F) =
      n • 𝟙 ((Over.pullback k).obj X) - (Over.pullback k).map F := by
  intro hX hV
  rw [baseChange_map_sub G k, baseChange_map_nsmul G k, (Over.pullback k).map_id]

theorem baseChange_map_nsmul_id_add (n : ℕ) (F : X ⟶ X) :
    let _ := G.group X
    let _ := (baseChangeLaw G k).group ((Over.pullback k).obj X)
    (Over.pullback k).map (n • (𝟙 X : X ⟶ X) + F) =
      n • 𝟙 ((Over.pullback k).obj X) + (Over.pullback k).map F := by
  intro hX hV
  rw [baseChange_map_add G k, baseChange_map_nsmul G k, (Over.pullback k).map_id]

/-- Iteration refers to composition in the endomorphism monoid. -/
theorem baseChange_map_end_pow (F : X ⟶ X) (r : ℕ) :
    (Over.pullback k).map (End.of F ^ r).asHom =
      (End.of ((Over.pullback k).map F) ^ r).asHom :=
  congrArg End.asHom (map_pow ((Over.pullback k).mapEnd X) (End.of F) r)

end MerelFD.Intersection

end

-- Intersection.NormalizedPullback
section

/-!
# Finite étale endomorphisms after scalar extension

The underlying morphism of the map given by the pullback functor is itself
a base change. Its rank is the original rank at every point whenever the
original target is preconnected. For endomorphisms this rank is positive.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {S T : Scheme.{u}} {A B : Over S}

theorem baseChange_proper (k : T ⟶ S) (A : Over S) [IsProper A.hom] :
    IsProper ((Over.pullback k).obj A).hom :=
  inferInstanceAs (IsProper (pullback.snd A.hom k))

theorem baseChange_connected [Subsingleton T] [Nonempty T] (k : T ⟶ S)
    (A : Over S) [GeometricallyConnected A.hom] :
    ConnectedSpace ((Over.pullback k).obj A).left :=
  GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd A.hom k)

/-- The two first projections give the comparison square for an over-morphism. -/
theorem baseChange_map_square (k : T ⟶ S) (f : A ⟶ B) :
    IsPullback (pullback.fst A.hom k) ((Over.pullback k).map f).left f.left
      (pullback.fst B.hom k) := by
  have hw : pullback.fst A.hom k ≫ f.left = ((Over.pullback k).map f).left ≫
      pullback.fst B.hom k := by
    exact (pullback.lift_fst _ _ _).symm
  have hs : ((Over.pullback k).map f).left ≫ pullback.snd B.hom k = pullback.snd A.hom k :=
    Over.w ((Over.pullback k).map f)
  refine IsPullback.of_bot ?_ hw (IsPullback.of_hasPullback B.hom k)
  rw [hs, Over.w]
  exact IsPullback.of_hasPullback A.hom k

/-- Compare the geometric rank with the original rank at an arbitrary point. -/
theorem baseChange_map_finrank (k : T ⟶ S) (f : A ⟶ B) [IsFinite f.left] [Flat f.left]
    [LocallyOfFinitePresentation f.left] [PreconnectedSpace B.left]
    (y : B.left) (z : ((Over.pullback k).obj B).left) :
    ((Over.pullback k).map f).left.finrank z = f.left.finrank y :=
  (Scheme.Hom.finrank_of_isPullback _ _ _ _ (baseChange_map_square k f) z).trans
    (f.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _)

/-- Finite étale endomorphisms over a point stay finite, flat and surjective
under any base change. The rank at a new point is independent of both points. -/
theorem baseChange_endomorphism [Subsingleton S] [Nonempty S] [GeometricallyConnected A.hom]
    (k : T ⟶ S) (f : A ⟶ A) [IsFinite f.left] [Etale f.left] :
    let f' := (Over.pullback k).map f
    IsFinite f'.left ∧ Flat f'.left ∧ Surjective f'.left ∧
      ∀ (y : A.left) (z : ((Over.pullback k).obj A).left), f'.left.finrank z = f.left.finrank y := by
  intro f'
  have : ConnectedSpace A.left := GeometricallyConnected.connectedSpace_of_subsingleton A.hom
  have hf : IsFinite f'.left := MorphismProperty.of_isPullback (baseChange_map_square k f) inferInstance
  have he : Etale f'.left := MorphismProperty.of_isPullback (baseChange_map_square k f) inferInstance
  refine ⟨hf, inferInstance, f'.left.one_le_finrank_iff_surjective.mp ?_, baseChange_map_finrank k f⟩
  intro z
  let x := pullback.fst A.hom k z
  exact (f.left.one_le_finrank_map x).trans_eq (baseChange_map_finrank k f (f.left x) z).symm

/-- A proper geometrically connected group is irreducible over an algebraically
closed field. The identity section supplies an actual point. -/
theorem baseChange_irreducible {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [IsProper A.hom] [GeometricallyConnected A.hom]
    (k : Spec (.of Ω) ⟶ S) (G : PointLaw A) :
    IrreducibleSpace ((Over.pullback k).obj A).left := by
  let V := (Over.pullback k).obj A
  let H := baseChangeLaw G k
  have : IsProper V.hom := baseChange_proper k A
  have : ConnectedSpace V.left := baseChange_connected k A
  have := QuasiCompact.compactSpace_of_compactSpace V.hom
  have := LocallyOfFiniteType.isLocallyNoetherian V.hom
  have : AlgebraicGeometry.IsNoetherian V.left := ⟨⟩
  have := preirreducible_of_group H
  let _ := H.group (Over.mk (𝟙 _))
  exact ⟨⟨(0 : SectionPoint V).left (IsLocalRing.closedPoint Ω)⟩⟩

end MerelFD.Intersection

end
