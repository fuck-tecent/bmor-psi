import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Conjectures.Erdos.MerelFrobeniusDegree.D10
import Conjectures.Erdos.MerelFrobeniusDegree.D06
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

-- Intersection.TopLine
section

/-!
# A line parameter with specified endpoint values

Use the polynomial coordinate on the affine line and the sections given by
evaluation at zero and one. These values are preserved on the two graphs.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- An irreducible parameter scheme with a global function separating two sections. -/
theorem exists_line_parameter (K : Type u) [Field K] :
    ∃ (B : Over (Spec (.of K))) (_ : LocallyOfFiniteType B.hom)
      (_ : PreirreducibleSpace B.left) (_ : CompactSpace B.left) (s t : SectionPoint B) (z : Γ(B.left, ⊤)),
      s.left.appTop z = 0 ∧ t.left.appTop z = 1 := by
  let f := CommRingCat.ofHom (algebraMap K (Polynomial K))
  let B := Over.mk (Spec.map f)
  have hf : LocallyOfFiniteType B.hom := by
    change LocallyOfFiniteType (Spec.map f)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hB : PreirreducibleSpace B.left :=
    inferInstanceAs (PreirreducibleSpace (Spec (.of (Polynomial K))))
  have hc : CompactSpace B.left := inferInstanceAs (CompactSpace (Spec (.of (Polynomial K))))
  let g (c : K) := CommRingCat.ofHom (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom
  have hfg (c : K) : f ≫ g c = 𝟙 (CommRingCat.of K) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (Polynomial.aeval c : Polynomial K →ₐ[K] K).commutes x
  let s (c : K) : SectionPoint B :=
    Over.homMk (Spec.map (g c)) (by
      change Spec.map (g c) ≫ Spec.map f = 𝟙 _
      rw [← Spec.map_comp, hfg, Spec.map_id])
  let z : Γ(B.left, ⊤) := (Scheme.ΓSpecIso (.of (Polynomial K))).inv Polynomial.X
  have hs (c : K) : (s c).left.appTop z = (Scheme.ΓSpecIso (.of K)).inv c := by
    change ((Scheme.ΓSpecIso (.of (Polynomial K))).inv ≫ (Spec.map (g c)).appTop)
      Polynomial.X = _
    rw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg ((Scheme.ΓSpecIso (.of K)).inv) (Polynomial.aeval_X c)
  exact ⟨B, hf, hB, hc, s 0, s 1, z, (hs 0).trans (map_zero _), (hs 1).trans (map_one _)⟩

variable {S : Scheme.{u}} (A : Over S) {B : Over S}

theorem parameterGraph_appTop_zero (s : SectionPoint B) (z : Γ(B.left, ⊤))
    (hs : s.left.appTop z = 0) :
    (parameterGraph A s).appTop ((pullback.snd A.hom B.hom).appTop z) = 0 := by
  change (parameterGraph A s ≫ pullback.snd A.hom B.hom).appTop z = 0
  rw [parameterGraph_snd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, map_zero]

theorem parameterGraph_appTop_one (t : SectionPoint B) (z : Γ(B.left, ⊤))
    (ht : t.left.appTop z = 1) :
    (parameterGraph A t).appTop ((pullback.snd A.hom B.hom).appTop z) = 1 := by
  change (parameterGraph A t ≫ pullback.snd A.hom B.hom).appTop z = 1
  rw [parameterGraph_snd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ht, map_one]

end MerelFD.Intersection

end

-- Intersection.TopPencil
section

/-!
# Two sections in a common frame

At a point we keep both section coefficients in a chosen frame. Near
each point a single pair of regular functions represents these coefficients
up to the same unit. No global trivialization is assumed.
-/

namespace MerelFD.Intersection

open AlgebraicGeometry CategoryTheory

universe u
variable {X Y : Scheme.{u}} {D E : X.IdealSheafData}

structure Pencil (D E : X.IdealSheafData) where
  a : ∀ x : X, X.presheaf.stalk x
  b : ∀ x : X, X.presheaf.stalk x
  first : ∀ x, stalkIdeal D x = Ideal.span {a x}
  second : ∀ x, stalkIdeal E x = Ideal.span {b x}
  frame : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ f g : Γ(X,U),
    ∀ y : X, ∀ h : y ∈ U, ∃ v : X.presheaf.stalk y, IsUnit v ∧
      X.presheaf.germ U y h f = v * a y ∧ X.presheaf.germ U y h g = v * b y

namespace Pencil

variable (P : Pencil D E)

/-- Pull the pair back together to preserve the transition units. -/
noncomputable def comap (q : Y ⟶ X) : Pencil (D.comap q) (E.comap q) where
  a y := (q.stalkMap y).hom (P.a (q y))
  b y := (q.stalkMap y).hom (P.b (q y))
  first y := by rw [stalkIdeal_comap, P.first, Ideal.map_span, Set.image_singleton]
  second y := by rw [stalkIdeal_comap, P.second, Ideal.map_span, Set.image_singleton]
  frame y := by
    obtain ⟨U, hu, f, g, h⟩ := P.frame (q y)
    refine ⟨q ⁻¹ᵁ U, hu, q.app U f, q.app U g, ?_⟩
    intro z hz
    obtain ⟨v, hv, hf, hg⟩ := h (q z) hz
    refine ⟨(q.stalkMap z).hom v, hv.map _, ?_, ?_⟩
    · rw [← q.germ_stalkMap_apply U z hz, hf]
      exact map_mul (q.stalkMap z).hom _ _
    · rw [← q.germ_stalkMap_apply U z hz, hg]
      exact map_mul (q.stalkMap z).hom _ _

noncomputable def coeff (z : Γ(X, ⊤)) (x : X) : X.presheaf.stalk x :=
  let t := X.presheaf.germ ⊤ x (Set.mem_univ x) z
  (1 - t) * P.a x + t * P.b x

/-- Local principal equations for a combination varying by a global function. -/
theorem coeff_local (z : Γ(X, ⊤)) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : Γ(X,U), ∀ y : X, ∀ hy : y ∈ U,
      Ideal.span {P.coeff z y} = Ideal.span {(X.presheaf.germ U y hy).hom f} := by
  obtain ⟨U, hu, f, g, h⟩ := P.frame x
  let i : U ⟶ ⊤ := homOfLE le_top
  let w : Γ(X, U) := X.presheaf.map i.op z
  refine ⟨U, hu, (1 - w) * f + w * g, ?_⟩
  intro y hy
  obtain ⟨v, hv, hf, hg⟩ := h y hy
  let r := (X.presheaf.germ U y hy).hom
  have hw : r w = X.presheaf.germ ⊤ y (Set.mem_univ y) z :=
    X.presheaf.germ_res_apply i y hy z
  have e : r ((1 - w) * f + w * g) = P.coeff z y * v := by
    rw [map_add, map_mul, map_mul, map_sub, map_one, hw,
      show r f = _ from hf, show r g = _ from hg]
    unfold coeff
    ring
  rw [e, Ideal.span_singleton_mul_right_unit hv]

theorem map_coeff_zero {q : Y ⟶ X} {z : Γ(X, ⊤)} (h : q.appTop z = 0) (y : Y) :
    (q.stalkMap y).hom (P.coeff z (q y)) = (q.stalkMap y).hom (P.a (q y)) := by
  have ht : (q.stalkMap y).hom (X.presheaf.germ ⊤ (q y) (Set.mem_univ _) z) = 0 :=
    (q.germ_stalkMap_apply ⊤ y (Set.mem_univ _) z).trans
      ((congrArg (fun w => Y.presheaf.germ ⊤ y (Set.mem_univ _) w) h).trans
        (map_zero (Y.presheaf.germ ⊤ y (Set.mem_univ _)).hom))
  simp only [coeff, map_add, map_mul, map_sub, map_one, ht, sub_zero, one_mul, zero_mul, add_zero]

theorem map_coeff_one {q : Y ⟶ X} {z : Γ(X, ⊤)} (h : q.appTop z = 1) (y : Y) :
    (q.stalkMap y).hom (P.coeff z (q y)) = (q.stalkMap y).hom (P.b (q y)) := by
  have ht : (q.stalkMap y).hom (X.presheaf.germ ⊤ (q y) (Set.mem_univ _) z) = 1 :=
    (q.germ_stalkMap_apply ⊤ y (Set.mem_univ _) z).trans
      ((congrArg (fun w => Y.presheaf.germ ⊤ y (Set.mem_univ _) w) h).trans
        (map_one (Y.presheaf.germ ⊤ y (Set.mem_univ _)).hom))
  simp only [coeff, map_add, map_mul, map_sub, map_one, ht, sub_self, one_mul, zero_mul, zero_add]

end Pencil

end MerelFD.Intersection

end

-- Intersection.TopStalk
section

/-!
# Detecting ideal membership on stalks

A section vanishes on a closed subscheme exactly when its germ at each
point of the ambient open lies in the corresponding ideal. This also
determines membership in the direct image along a quasi-compact morphism.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- Test vanishing on a closed subscheme using germs on any open. -/
theorem subscheme_app_eq_zero_iff (J : X.IdealSheafData) (U : X.Opens) (s : Γ(X, U)) :
    J.subschemeι.app U s = 0 ↔
      ∀ x : X, ∀ hx : x ∈ U, (X.presheaf.germ U x hx).hom s ∈ stalkIdeal J x := by
  constructor
  · intro h x hx
    by_cases ht : x ∈ J.support
    · obtain ⟨z, rfl⟩ := (Set.ext_iff.mp J.range_subschemeι x).mpr ht
      rw [stalkIdeal_eq_ker]
      change J.subschemeι.stalkMap z (X.presheaf.germ U (J.subschemeι z) hx s) = 0
      rw [J.subschemeι.germ_stalkMap_apply, h, map_zero]
    · rw [stalkIdeal_eq_top_of_notMem_support J x ht]
      exact Submodule.mem_top
  · intro h
    apply TopCat.Presheaf.section_ext J.subscheme.sheaf (J.subschemeι ⁻¹ᵁ U)
    intro z hz
    have he := h (J.subschemeι z) hz
    rw [stalkIdeal_eq_ker] at he
    rw [map_zero]
    exact (J.subschemeι.germ_stalkMap_apply U z hz s).symm.trans he

/-- Membership in the ideal on an affine chart can be checked on all stalks. -/
theorem mem_ideal_iff_germ_mem (J : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U)) :
    s ∈ J.ideal U ↔ ∀ x : X, ∀ hx : x ∈ U.1,
      (X.presheaf.germ U.1 x hx).hom s ∈ stalkIdeal J x := by
  rw [← subscheme_app_eq_zero_iff J U.1 s]
  have he := J.subschemeι.ker_apply U
  rw [J.ker_subschemeι] at he
  rw [he]
  rfl

/-- The stalk ideals determine the entire scheme-theoretic ideal. -/
theorem stalkIdeal_ext {I J : X.IdealSheafData}
    (h : ∀ x : X, stalkIdeal I x = stalkIdeal J x) : I = J := by
  apply Scheme.IdealSheafData.ext
  funext U
  ext s
  simp only [mem_ideal_iff_germ_mem, h]

/-- On the source of a quasi-compact morphism one can test membership
in the direct image using the pulled-back section. -/
theorem mem_map_ideal_iff_germ_mem (J : Y.IdealSheafData) (f : Y ⟶ X) [QuasiCompact f]
    (U : X.affineOpens) (s : Γ(X, U)) :
    s ∈ (J.map f).ideal U ↔ ∀ y : Y, ∀ hy : f y ∈ U.1,
      (f.stalkMap y).hom ((X.presheaf.germ U.1 (f y) hy).hom s) ∈ stalkIdeal J y := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply]
  change J.subschemeι.app (f ⁻¹ᵁ U.1) (f.app U.1 s) = 0 ↔ _
  rw [subscheme_app_eq_zero_iff]
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  exact iff_of_eq (congrArg (fun t => t ∈ stalkIdeal J y)
    (f.germ_stalkMap_apply U.1 y hy s).symm)

end MerelFD.Intersection

end

-- Intersection.TopGluing
section

/-!
# Gluing locally principal stalk ideals

On each member of a finite cover we form the ideal of its equation and
take the direct image. The finite intersection of these ideal sheaves
imposes exactly the required germ conditions on every affine open.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

variable {X : Scheme.{u}}

/-- Extending an ideal of global sections to the stalk. -/
theorem stalkIdeal_ofIdealTop (L : Ideal Γ(X, ⊤)) (x : X) :
    stalkIdeal (Scheme.IdealSheafData.ofIdealTop L) x =
      L.map (X.presheaf.germ ⊤ x trivial).hom := by
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [stalkIdeal_eq_map _ ⟨V, hV⟩ x hx, Scheme.IdealSheafData.ofIdealTop_ideal,
    Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res]

variable [AlgebraicGeometry.IsNoetherian X] (I : ∀ x : X, Ideal (X.presheaf.stalk x))

private theorem extend_equation (U : X.Opens) (s : Γ(X, U))
    (hs : ∀ y : X, ∀ hy : y ∈ U, I y = Ideal.span {(X.presheaf.germ U y hy).hom s}) :
    ∃ J : X.IdealSheafData, ∀ (V : X.affineOpens) (t : Γ(X, V)),
      t ∈ J.ideal V ↔ ∀ y : X, y ∈ U → ∀ hy : y ∈ V.1,
        (X.presheaf.germ V.1 y hy).hom t ∈ I y := by
  have : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set X)
  let r : Γ(U, ⊤) := U.ι.appLE U ⊤ U.ι_preimage_self.ge s
  let J : U.toScheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (Ideal.span {r})
  have he (y : U.toScheme) : stalkIdeal J y = (I (U.ι y)).map (U.ι.stalkMap y).hom := by
    unfold J
    rw [stalkIdeal_ofIdealTop, hs (U.ι y) y.property,
      Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    have hr : U.toScheme.presheaf.germ ⊤ y trivial r =
        U.ι.stalkMap y (X.presheaf.germ U (U.ι y) y.property s) := by
      exact (U.toScheme.presheaf.germ_res_apply (homOfLE U.ι_preimage_self.ge) y trivial
        (U.ι.app U s)).trans (U.ι.germ_stalkMap_apply U y y.property s).symm
    exact congrArg (fun a => Ideal.span {a}) hr
  have hm (y : U.toScheme) (a : X.presheaf.stalk (U.ι y)) :
      (U.ι.stalkMap y).hom a ∈ stalkIdeal J y ↔ a ∈ I (U.ι y) := by
    rw [he, ← Ideal.mem_comap, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y))]
  refine ⟨J.map U.ι, fun V t => ?_⟩
  rw [mem_map_ideal_iff_germ_mem]
  constructor
  · intro h y hy hv
    exact (hm ⟨y, hy⟩ _).mp (h ⟨y, hy⟩ hv)
  · intro h y hv
    exact (hm y _).mpr (h (U.ι y) y.property hv)

/-- Locally given principal ideals of the stalks glue on a Noetherian scheme.
The local equations may include zero divisors and units. -/
theorem exists_idealSheafData_of_stalks
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ f : Γ(X, U),
      ∀ y : X, ∀ hy : y ∈ U, I y = Ideal.span {(X.presheaf.germ U y hy).hom f}) :
    ∃ J : X.IdealSheafData, ∀ x, stalkIdeal J x = I x := by
  choose U hu s hs using h
  choose L hL using fun x => extend_equation I (U x) (s x) (hs x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hu x⟩)
  let J : X.IdealSheafData := ⨅ i : F, L i
  have hj (V : X.affineOpens) (t : Γ(X, V)) :
      t ∈ J.ideal V ↔ ∀ y : X, ∀ hy : y ∈ V.1, (X.presheaf.germ V.1 y hy).hom t ∈ I y := by
    unfold J
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    constructor
    · intro ht y hy
      obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
      exact (hL i V t).mp (ht ⟨i, hi⟩) y hi' hy
    · exact fun ht i => (hL i V t).mpr (fun y _ => ht y)
  refine ⟨J, fun x => ?_⟩
  obtain ⟨V, hV, hx, hsub⟩ := exists_isAffineOpen_mem_and_subset (hu x)
  let W : X.affineOpens := ⟨V, hV⟩
  rw [stalkIdeal_eq_map J W x hx]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun t ht => (hj W t).mp ht x hx)) ?_
  let i : V ⟶ U x := homOfLE hsub
  let t : Γ(X, V) := X.presheaf.map i.op (s x)
  have ht : t ∈ J.ideal W := by
    refine (hj W t).mpr fun y hy => ?_
    rw [hs x y (hsub hy)]
    exact (X.presheaf.germ_res_apply i y hy (s x)).symm ▸ Ideal.mem_span_singleton_self _
  rw [hs x x (hu x), Ideal.span_singleton_le_iff_mem]
  exact (X.presheaf.germ_res_apply i x hx (s x)) ▸ Ideal.mem_map_of_mem _ ht

end MerelFD.Intersection

end

-- Intersection.TopDeformation
section

/-!
# Deforming the equations and their translations together

The parameters for translation can vary independently of the initial
family of equations. The product parameter space compares two moved fibres
without requiring an intermediate fibre to have a proper intersection.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

section Product

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Intersect the images of two opens under the open projection, choose
a rational point there, and intersect the opens in that single fibre. -/
theorem parameterProduct_preirreducible (C B : Over (Spec (.of K)))
    [LocallyOfFiniteType B.hom] [PreirreducibleSpace C.left] [PreirreducibleSpace B.left] :
    PreirreducibleSpace (parameterProduct C B).left := by
  change PreirreducibleSpace (pullback C.hom B.hom : Scheme.{u})
  have := LocallyOfFiniteType.jacobsonSpace B.hom
  let p := pullback.snd C.hom B.hom
  have hpo : IsOpenMap p := (pullback.snd C.hom B.hom).isOpenMap
  apply PreirreducibleSpace.of_forall_nonempty_inter
  intro U V hu hv hun hvn
  have h₁ := hpo U hu
  have h₂ := hpo V hv
  obtain ⟨y, ⟨hyu, hyv⟩, hyc⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter h₁ h₂ (hun.image p) (hvn.image p))
    (h₁.inter h₂).isLocallyClosed
  obtain ⟨b, rfl⟩ := section_of_closed y hyc
  have lift_open (W : Set (pullback C.hom B.hom : Scheme.{u}))
      (hw : b.left (IsLocalRing.closedPoint K) ∈ p '' W) :
      (parameterGraph C b ⁻¹' W).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hw
    have hz'' : z ∈ Set.range (pullback.fst p b.left) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨_, hz'.symm⟩
    obtain ⟨v, rfl⟩ := hz''
    let sq := parameterGraph_square C b
    refine ⟨sq.isoPullback.inv v, ?_⟩
    change parameterGraph C b (sq.isoPullback.inv v) ∈ W
    rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst]
    exact hz
  obtain ⟨x, hxu, hxv⟩ := nonempty_preirreducible_inter
    (hu.preimage (parameterGraph C b).continuous) (hv.preimage (parameterGraph C b).continuous)
    (lift_open U hyu) (lift_open V hyv)
  exact ⟨parameterGraph C b x, hxu, hxv⟩

end Product

section Maps

variable {S : Scheme.{u}} {A B C T : Over S}

private noncomputable def pairSection (u : SectionPoint C) (s : SectionPoint B) :
    SectionPoint (parameterProduct C B) :=
  Over.homMk (pullback.lift u.left s.left ((Over.w u).trans (Over.w s).symm))
    (by change _ ≫ pullback.fst C.hom B.hom ≫ C.hom = _
        rw [← Category.assoc, pullback.lift_fst, Over.w])

private noncomputable def firstParam (C B : Over S) : parameterProduct C B ⟶ C :=
  Over.homMk (pullback.fst C.hom B.hom) rfl

private noncomputable def secondParam (C B : Over S) : parameterProduct C B ⟶ B :=
  Over.homMk (pullback.snd C.hom B.hom) pullback.condition.symm

private theorem pairSection_fst (u : SectionPoint C) (s : SectionPoint B) :
    pairSection u s ≫ firstParam C B = u :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

private theorem pairSection_snd (u : SectionPoint C) (s : SectionPoint B) :
    pairSection u s ≫ secondParam C B = s :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

private theorem translateMap_over (G : PointLaw A) (r : T ⟶ A) :
    translateMap G r ≫ A.hom = pullback.snd A.hom T.hom ≫ T.hom := by
  let W := parameterProduct A T
  let _ := G.group W
  let x : W ⟶ A := Over.homMk (pullback.fst _ _) rfl
  let t : W ⟶ T := Over.homMk (pullback.snd _ _) pullback.condition.symm
  exact (Over.w (x + (t ≫ r))).trans pullback.condition

private noncomputable def varyMap (G : PointLaw A) (r : T ⟶ A) (p : T ⟶ B) :
    pullback A.hom T.hom ⟶ pullback A.hom B.hom :=
  pullback.lift (translateMap G r) (pullback.snd A.hom T.hom ≫ p.left)
    (by rw [Category.assoc, Over.w p, translateMap_over])

private theorem graph_varyMap (G : PointLaw A) (r : T ⟶ A) (p : T ⟶ B)
    (w : SectionPoint T) :
    parameterGraph A w ≫ varyMap G r p =
      (translation G (w ≫ r)).hom ≫ parameterGraph A (w ≫ p) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc (translation G (w ≫ r)).hom, parameterGraph_fst,
      Category.comp_id, varyMap, pullback.lift_fst, parameterGraph_translateMap]
  · rw [Category.assoc, Category.assoc (translation G (w ≫ r)).hom, parameterGraph_snd,
      ← Category.assoc (translation G (w ≫ r)).hom, translation_over,
      varyMap, pullback.lift_snd, ← Category.assoc, parameterGraph_snd, Category.assoc]
    rfl

variable {g : ℕ}

private noncomputable def variedFamily (G : PointLaw A)
    (P : Fin g → (pullback A.hom B.hom).IdealSheafData) (r : Fin g → (C ⟶ A)) (i : Fin g) :
    (pullback A.hom (parameterProduct C B).hom).IdealSheafData :=
  (P i).comap (varyMap G (firstParam C B ≫ r i) (secondParam C B))

private theorem variedFamily_fibre (G : PointLaw A)
    (P : Fin g → (pullback A.hom B.hom).IdealSheafData) (r : Fin g → (C ⟶ A))
    (u : SectionPoint C) (s : SectionPoint B) {a : Fin g → SectionPoint A}
    (ha : ∀ i, u ≫ r i = a i) :
    (fun i => (variedFamily G P r i).comap (parameterGraph A (pairSection u s))) =
      translateCuts G (fun i => (P i).comap (parameterGraph A s)) a := by
  funext i
  rw [variedFamily, ← Scheme.IdealSheafData.comap_comp, graph_varyMap,
    ← Category.assoc (pairSection u s), pairSection_fst, pairSection_snd, ha i,
    Scheme.IdealSheafData.comap_comp]
  rfl

end Maps

variable {K : Type u} [Field K] [IsAlgClosed K] {A B : Over (Spec (.of K))}
    [IsProper A.hom] [PreconnectedSpace A.left]
    [LocallyOfFiniteType B.hom] [PreirreducibleSpace B.left] {g : ℕ}

/-- Constancy of moved degrees in a family of stalkwise principal ideals.
Only the two chosen fibres need a moved degree. -/
theorem isMovedDegree_deformation (G : PointLaw A) (s t : SectionPoint B)
    (P : Fin g → (pullback A.hom B.hom).IdealSheafData) (hp : ∀ i, PrincipalStalks (P i))
    {d e : ℕ∞}
    (hs : IsMovedDegree G (fun i => (P i).comap (parameterGraph A s)) d)
    (ht : IsMovedDegree G (fun i => (P i).comap (parameterGraph A t)) e) : d = e := by
  obtain ⟨a, ha, fa, rfl⟩ := hs
  obtain ⟨b, hb, fb, rfl⟩ := ht
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have := preirreducible_of_group G
  obtain ⟨C, hC, hC', u, v, r, hu, hv⟩ := exists_parameter_scheme a b
  let T := parameterProduct C B
  have : LocallyOfFiniteType T.hom := by
    change LocallyOfFiniteType (pullback.fst C.hom B.hom ≫ C.hom)
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  have := parameterProduct_preirreducible C B
  have he := variedFamily_fibre G P r u s hu
  have he' := variedFamily_fibre G P r v t hv
  rw [← he] at ha fa
  rw [← he'] at hb fb
  have h := cut_degree_eq T.hom (Over.w (pairSection u s)) (Over.w (pairSection v t))
    (parameterGraph_square A (pairSection u s)) (parameterGraph_square A (pairSection v t))
    (I := variedFamily G P r) (fun i => (hp i).comap _) ha hb fa fb
  exact (intersectionDegree_congr _ he.symm).trans
    (h.trans (intersectionDegree_congr _ he'))

end MerelFD.Intersection

end
