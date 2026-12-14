import Conjectures.Erdos.MerelFrobeniusDegree.D03
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

-- Intersection.TranslateAssociated
section

/-!
# Avoiding associated points of the previous intersection

The forbidden points are the associated primes on finitely many affine charts.
Prime avoidance gives a regular element of the next ideal on each chart.
This property passes to every stalk, even if the next ideal only becomes
principal on a finer cover.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry RingTheory.Sequence

universe u

section Algebra

variable {R : Type*} [CommRing R]

private theorem exists_regular_of_avoids [IsNoetherianRing R] (I J : Ideal R)
    (h : ∀ p ∈ associatedPrimes R (R ⧸ J), ¬ I ≤ p) :
    ∃ a ∈ I, IsSMulRegular (R ⧸ J) a := by
  by_contra! hbad
  have hsub : (I : Set R) ⊆ ⋃ p ∈ associatedPrimes R (R ⧸ J), (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular R (R ⧸ J)]
    exact fun a ha => hbad a ha
  obtain ⟨p, hp, hle⟩ := (I.subset_union_prime_finite (associatedPrimes.finite R (R ⧸ J))
    (f := id) 0 0 (fun _ hp _ _ => hp.1)).mp hsub
  exact h p hp hle

private theorem regular_generator {I J : Ideal R} {b : R}
    (h : ∃ a ∈ I, IsSMulRegular (R ⧸ J) a) (hb : I = Ideal.span {b}) :
    IsSMulRegular (R ⧸ J) b := by
  obtain ⟨a, ha, hreg⟩ := h
  rw [hb, Ideal.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [mul_comm] at hreg
  exact hreg.of_mul

/-- An element regular modulo the preceding ideal stays regular after flat base change. -/
theorem regular_quotient_baseChange (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    {J : Ideal R} {a : R} (h : IsSMulRegular (R ⧸ J) a) :
    IsSMulRegular (S ⧸ J.map (algebraMap R S)) (algebraMap R S a) := by
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).toLinearEquiv.restrictScalars R
  exact (isSMulRegular_map (algebraMap R S) (algebraMap_smul S a)).mpr
    ((e.isSMulRegular_congr a).mpr (h.lTensor S))

end Algebra

variable {X : Scheme.{u}}

/-- Every principal equation of D on any affine chart is regular modulo J. -/
def RegularAway (J D : X.IdealSheafData) : Prop :=
  ∀ (U : X.affineOpens) (a : Γ(X, U)), D.ideal U = Ideal.span {a} →
    IsSMulRegular (Γ(X, U) ⧸ J.ideal U) a

/-- The stalk of D contains an element regular modulo the stalk of J.
The chart is arbitrary and supplies the two ideals via its germ map. -/
def StalkRegularElement (J D : X.IdealSheafData) : Prop :=
  ∀ (U : X.affineOpens) (x : X) (hx : x ∈ U.1),
    let g := (X.presheaf.germ U.1 x hx).hom
    ∃ a ∈ (D.ideal U).map g,
      IsSMulRegular (X.presheaf.stalk x ⧸ (J.ideal U).map g) a

/-- A stalk generator can be chosen after the avoidance condition has been imposed. -/
theorem StalkRegularElement.generator {J D : X.IdealSheafData} (h : StalkRegularElement J D)
    (U : X.affineOpens) (x : X) (hx : x ∈ U.1) (a : X.presheaf.stalk x)
    (ha : (D.ideal U).map (X.presheaf.germ U.1 x hx).hom = Ideal.span {a}) :
    IsSMulRegular
      (X.presheaf.stalk x ⧸ (J.ideal U).map (X.presheaf.germ U.1 x hx).hom) a :=
  regular_generator (h U x hx) ha

/-- Descent from the stalks to any chart where D is principal. -/
theorem StalkRegularElement.regularAway {J D : X.IdealSheafData} (h : StalkRegularElement J D) :
    RegularAway J D := by
  intro U a ha
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (J.ideal U) a).mpr
  intro b hb
  apply U.2.mem_ideal_iff.mpr
  intro x hx
  let g := (X.presheaf.germ U.1 x hx).hom
  have hg : (D.ideal U).map g = Ideal.span {g a} := by
    rw [ha, Ideal.map_span, Set.image_singleton]
  have hreg := h.generator U x hx (g a) hg
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem ((J.ideal U).map g) (g a)).mp hreg (g b)
  change g a * g b ∈ (J.ideal U).map g
  rw [← map_mul]
  exact Ideal.mem_map_of_mem g hb

/-- Append the next local equation to a previously regular list. -/
theorem RegularAway.append {J D : X.IdealSheafData} (h : RegularAway J D)
    (U : X.affineOpens) (xs : List Γ(X, U)) (a : Γ(X, U))
    (hx : J.ideal U = Ideal.ofList xs) (ha : D.ideal U = Ideal.span {a})
    (hr : IsWeaklyRegular Γ(X, U) xs) :
    IsWeaklyRegular Γ(X, U) (xs ++ [a]) := by
  rw [weaklyRegular_append_iff_quot, isWeaklyRegular_singleton_iff, ← hx]
  exact ⟨hr, h U a ha⟩

private theorem germ_ideal_of_le (J : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (x : X) (hx : x ∈ U.1) :
    (J.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (J.ideal V).map (X.presheaf.germ V.1 x (h hx)).hom := by
  rw [← J.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (fun f : Γ(X, V) ⟶ X.presheaf.stalk x => (J.ideal V).map f.hom)
    (X.presheaf.germ_res (homOfLE (show U.1 ≤ V.1 from h)) x hx)

private theorem germ_ideal_eq (J : X.IdealSheafData) (U V : X.affineOpens)
    (x : X) (hx : x ∈ U.1) (hy : x ∈ V.1) :
    (J.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (J.ideal V).map (X.presheaf.germ V.1 x hy).hom := by
  obtain ⟨W, hW, hxW, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ U.1 ⊓ V.1 from ⟨hx, hy⟩)
  let T : X.affineOpens := ⟨W, hW⟩
  have hTU : T ≤ U := fun _ h => (hsub h).1
  have hTV : T ≤ V := fun _ h => (hsub h).2
  exact (germ_ideal_of_le J hTU x hxW).symm.trans (germ_ideal_of_le J hTV x hxW)

/-- One regular element per chart suffices for all stalks and all later refinements. -/
theorem stalkRegularElement_of_cover {ι : Type*} (U : ι → X.affineOpens)
    (hc : ∀ x : X, ∃ i, x ∈ (U i).1) {J D : X.IdealSheafData}
    (h : ∀ i, ∃ a ∈ D.ideal (U i), IsSMulRegular (Γ(X, U i) ⧸ J.ideal (U i)) a) :
    StalkRegularElement J D := by
  intro V x hx
  obtain ⟨i, hi⟩ := hc x
  obtain ⟨a, ha, hreg⟩ := h i
  let y : (U i).1 := ⟨x, hi⟩
  let _ := X.presheaf.algebra_section_stalk y
  have := (U i).2.isLocalization_stalk y
  have : Module.Flat Γ(X, U i) (X.presheaf.stalk x) :=
    IsLocalization.flat _ ((U i).2.primeIdealOf y).asIdeal.primeCompl
  dsimp only
  rw [germ_ideal_eq D V (U i) x hx hi, germ_ideal_eq J V (U i) x hx hi]
  exact ⟨_, Ideal.mem_map_of_mem _ ha, regular_quotient_baseChange (R := Γ(X, U i)) (X.presheaf.stalk x) (J := J.ideal (U i)) hreg⟩

section Noetherian

variable [IsLocallyNoetherian X]

/-- Bad points on one chart, including embedded associated primes of the preceding cut. -/
theorem exists_finite_associated_chart (J : X.IdealSheafData) (U : X.affineOpens) :
    ∃ P : Set X, P.Finite ∧ ∀ D : X.IdealSheafData, Disjoint P (D.support : Set X) →
      ∃ a ∈ D.ideal U, IsSMulRegular (Γ(X, U) ⧸ J.ideal U) a := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  let A := associatedPrimes Γ(X, U) (Γ(X, U) ⧸ J.ideal U)
  let pts : A → X := fun p => U.2.fromSpec (⟨p.1, p.2.1⟩ : PrimeSpectrum Γ(X, U))
  have : Finite A := (associatedPrimes.finite _ _).to_subtype
  refine ⟨Set.range pts, Set.finite_range _, fun D hd => exists_regular_of_avoids _ _ ?_⟩
  intro p hp hle
  let q : PrimeSpectrum Γ(X, U) := ⟨p, hp.1⟩
  have hq : U.2.fromSpec q ∈ X.zeroLocus (U := U.1) (D.ideal U) ∩ U.1 := by
    rw [← U.2.fromSpec_image_zeroLocus]
    exact ⟨q, hle, rfl⟩
  exact Set.disjoint_left.mp hd (show U.2.fromSpec q ∈ Set.range pts from ⟨⟨p, hp⟩, rfl⟩)
    (D.zeroLocus_inter_subset_supportSet U hq)

/-- On any fixed finite family of charts take the union of the bad sets. -/
theorem exists_finite_associated_charts {ι : Type*} [Finite ι]
    (J : X.IdealSheafData) (U : ι → X.affineOpens) :
    ∃ P : Set X, P.Finite ∧ ∀ D : X.IdealSheafData, Disjoint P (D.support : Set X) →
      ∀ i, ∃ a ∈ D.ideal (U i), IsSMulRegular (Γ(X, U i) ⧸ J.ideal (U i)) a := by
  choose P hf h using fun i => exists_finite_associated_chart J (U i)
  refine ⟨⋃ i, P i, Set.finite_iUnion hf, fun D hd i => h i D ?_⟩
  exact hd.mono_left (Set.subset_iUnion P i)

/-- A single finite obstruction set controls every stalk, without assuming
a simultaneous principal trivialization of the new ideal. -/
theorem exists_finite_associated_stalk [CompactSpace X] (J : X.IdealSheafData) :
    ∃ P : Set X, P.Finite ∧ ∀ D : X.IdealSheafData, Disjoint P (D.support : Set X) →
      StalkRegularElement J D := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.isOpen) (by
      intro x _
      obtain ⟨U, hU, hx, _⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩)
  obtain ⟨P, hP, h⟩ := exists_finite_associated_charts J (fun U : s => U.val)
  refine ⟨P, hP, fun D hd => stalkRegularElement_of_cover (fun U : s => U.val) ?_ (h D hd)⟩
  intro x
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨U, hU⟩, hx⟩

/-- Every local principal equation on every affine open is regular after avoidance. -/
theorem exists_finite_associated_avoidance [CompactSpace X] (J : X.IdealSheafData) :
    ∃ P : Set X, P.Finite ∧ ∀ D : X.IdealSheafData, Disjoint P (D.support : Set X) →
      RegularAway J D := by
  obtain ⟨P, hP, h⟩ := exists_finite_associated_stalk J
  exact ⟨P, hP, fun D hd => (h D hd).regularAway⟩

end Noetherian

end MerelFD.Intersection

end

-- Intersection.TranslateFibreKernel
section

/-!
# Stalk ideals of a pulled-back closed subscheme

The ideal of the inverse image of a closed subscheme is generated by the
image of its stalk ideal. For a rational point this is the extension of the
maximal ideal. The argument tests the pullback on spectra of local rings.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

variable {X Y Z B : Scheme.{u}} {R : CommRingCat.{u}}

private theorem factorThroughClosed (b : Z ⟶ B) [IsClosedImmersion b] (z : Z)
    {w : B} (e : w = b z) (t : B.presheaf.stalk w ⟶ R)
    (h : RingHom.ker ((B.presheaf.stalkCongr (.of_eq e)).hom ≫ b.stalkMap z).hom ≤
      RingHom.ker t.hom) :
    ∃ l : Spec R ⟶ Z, l ≫ b = Spec.map t ≫ B.fromSpecStalk w := by
  subst w
  have hk : RingHom.ker (b.stalkMap z).hom ≤ RingHom.ker t.hom := by simpa using h
  have hs : Function.Surjective (b.stalkMap z).hom := b.stalkMap_surjective z
  let g : Z.presheaf.stalk z ⟶ R :=
    CommRingCat.ofHom ((b.stalkMap z).hom.liftOfSurjective hs ⟨t.hom, hk⟩)
  have hg : b.stalkMap z ≫ g = t := CommRingCat.hom_ext
    ((b.stalkMap z).hom.liftOfSurjective_comp hs ⟨t.hom, hk⟩)
  refine ⟨Spec.map g ≫ Z.fromSpecStalk z, ?_⟩
  rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, hg]

private theorem localMapInjective [IsLocalRing R] {y : Y}
    (v w : Y.presheaf.stalk y ⟶ R) [IsLocalHom v.hom] [IsLocalHom w.hom]
    (h : Spec.map v ≫ Y.fromSpecStalk y = Spec.map w ≫ Y.fromSpecStalk y) : v = w := by
  let e := SpecToEquivOfLocalRing Y R
  have he : (⟨y, v, inferInstance⟩ :
      Σ z : Y, { t : Y.presheaf.stalk z ⟶ R // IsLocalHom t.hom }) =
      ⟨y, w, inferInstance⟩ := e.symm.injective h
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2)

private theorem localMapAt [IsLocalRing R] (l : Spec R ⟶ X)
    (x : X) (hx : l (closedPoint R) = x) :
    ∃ t : X.presheaf.stalk x ⟶ R, IsLocalHom t.hom ∧ Spec.map t ≫ X.fromSpecStalk x = l := by
  subst x
  exact ⟨Scheme.stalkClosedPointTo l, inferInstance, Scheme.Spec_stalkClosedPointTo_fromSpecStalk l⟩

private theorem ker_le_of_factor [IsLocalRing R] (i : X ⟶ Y) [IsClosedImmersion i]
    (x : X) (v : Y.presheaf.stalk (i x) ⟶ R) [IsLocalHom v.hom] (l : Spec R ⟶ X)
    (hl : l ≫ i = Spec.map v ≫ Y.fromSpecStalk (i x)) :
    RingHom.ker (i.stalkMap x).hom ≤ RingHom.ker v.hom := by
  have hx : l (closedPoint R) = x := by
    apply i.isClosedEmbedding.injective
    change (l ≫ i) (closedPoint R) = i x
    rw [hl]
    change Y.fromSpecStalk (i x) (Spec.map v (closedPoint R)) = i x
    erw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  obtain ⟨t, ht, he⟩ := localMapAt l x hx
  have : IsLocalHom (i.stalkMap x ≫ t).hom := by
    rw [CommRingCat.hom_comp]
    infer_instance
  have htv : i.stalkMap x ≫ t = v := by
    apply localMapInjective
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, he, hl]
  rw [← htv, CommRingCat.hom_comp]
  intro a ha
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]

private theorem ker_le_quotient (i : X ⟶ Y) [IsClosedImmersion i] (x : X)
    (J : Ideal (Y.presheaf.stalk (i x))) (hle : J ≤ RingHom.ker (i.stalkMap x).hom)
    (fac : ∀ (S : CommRingCat.{u}) (v : Y.presheaf.stalk (i x) ⟶ S), RingHom.ker v.hom = J →
      ∃ l : Spec S ⟶ X, l ≫ i = Spec.map v ≫ Y.fromSpecStalk (i x)) :
    RingHom.ker (i.stalkMap x).hom ≤ J := by
  have hne : J ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top _) hle
  have : Nontrivial (Y.presheaf.stalk (i x) ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  let S := CommRingCat.of (Y.presheaf.stalk (i x) ⧸ J)
  let v : Y.presheaf.stalk (i x) ⟶ S := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hs : Function.Surjective v.hom := Ideal.Quotient.mk_surjective
  have : IsLocalRing S := IsLocalRing.of_surjective' v.hom hs
  have : IsLocalHom v.hom := IsLocalHom.of_surjective _ hs
  have he : RingHom.ker v.hom = J := by
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨l, hl⟩ := fac S v he
  exact le_trans (ker_le_of_factor i x v l hl) he.le

/-- For a pullback of a closed immersion, the kernel on stalks is generated
by the original kernel. The stalk isomorphism transports the common base point
along the equality supplied by the pullback square. -/
theorem ker_stalkMap_of_isPullback {i : X ⟶ Y} {q : X ⟶ Z} {f : Y ⟶ B} {b : Z ⟶ B}
    [IsClosedImmersion b] (h : IsPullback i q f b) (x : X) :
    RingHom.ker (i.stalkMap x).hom =
      (RingHom.ker ((B.presheaf.stalkCongr (.of_eq (show f (i x) = b (q x) from by
        rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]))).hom ≫
          b.stalkMap (q x)).hom).map (f.stalkMap (i x)).hom := by
  have : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  have e : f (i x) = b (q x) := by rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  let t := (B.presheaf.stalkCongr (.of_eq e)).hom ≫ b.stalkMap (q x)
  let J := (RingHom.ker t.hom).map (f.stalkMap (i x)).hom
  have hw : f.stalkMap (i x) ≫ i.stalkMap x = t ≫ q.stalkMap x := by
    have he := Scheme.Hom.stalkMap_congr_hom _ _ h.w x
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at he
    unfold t
    rw [Category.assoc]
    exact he
  have hle : J ≤ RingHom.ker (i.stalkMap x).hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change (f.stalkMap (i x) ≫ i.stalkMap x).hom a = 0
    rw [hw, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]
  refine le_antisymm (ker_le_quotient i x J hle ?_) hle
  intro S v hv
  have hk : RingHom.ker t.hom ≤ Ideal.comap (f.stalkMap (i x)).hom (RingHom.ker v.hom) :=
    Ideal.map_le_iff_le_comap.mp (show J ≤ RingHom.ker v.hom from hv.ge)
  obtain ⟨l, hl⟩ := factorThroughClosed b (q x) e (f.stalkMap (i x) ≫ v) hk
  have he : (Spec.map v ≫ Y.fromSpecStalk (i x)) ≫ f = l ≫ b := by
    rw [hl, Spec.map_comp, Category.assoc, Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨h.lift _ _ he, h.lift_fst _ _ he⟩

variable {K : Type u} [Field K]

private theorem ker_to_field {A : CommRingCat.{u}} [IsLocalRing A]
    (t : A ⟶ R) (ht : Function.Surjective t) (e : R ≅ CommRingCat.of K) :
    RingHom.ker t.hom = maximalIdeal A := by
  have h : Function.Bijective e.hom.hom := ConcreteCategory.bijective_of_isIso e.hom
  rw [← RingHom.ker_comp_of_injective t.hom h.injective]
  exact ker_eq_maximalIdeal (K := K) _ (h.surjective.comp ht)

/-- The stalk ideal of the fibre over a rational point is the extension
of the maximal ideal of the local ring at the parameter. -/
theorem ker_stalkMap_fibre {i : X ⟶ Y} {q : X ⟶ Spec (.of K)} {f : Y ⟶ B}
    {b : Spec (.of K) ⟶ B} (p : B ⟶ Spec (.of K)) (hb : b ≫ p = 𝟙 _)
    (h : IsPullback i q f b) (x : X) :
    RingHom.ker (i.stalkMap x).hom =
      (maximalIdeal (B.presheaf.stalk (f (i x)))).map (f.stalkMap (i x)).hom := by
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : IsClosedImmersion b := isClosedImmersion_of_comp_eq_id p b hb
  rw [ker_stalkMap_of_isPullback h x]
  have e : f (i x) = b (q x) := by rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  let u := B.presheaf.stalkCongr (.of_eq e)
  let v := (Spec (.of K)).presheaf.stalkCongr
    (.of_eq (Subsingleton.elim (q x) (closedPoint K))) ≪≫ stalkClosedPointIso (.of K)
  have ht : Function.Surjective (u.hom ≫ b.stalkMap (q x)) :=
    (b.stalkMap_surjective _).comp (ConcreteCategory.bijective_of_isIso u.hom).surjective
  exact congrArg (Ideal.map (f.stalkMap (i x)).hom) (ker_to_field _ ht v)

end MerelFD.Intersection

end

-- Intersection.TranslateStalk
section

/-!
# Stalk ideals of scheme-theoretic intersections

The germ ideal on any affine neighbourhood computes the same ideal.
For a closed immersion it is the kernel of the stalk map.
-/

namespace MerelFD.Intersection

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

private theorem exists_chart (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from Set.mem_univ x)
  exact ⟨⟨U, hU⟩, hx⟩

/-- Extend the ideal of sections on a chart to the local ring at the point. -/
noncomputable def stalkIdeal (J : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  (J.ideal (exists_chart x).choose).map (X.presheaf.germ _ x (exists_chart x).choose_spec).hom

private theorem stalk_germ_ideal_of_le (J : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (x : X) (hx : x ∈ U.1) :
    (J.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (J.ideal V).map (X.presheaf.germ V.1 x (h hx)).hom := by
  rw [← J.map_ideal h, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (fun f : Γ(X, V) ⟶ X.presheaf.stalk x => (J.ideal V).map f.hom)
    (X.presheaf.germ_res (homOfLE (show U.1 ≤ V.1 from h)) x hx)

private theorem stalk_germ_ideal_eq (J : X.IdealSheafData) (U V : X.affineOpens)
    (x : X) (hx : x ∈ U.1) (hy : x ∈ V.1) :
    (J.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (J.ideal V).map (X.presheaf.germ V.1 x hy).hom := by
  obtain ⟨W, hW, hxW, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ U.1 ⊓ V.1 from ⟨hx, hy⟩)
  let T : X.affineOpens := ⟨W, hW⟩
  have hTU : T ≤ U := fun _ h => (hsub h).1
  have hTV : T ≤ V := fun _ h => (hsub h).2
  exact (stalk_germ_ideal_of_le J hTU x hxW).symm.trans (stalk_germ_ideal_of_le J hTV x hxW)

/-- Every affine neighbourhood computes the stalk ideal. -/
theorem stalkIdeal_eq_map (J : X.IdealSheafData) (U : X.affineOpens)
    (x : X) (hx : x ∈ U.1) :
    stalkIdeal J x = (J.ideal U).map (X.presheaf.germ U.1 x hx).hom :=
  stalk_germ_ideal_eq J _ U x (exists_chart x).choose_spec hx

theorem stalkIdeal_iSup {ι : Type*} (I : ι → X.IdealSheafData) (x : X) :
    stalkIdeal (iSup I) x = ⨆ i, stalkIdeal (I i) x := by
  simp only [stalkIdeal, Scheme.IdealSheafData.ideal_iSup, iSup_apply, Ideal.map_iSup]

theorem stalkIdeal_sup (I J : X.IdealSheafData) (x : X) :
    stalkIdeal (I ⊔ J) x = stalkIdeal I x ⊔ stalkIdeal J x := by
  simp only [stalkIdeal, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup]

theorem stalkIdeal_bot (x : X) : stalkIdeal ⊥ x = ⊥ := by
  simp [stalkIdeal]

theorem StalkRegularElement.stalkIdeal_generator {J D : X.IdealSheafData}
    (h : StalkRegularElement J D) (x : X) (a : X.presheaf.stalk x)
    (ha : stalkIdeal D x = Ideal.span {a}) :
    IsSMulRegular (X.presheaf.stalk x ⧸ stalkIdeal J x) a :=
  h.generator _ x (exists_chart x).choose_spec a ha

/-- Outside the support some local section of the ideal has invertible germ. -/
theorem stalkIdeal_eq_top_of_notMem_support (J : X.IdealSheafData) (x : X)
    (hx : x ∉ J.support) : stalkIdeal J x = ⊤ := by
  obtain ⟨U, hU⟩ := exists_chart x
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff] at hx
  push Not at hx
  obtain ⟨s, hs, hsx⟩ := hx
  rw [stalkIdeal_eq_map J U x hU]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs)
    ((X.mem_basicOpen s x hU).mp hsx)

/-- The kernel on a stalk is the extension of the kernel sheaf for a closed immersion.
For the reverse inclusion shrink a representative until its pullback vanishes. -/
theorem stalkIdeal_ker (f : Y ⟶ X) [IsClosedImmersion f] (z : Y) :
    stalkIdeal f.ker (f z) = RingHom.ker (f.stalkMap z).hom := by
  apply le_antisymm
  · obtain ⟨U, hU⟩ := exists_chart (f z)
    rw [stalkIdeal_eq_map f.ker U _ hU, f.ker_apply]
    refine Ideal.map_le_iff_le_comap.mpr fun s hs => ?_
    change f.app U s = 0 at hs
    change f.stalkMap z (X.presheaf.germ U.1 (f z) hU s) = 0
    rw [f.germ_stalkMap_apply, hs, map_zero]
  · intro a ha
    obtain ⟨U, hU, s, rfl⟩ := X.presheaf.exists_germ_eq a
    change f.stalkMap z (X.presheaf.germ U (f z) hU s) = 0 at ha
    rw [f.germ_stalkMap_apply] at ha
    obtain ⟨V, i, hz, hv⟩ := Y.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
      (f ⁻¹ᵁ U) (f.app U s) ⟨z, hU⟩ ha
    obtain ⟨W, hW, e⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
    have hzW : f z ∈ W := show z ∈ f ⁻¹' W by rw [e]; exact hz
    obtain ⟨T, hT, hzT, hsub⟩ := exists_isAffineOpen_mem_and_subset
      (show f z ∈ U ⊓ (⟨W, hW⟩ : X.Opens) from ⟨hU, hzW⟩)
    have hTU : T ≤ U := fun _ h => (hsub h).1
    have hTV : f ⁻¹ᵁ T ≤ V := by
      intro w hw
      rw [← SetLike.mem_coe, ← e]
      exact (hsub hw).2
    rw [stalkIdeal_eq_map f.ker ⟨T, hT⟩ _ hzT, f.ker_apply,
      ← X.presheaf.germ_res_apply (homOfLE hTU) (f z) hzT s]
    apply Ideal.mem_map_of_mem
    change (X.presheaf.map (homOfLE hTU).op ≫ f.app T) s = 0
    rw [f.naturality]
    change (Y.presheaf.map (i.op ≫ (homOfLE hTV).op)) (f.app U s) = 0
    rw [Functor.map_comp, CommRingCat.comp_apply, hv, map_zero]

/-- The local ring of a closed subscheme has exactly the expected defining ideal. -/
theorem stalkIdeal_eq_ker (J : X.IdealSheafData) (z : J.subscheme) :
    stalkIdeal J (J.subschemeι z) = RingHom.ker (J.subschemeι.stalkMap z).hom := by
  simpa only [J.ker_subschemeι] using stalkIdeal_ker J.subschemeι z

theorem stalkIdeal_eq_top_iff_notMem_support (J : X.IdealSheafData) (x : X) :
    stalkIdeal J x = ⊤ ↔ x ∉ J.support := by
  refine ⟨fun h hx => ?_, stalkIdeal_eq_top_of_notMem_support J x⟩
  obtain ⟨z, rfl⟩ := (Set.ext_iff.mp J.range_subschemeι x).mpr hx
  rw [stalkIdeal_eq_ker] at h
  exact RingHom.ker_ne_top _ h

private theorem stalkIdeal_eq_ker_of_eq (J : X.IdealSheafData) (z : J.subscheme)
    {x : X} (hx : x = J.subschemeι z) :
    stalkIdeal J x =
      RingHom.ker ((X.presheaf.stalkCongr (.of_eq hx)).hom ≫ J.subschemeι.stalkMap z).hom := by
  subst x
  rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp, stalkIdeal_eq_ker]

open CategoryTheory.Limits

/-- Formation of the stalk ideal commutes with arbitrary inverse images. -/
theorem stalkIdeal_comap (J : X.IdealSheafData) (f : Y ⟶ X) (y : Y) :
    stalkIdeal (J.comap f) y = (stalkIdeal J (f y)).map (f.stalkMap y).hom := by
  by_cases hy : f y ∈ J.support
  · have hy' : y ∈ Set.range (pullback.fst f J.subschemeι) := by
      rw [Scheme.Pullback.range_fst, J.range_subschemeι]
      exact hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : f (pullback.fst f J.subschemeι z) = J.subschemeι (pullback.snd f J.subschemeι z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [Scheme.IdealSheafData.comap, stalkIdeal_ker, stalkIdeal_eq_ker_of_eq J _ hz]
    exact ker_stalkMap_of_isPullback (IsPullback.of_hasPullback f J.subschemeι) z
  · have hy' : y ∉ (J.comap f).support := by
      rw [J.support_comap]
      exact hy
    rw [stalkIdeal_eq_top_of_notMem_support _ _ hy', stalkIdeal_eq_top_of_notMem_support _ _ hy,
      Ideal.map_top]

end MerelFD.Intersection

end
