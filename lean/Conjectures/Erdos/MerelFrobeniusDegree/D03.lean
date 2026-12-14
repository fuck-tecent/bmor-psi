import Conjectures.Erdos.MerelFrobeniusDegree.D02
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

-- Intersection.FiniteIntersection
section

/-!
# Finite scheme-theoretic intersections and their projection formula

Intersect closed subschemes by adding their defining ideals. All multiplicities
are retained. Only after restricting the cover to a finite intersection do
we use freeness over a semilocal algebra.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

/-- A finite flat module of constant rank over a finite K-algebra has the
corresponding K-dimension. Disconnected and non-reduced bases are allowed. -/
theorem finrank_finite_flat (K A B : Type u) [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Module.Finite A B] [Module.Flat A B] (d : ℕ)
    (h : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) B p = d) :
    Module.finrank K B = d * Module.finrank K A := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have hdim (P : MaximalSpectrum A) :
      Module.finrank (A ⧸ P.1) ((A ⧸ P.1) ⊗[A] B) = d := by
    let E := A ⧸ P.1
    let _ : Field E := Ideal.Quotient.field P.1
    let q : PrimeSpectrum E := ⟨⊥, inferInstance⟩
    have hq := h (q.comap (algebraMap A E))
    rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free] at hq
    exact hq
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq A B d hdim
  rw [(b.equivFun.restrictScalars K).finrank_eq]
  simp [Module.finrank_pi_fintype]

/-- Algebraic projection formula, with the weighted lengths of D0. -/
theorem cycleDegree_finite_flat (K A B : Type u) [Field K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Module.Finite A B] [Module.Finite K B] [Module.Flat A B] (d : ℕ)
    (h : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) B p = d) :
    cycleDegree K B = (d : ℕ∞) * cycleDegree K A := by
  rw [cycleDegree_eq_finrank, cycleDegree_eq_finrank, finrank_finite_flat K A B d h, Nat.cast_mul]

variable {K : Type u} [Field K] {X Y Z W : Scheme.{u}}

/-- Degree of a finite K-scheme. Use its rank over the unique point of Spec K.
See `finiteDegree_eq_cycleDegree` for the weighted closed point description. -/
noncomputable def finiteDegree (p : X ⟶ Spec (.of K)) [IsFinite p] : ℕ∞ :=
  p.finrank (IsLocalRing.closedPoint K)

/-- In every affine presentation this is the sum of lengths times residue degrees. -/
theorem finiteDegree_eq_cycleDegree (p : X ⟶ Spec (.of K)) [IsFinite p]
    (A : Type u) [CommRing A] [Algebra K A] [Module.Finite K A]
    (i : Spec (.of A) ⟶ X) [IsIso i]
    (h : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    finiteDegree p = cycleDegree K A := by
  unfold finiteDegree
  rw [← Scheme.Hom.finrank_comp_left_of_isIso i p, h, Scheme.Hom.finrank_SpecMap_algebraMap,
    Module.rankAtStalk_eq_finrank_of_free, cycleDegree_eq_finrank]
  rfl

/-- Restrict the finite flat morphism to a finite base. The degree on the
left counts the entire scheme, including nilpotent contributions. -/
theorem finiteDegree_comp (p : X ⟶ Spec (.of K)) [IsFinite p]
    (f : Y ⟶ X) [IsFinite f] [Flat f] (d : ℕ) (hd : ∀ x : X, f.finrank x = d) :
    finiteDegree (f ≫ p) = (d : ℕ∞) * finiteDegree p := by
  have : IsAffine X := isAffine_of_isAffineHom p
  have : IsAffine Y := isAffine_of_isAffineHom f
  let a := Spec.preimage (X.isoSpec.inv ≫ p)
  let b := f.appTop
  have ha : Spec.map a = X.isoSpec.inv ≫ p := Spec.map_preimage _
  have hb : Spec.map b ≫ X.isoSpec.inv = Y.isoSpec.inv ≫ f :=
    Scheme.isoSpec_inv_naturality f
  have hc : Spec.map (a ≫ b) = Y.isoSpec.inv ≫ f ≫ p := by
    rw [Spec.map_comp, ha, ← Category.assoc, hb, Category.assoc]
  let _ : Algebra K Γ(X, ⊤) := a.hom.toAlgebra
  let _ : Algebra Γ(X, ⊤) Γ(Y, ⊤) := b.hom.toAlgebra
  let _ : Algebra K Γ(Y, ⊤) := (a ≫ b).hom.toAlgebra
  have : IsScalarTower K Γ(X, ⊤) Γ(Y, ⊤) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite K Γ(X, ⊤) := (IsFinite.SpecMap_iff a).mp (by rw [ha]; infer_instance)
  have : Module.Finite Γ(X, ⊤) Γ(Y, ⊤) := f.finite_appTop
  have : Module.Flat Γ(X, ⊤) Γ(Y, ⊤) := f.flat_appTop
  have : Module.Finite K Γ(Y, ⊤) := Module.Finite.trans Γ(X, ⊤) Γ(Y, ⊤)
  rw [finiteDegree_eq_cycleDegree p Γ(X, ⊤) X.isoSpec.inv ha.symm,
    finiteDegree_eq_cycleDegree (f ≫ p) Γ(Y, ⊤) Y.isoSpec.inv hc.symm]
  refine cycleDegree_finite_flat K Γ(X, ⊤) Γ(Y, ⊤) d fun z => ?_
  have hsq : IsPullback Y.isoSpec.inv (Spec.map b) f X.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨hb.symm⟩
  have hr := Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq z
  rw [Scheme.Hom.finrank_SpecMap_eq_finrank f.finite_appTop f.flat_appTop, hd] at hr
  exact hr

variable {ι : Type*}

/-- Simultaneous vanishing is defined using the sum of the ideal sheaves.
Passing to supports turns that sum into set-theoretic intersection. -/
theorem cut_support (I : ι → X.IdealSheafData) :
    ((iSup I).support : Set X) = ⋂ j, ((I j).support : Set X) := by
  rw [Scheme.IdealSheafData.support_iSup, TopologicalSpace.Closeds.coe_iInf]

/-- Properness and finite support make the entire closed subscheme finite,
including its nilpotents. -/
theorem isFinite_intersection (p : X ⟶ Z) [IsProper p] (I : ι → X.IdealSheafData)
    (h : (⋂ j, ((I j).support : Set X)).Finite) :
    IsFinite ((iSup I).subschemeι ≫ p) := by
  rw [← cut_support] at h
  have : Finite (iSup I).subscheme := h.to_subtype
  have : LocallyQuasiFinite ((iSup I).subschemeι ≫ p) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ (fun _ => Set.toFinite _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- No flatness is needed to commute a scheme-theoretic intersection with pullback. -/
theorem comap_intersection (f : Y ⟶ X) (I : ι → X.IdealSheafData) :
    (iSup I).comap f = ⨆ j, (I j).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup

/-- The comparison square for the intersection is cartesian. -/
theorem intersection_pullback (f : Y ⟶ X) (I : ι → X.IdealSheafData) :
    ∃ g : (⨆ j, (I j).comap f).subscheme ⟶ (iSup I).subscheme,
      IsPullback (⨆ j, (I j).comap f).subschemeι g f (iSup I).subschemeι := by
  let J := iSup I
  let L := ⨆ j, (I j).comap f
  have h : J ≤ L.map f :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (comap_intersection f I).le
  refine ⟨L.subschemeMap J f h, isPullback_of_isClosedImmersion _ _ _ _
    (L.subschemeMap_subschemeι J f h).symm ?_⟩
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
  exact comap_intersection f I

/-- A finite map preserves the finite-support condition on pullback. -/
theorem finite_support_comap (f : Y ⟶ X) [IsFinite f] (I : ι → X.IdealSheafData)
    (h : (⋂ j, ((I j).support : Set X)).Finite) :
    (⋂ j, (((I j).comap f).support : Set Y)).Finite := by
  rw [← cut_support (fun j => (I j).comap f), ← comap_intersection,
    Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, cut_support]
  exact f.finite_preimage h

/-- Degree of the intersection, defined only when the common support is finite. -/
noncomputable def intersectionDegree (p : X ⟶ Spec (.of K)) [IsProper p]
    (I : ι → X.IdealSheafData) (h : (⋂ j, ((I j).support : Set X)).Finite) : ℕ∞ :=
  let _ := isFinite_intersection p I h
  finiteDegree ((iSup I).subschemeι ≫ p)

/-- Projection formula for a finite scheme-theoretic intersection. The rank
is only required to be constant on the common support. -/
theorem intersectionDegree_pullback (p : X ⟶ Spec (.of K)) [IsProper p]
    (f : Y ⟶ X) [IsFinite f] [Flat f] (I : ι → X.IdealSheafData)
    (h : (⋂ j, ((I j).support : Set X)).Finite) (d : ℕ)
    (hd : ∀ x : X, x ∈ (iSup I).support → f.finrank x = d) :
    intersectionDegree (f ≫ p) (fun j => (I j).comap f) (finite_support_comap f I h) =
      (d : ℕ∞) * intersectionDegree p I h := by
  obtain ⟨g, hg⟩ := intersection_pullback f I
  have : IsFinite g := by rw [← hg.isoPullback_hom_snd]; infer_instance
  have : Flat g := by rw [← hg.isoPullback_hom_snd]; infer_instance
  have := isFinite_intersection p I h
  have hr (z : (iSup I).subscheme) : g.finrank z = d := by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hg]
    exact hd _ z.property
  have he := finiteDegree_comp ((iSup I).subschemeι ≫ p) g d hr
  unfold finiteDegree at he
  rw [← Category.assoc, ← hg.w, Category.assoc] at he
  exact he

/-- On a connected target one may use the rank at any reference point. -/
theorem intersectionDegree_pullback_connected (p : X ⟶ Spec (.of K)) [IsProper p]
    [PreconnectedSpace X] (f : Y ⟶ X) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (I : ι → X.IdealSheafData) (h : (⋂ j, ((I j).support : Set X)).Finite) (x : X) :
    intersectionDegree (f ≫ p) (fun j => (I j).comap f) (finite_support_comap f I h) =
      (f.finrank x : ℕ∞) * intersectionDegree p I h :=
  intersectionDegree_pullback p f I h _ fun y _ =>
    f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y x

section Equations

variable {n : ℕ}

/-- A simultaneous cut on an affine chart is given by the list of local equations. -/
theorem ideal_intersection_eq_ofList (U : X.affineOpens) (I : Fin n → X.IdealSheafData)
    (a : Fin n → Γ(X, U)) (ha : ∀ j, (I j).ideal U = Ideal.span {a j}) :
    (iSup I).ideal U = Ideal.ofList (List.ofFn a) := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rw [ha, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (le_iSup (fun i => (I i).ideal U) j) (by rw [ha]; exact Ideal.mem_span_singleton_self _)

/-- The actual structure ring of the closed subscheme on this chart is the
successive-cut quotient. -/
noncomputable def intersectionSectionsIso (U : X.affineOpens) (I : Fin n → X.IdealSheafData)
    (a : Fin n → Γ(X, U)) (ha : ∀ j, (I j).ideal U = Ideal.span {a j}) :
    Γ((iSup I).subscheme, (iSup I).subschemeι ⁻¹ᵁ U) ≅
      CommRingCat.of (Γ(X, U) ⧸ Ideal.ofList (List.ofFn a)) := by
  rw [← ideal_intersection_eq_ofList U I a ha]
  exact (iSup I).subschemeObjIso U

/-- Local additivity for the last Cartier equation on the scheme chart.
Only the second factor needs to be regular modulo the preceding equations. -/
theorem localLength_intersection_mul (U : X.affineOpens) (I : Fin n → X.IdealSheafData)
    (a : Fin n → Γ(X, U)) (ha : ∀ j, (I j).ideal U = Ideal.span {a j})
    (D E F : X.IdealSheafData) (x y : Γ(X, U))
    (hx : D.ideal U = Ideal.span {x}) (hy : E.ideal U = Ideal.span {y})
    (hxy : F.ideal U = Ideal.span {x * y})
    (q : Ideal Γ(X, U)) [q.IsPrime]
    (hreg : RingTheory.Sequence.IsWeaklyRegular Γ(X, U) (List.ofFn a ++ [y])) :
    localLength ((iSup I ⊔ F).ideal U) q =
      localLength ((iSup I ⊔ D).ideal U) q + localLength ((iSup I ⊔ E).ideal U) q := by
  have h := localLength_cut_mul q (List.ofFn a) x y hreg
  rw [Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_append,
    Ideal.ofList_singleton, Ideal.ofList_append, Ideal.ofList_singleton] at h
  change localLength ((iSup I).ideal U ⊔ F.ideal U) q =
    localLength ((iSup I).ideal U ⊔ D.ideal U) q + localLength ((iSup I).ideal U ⊔ E.ideal U) q
  rw [ideal_intersection_eq_ofList U I a ha, hx, hy, hxy]
  exact h

end Equations

section Families

variable {B : Scheme.{u}}

/-- A single good endpoint of a proper family has an open neighbourhood on
which the total intersection is finite over the parameter scheme. -/
theorem exists_finite_intersection_neighbourhood (p : X ⟶ B) [IsProper p]
    (I : ι → X.IdealSheafData) (b : B)
    (h : ((⋂ j, ((I j).support : Set X)) ∩ (p ⁻¹' {b})).Finite) :
    ∃ U : B.Opens, b ∈ U ∧ IsFinite (((iSup I).subschemeι ≫ p) ∣_ U) := by
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton
  rw [← cut_support] at h
  apply (h.preimage (f := (iSup I).subschemeι)
    (iSup I).subschemeι.isClosedEmbedding.injective.injOn).subset
  intro z hz
  exact ⟨z.property, hz⟩

/-- The restricted equations on the fibre cut out the fibre of the
intersection in the ambient family. -/
theorem fibre_intersection_pullback (p : X ⟶ B) (I : ι → X.IdealSheafData)
    {i : Y ⟶ X} {q : Y ⟶ Z} {t : Z ⟶ B} (sq : IsPullback i q p t) :
    ∃ j : (⨆ a, (I a).comap i).subscheme ⟶ (iSup I).subscheme,
      IsPullback j ((⨆ a, (I a).comap i).subschemeι ≫ q)
        ((iSup I).subschemeι ≫ p) t := by
  obtain ⟨j, hj⟩ := intersection_pullback i I
  exact ⟨j, hj.flip.paste_vert sq⟩

/-- Finiteness of the total cut over the base implies finite support in
every field-valued fibre. -/
theorem finite_support_fibre (p : X ⟶ B) (I : ι → X.IdealSheafData)
    [IsFinite ((iSup I).subschemeι ≫ p)] {i : Y ⟶ X} {q : Y ⟶ Spec (.of K)}
    {t : Spec (.of K) ⟶ B} (sq : IsPullback i q p t) :
    (⋂ a, (((I a).comap i).support : Set Y)).Finite := by
  obtain ⟨j, hj⟩ := fibre_intersection_pullback p I sq
  let L := ⨆ a, (I a).comap i
  have : IsFinite (L.subschemeι ≫ q) := by
    rw [← hj.isoPullback_hom_snd]
    infer_instance
  rw [← cut_support (fun a => (I a).comap i)]
  have hf : (Set.univ : Set L.subscheme).Finite := by
    simpa only [Set.preimage_univ] using (L.subschemeι ≫ q).finite_preimage Set.finite_univ
  have h := hf.image L.subschemeι
  rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι] at h
  exact h

/-- Identify the degree of the intersection on the fibre with the rank of
the total cut at the chosen parameter. -/
theorem intersectionDegree_fibre (p : X ⟶ B) (I : ι → X.IdealSheafData)
    [IsFinite ((iSup I).subschemeι ≫ p)] [Flat ((iSup I).subschemeι ≫ p)]
    {i : Y ⟶ X} {q : Y ⟶ Spec (.of K)} [IsProper q]
    {t : Spec (.of K) ⟶ B} (sq : IsPullback i q p t) :
    intersectionDegree q (fun a => (I a).comap i) (finite_support_fibre p I sq) =
      (((iSup I).subschemeι ≫ p).finrank (t (IsLocalRing.closedPoint K)) : ℕ∞) := by
  obtain ⟨j, hj⟩ := fibre_intersection_pullback p I sq
  exact congrArg (Nat.cast : ℕ → ℕ∞)
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hj (IsLocalRing.closedPoint K))

/-- Compare actual intersections on two fibres using regular presentations
of the total cut. Flatness of the intersection is obtained from D4. -/
theorem intersectionDegree_eq_of_regular_family [IsLocallyNoetherian B]
    [PreconnectedSpace B] (p : X ⟶ B) (I : ι → X.IdealSheafData)
    [IsFinite ((iSup I).subschemeι ≫ p)]
    (hr : ∀ z, HasRegularPresentation (((iSup I).subschemeι ≫ p).stalkMap z).hom)
    {L : Type u} [Field L] {i : Y ⟶ X} {k : W ⟶ X}
    {q : Y ⟶ Spec (.of K)} {r : W ⟶ Spec (.of L)} [IsProper q] [IsProper r]
    {s : Spec (.of K) ⟶ B} {t : Spec (.of L) ⟶ B}
    (hs : IsPullback i q p s) (ht : IsPullback k r p t) :
    intersectionDegree q (fun a => (I a).comap i) (finite_support_fibre p I hs) =
      intersectionDegree r (fun a => (I a).comap k) (finite_support_fibre p I ht) := by
  have := flat_family_of_stalk_presentations _ hr
  rw [intersectionDegree_fibre p I hs, intersectionDegree_fibre p I ht]
  exact congrArg (Nat.cast : ℕ → ℕ∞)
    (((iSup I).subschemeι ≫ p).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _)

end Families

/-- Compute the intersection degree in any affine closed model cut out by
the same ideal sheaf, as a weighted sum of local lengths. -/
theorem intersectionDegree_eq_cycleDegree (p : X ⟶ Spec (.of K)) [IsProper p]
    (I : ι → X.IdealSheafData) (h : (⋂ j, ((I j).support : Set X)).Finite)
    (A : Type u) [CommRing A] [Algebra K A] [Module.Finite K A]
    (i : Spec (.of A) ⟶ X) [IsClosedImmersion i] (hi : i.ker = iSup I)
    (hp : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    intersectionDegree p I h = cycleDegree K A := by
  have := isFinite_intersection p I h
  let j := (iSup I).subschemeι
  have hk : j.ker = i.ker := (iSup I).ker_subschemeι.trans hi.symm
  let e := IsClosedImmersion.lift j i hk.le
  have : IsIso e := IsClosedImmersion.isIso_lift j i hk
  refine finiteDegree_eq_cycleDegree (j ≫ p) A e ?_
  rw [← Category.assoc, IsClosedImmersion.lift_fac]
  exact hp

/-- Scalar extension preserves the degree of an already finite intersection.
The field extension need not be finite. -/
theorem intersectionDegree_baseChange {L : Type u} [Field L]
    (p : X ⟶ Spec (.of K)) [IsProper p] (I : ι → X.IdealSheafData)
    (h : (⋂ j, ((I j).support : Set X)).Finite)
    {i : Y ⟶ X} {q : Y ⟶ Spec (.of L)} [IsProper q]
    {t : Spec (.of L) ⟶ Spec (.of K)} (sq : IsPullback i q p t) :
    ∃ h' : (⋂ a, (((I a).comap i).support : Set Y)).Finite,
      intersectionDegree q (fun a => (I a).comap i) h' = intersectionDegree p I h := by
  have := isFinite_intersection p I h
  refine ⟨finite_support_fibre p I sq, ?_⟩
  have e := intersectionDegree_fibre p I sq
  rw [Subsingleton.elim (t (IsLocalRing.closedPoint L)) (IsLocalRing.closedPoint K)] at e
  exact e

/-- The weighted degree cannot be infinite under the finite-support hypothesis. -/
theorem intersectionDegree_lt_top (p : X ⟶ Spec (.of K)) [IsProper p]
    (I : ι → X.IdealSheafData) (h : (⋂ j, ((I j).support : Set X)).Finite) :
    intersectionDegree p I h < ⊤ :=
  ENat.natCast_lt_top _

/-- Nonemptiness of the common support is exactly the positivity needed
once a proper zero-dimensional cut has been produced. -/
theorem intersectionDegree_pos_iff (p : X ⟶ Spec (.of K)) [IsProper p]
    (I : ι → X.IdealSheafData) (h : (⋂ j, ((I j).support : Set X)).Finite) :
    0 < intersectionDegree p I h ↔ (⋂ j, ((I j).support : Set X)).Nonempty := by
  let g := (iSup I).subschemeι ≫ p
  have : IsFinite g := isFinite_intersection p I h
  change 0 < (g.finrank (IsLocalRing.closedPoint K) : ℕ∞) ↔ _
  rw [Nat.cast_pos, ← cut_support]
  constructor
  · intro hp
    have : Surjective g := g.one_le_finrank_iff_surjective.mp fun z => by
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact hp
    obtain ⟨z, _⟩ := g.surjective (IsLocalRing.closedPoint K)
    exact ⟨z.val, z.property⟩
  · rintro ⟨x, hx⟩
    let z : (iSup I).subscheme := ⟨x, hx⟩
    have hz := g.one_le_finrank_map z
    rw [Subsingleton.elim (g z) (IsLocalRing.closedPoint K)] at hz
    exact hz

end MerelFD.Intersection

end

-- Intersection.TranslatePresentation
section

namespace MerelFD.Intersection

open RingTheory.Sequence

universe u

/-- The ring of a closed fibre may be supplied via its stalk map `q`.
Weak regularity of the images of the equations gives flatness of the cut. -/
theorem flat_of_fibre_sequence {R S T C : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing C]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    (f : R →+* S) [IsLocalHom f] (π : S →+* T) (q : S →+* C)
    (hf : f.Flat) (hp : Function.Surjective π) (hq : Function.Surjective q)
    (hk : RingHom.ker q = (IsLocalRing.maximalIdeal R).map f)
    (xs : List S) (hx : RingHom.ker π = Ideal.ofList xs)
    (hr : IsWeaklyRegular C (xs.map q)) : (π.comp f).Flat := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra R T := (π.comp f).toAlgebra
  let _ : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  let _ : Module.Flat R S := hf
  let π' : S →ₐ[R] T := { π with commutes' := fun _ => rfl }
  refine flat_of_regular_presentation π' hp xs hx ?_
  change IsWeaklyRegular (S ⧸ (IsLocalRing.maximalIdeal R).map f) xs
  rw [← hk]
  let _ : Algebra S C := q.toAlgebra
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S C) hq
  exact (e.toLinearEquiv.isWeaklyRegular_congr xs).mpr
    ((isWeaklyRegular_map_algebraMap_iff C C xs).mp hr)

end MerelFD.Intersection

end
