import Conjectures.Erdos.MerelFrobeniusDegree.B15
import Conjectures.Erdos.MerelFrobeniusDegree.S04
import Conjectures.Erdos.MerelFrobeniusDegree.B14
import Conjectures.Erdos.MerelFrobeniusDegree.B10
import Conjectures.Erdos.MerelFrobeniusDegree.B05
import Mathlib.AlgebraicGeometry.Geometrically.Integral

-- Polarization.SectionAlong
section

/-!
# Naturality of the affine base extension

Changing the original scheme commutes with changing the base algebra.
The closed slice and the section induced by a rational point are compatible
with these changes.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] {A B : Over (Spec (.of K))}
    (R : Type u) [CommRing R] [Algebra K R]

noncomputable def sectionAlong (f : A ⟶ B) : sectionBaseScheme A R ⟶ sectionBaseScheme B R :=
  pullback.lift (sectionBaseFst A R ≫ f.left) (sectionBaseSnd A R) (by
    rw [Category.assoc, Over.w f]
    exact pullback.condition)

theorem sectionAlong_fst (f : A ⟶ B) :
    sectionAlong R f ≫ sectionBaseFst B R = sectionBaseFst A R ≫ f.left :=
  pullback.lift_fst ..

theorem sectionAlong_snd (f : A ⟶ B) :
    sectionAlong R f ≫ sectionBaseSnd B R = sectionBaseSnd A R :=
  pullback.lift_snd ..

variable {R} {S T : Type u} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]

theorem sectionAlong_map (φ : R →ₐ[K] S) (f : A ⟶ B) :
    sectionAlong S f ≫ sectionBaseMap B φ = sectionBaseMap A φ ≫ sectionAlong R f := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionBaseMap_fst, sectionAlong_fst, Category.assoc,
      sectionAlong_fst, ← Category.assoc, sectionBaseMap_fst]
  · rw [Category.assoc, sectionBaseMap_snd, ← Category.assoc, sectionAlong_snd,
      Category.assoc, sectionAlong_snd, sectionBaseMap_snd]

theorem closedSlice_along (π : R →ₐ[K] K) (f : A ⟶ B) :
    closedSlice A π ≫ sectionAlong R f = f.left ≫ closedSlice B π := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionAlong_fst, ← Category.assoc, closedSlice_fst, Category.id_comp,
      Category.assoc, closedSlice_fst, Category.comp_id]
  · rw [Category.assoc, sectionAlong_snd, closedSlice_snd, Category.assoc, closedSlice_snd,
      ← Category.assoc, Over.w f]

variable (A)

theorem sectionBaseMap_comp (φ : R →ₐ[K] S) (ψ : S →ₐ[K] T) :
    sectionBaseMap A ψ ≫ sectionBaseMap A φ = sectionBaseMap A (ψ.comp φ) := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionBaseMap_fst, sectionBaseMap_fst, sectionBaseMap_fst]
  · rw [Category.assoc, sectionBaseMap_snd, ← Category.assoc, sectionBaseMap_snd,
      Category.assoc, ← Spec.map_comp, sectionBaseMap_snd]
    rfl

theorem chartBaseSection_map (s : Spec (.of K) ⟶ A.left) (hs : s ≫ A.hom = 𝟙 _)
    (φ : R →ₐ[K] S) :
    chartBaseSection S A.hom s hs ≫ sectionBaseMap A φ =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chartBaseSection R A.hom s hs := by
  apply pullback.hom_ext
  · have h : CommRingCat.ofHom (algebraMap K R) ≫ CommRingCat.ofHom φ.toRingHom =
        CommRingCat.ofHom (algebraMap K S) := by
      ext k
      exact φ.commutes k
    rw [Category.assoc, sectionBaseMap_fst, chartBaseSection_fst, Category.assoc,
      chartBaseSection_fst, ← Category.assoc, ← Spec.map_comp, h]
  · rw [Category.assoc, sectionBaseMap_snd, ← Category.assoc, chartBaseSection_snd,
      Category.id_comp, Category.assoc, chartBaseSection_snd, Category.comp_id]

theorem closedSlice_map (φ : R →ₐ[K] S) (τ : S →ₐ[K] K) :
    closedSlice A τ ≫ sectionBaseMap A φ = closedSlice A (τ.comp φ) := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionBaseMap_fst, closedSlice_fst, closedSlice_fst]
  · rw [Category.assoc, sectionBaseMap_snd, ← Category.assoc, closedSlice_snd,
      Category.assoc, ← Spec.map_comp, closedSlice_snd]
    rfl

end MerelFD.Polarization

end

-- Polarization.BasisSum
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable {ι : Type u} [Fintype ι] (M : GermLine A.left)
  (e : Module.Basis ι K (SectionSpace A M))

/-- The section represented by a tuple of coefficients after extension of scalars. -/
def basisSum (c : ι → R) : Coeff (sectionBaseScheme A R) :=
  ∑ i, ringScalar (sectionBaseSnd A R) (c i) * coeffPull (sectionBaseFst A R) (e i).val

theorem basisSum_pull (φ : R →ₐ[K] S) (c : ι → R) :
    coeffPull (sectionBaseMap A φ) (basisSum A M e c) = basisSum A M e (fun i => φ (c i)) :=
  section_base_change A φ M e c

theorem basisSum_injective : Function.Injective (basisSum (R := R) A M e) :=
  fun c d => section_base_unique A M R e c d

theorem basisSum_section (c : ι → R) :
    IsSection (linePull (sectionBaseFst A R) M) (basisSum A M e c) := by
  let B : Over (Spec (.of K)) := Over.mk (sectionBaseFst A R ≫ A.hom)
  let N := linePull (sectionBaseFst A R) M
  let _ := Module.compHom (Coeff B.left) (sectionScalar B)
  refine (sectionSubmodule B N).sum_mem (t := Finset.univ)
    (f := fun i => ringScalar (sectionBaseSnd A R) (c i) * coeffPull (sectionBaseFst A R) (e i).val) ?_
  intro i _
  have h : IsSection 1 (ringScalar (sectionBaseSnd A R) (c i)) := by
    intro w
    refine ⟨⊤,trivial,chartScalar (sectionBaseSnd A R) ⊤ (c i),fun y hy => ?_⟩
    exact (germ_chartScalar _ _ _ hy _).trans (one_mul _).symm
  have hh := isSection_mul h (isSection_pull (sectionBaseFst A R)
    (show IsSection M (e i).val from (e i).property))
  rw [one_mul] at hh
  exact hh

theorem basisSum_special_nonzero (π : R →ₐ[K] K) (c : ι → R) (i : ι) (hi : π (c i) ≠ 0) :
    coeffPull (closedSlice A π) (basisSum A M e c) ≠ 0 := by
  intro h
  have ht : sectionBaseFst A K ≫ closedSlice A π = sectionBaseMap A π := by
    apply pullback.hom_ext
    · rw [Category.assoc, closedSlice_fst, Category.comp_id, sectionBaseMap_fst]
    · rw [Category.assoc, closedSlice_snd, sectionBaseMap_snd, ← Category.assoc,
        show sectionBaseFst A K ≫ A.hom =
          sectionBaseSnd A K ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) from pullback.condition]
      have he : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
      rw [he, Spec.map_id, Category.comp_id]
  have hz := congrArg (coeffPullHom (sectionBaseFst A K)) h
  rw [map_zero] at hz
  change coeffPull (sectionBaseFst A K) _ = 0 at hz
  rw [← coeffPull_comp, ht, basisSum_pull] at hz
  exact hi (section_base_relation A M K e _ hz i)

end

end MerelFD.Polarization

end

-- Polarization.ComparedSum
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable {ι : Type u} [Fintype ι] (M : GermLine A.left)
  (e : Module.Basis ι K (SectionSpace A M))

theorem baseCompare_combination (φ : R →ₐ[K] S) (c : ι → S) :
    coeffPull (baseCompare A φ) (basisSum A M e c) =
      ∑ i, ringScalar (secondTwice A φ) (c i) *
        coeffPull (firstTwice A φ) (coeffPull (sectionBaseFst A R) (e i).val) := by
  rw [basisSum]
  refine (map_sum (coeffPullHom (baseCompare A φ)) _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change coeffPull _ _ * coeffPull _ _ = _
  rw [coeffPull_ringScalar_comp, baseCompare_snd, ← coeffPull_comp, baseCompare_fst,
    coeffPull_comp]

theorem baseCompare_combination_divides (φ : R →ₐ[K] S) (c : ι → S)
    (a : Coeff (sectionBaseScheme A R))
    (h : ∀ w, coeffPull (sectionBaseMap A φ) a w ∣ basisSum A M e c w)
    (w : baseTwice A φ) :
    coeffPull (firstTwice A φ) a w ∣
      (∑ i, ringScalar (secondTwice A φ) (c i) *
        coeffPull (firstTwice A φ) (coeffPull (sectionBaseFst A R) (e i).val)) w := by
  rw [← baseCompare_combination, ← baseCompare_map, coeffPull_comp]
  exact map_dvd ((baseCompare A φ).stalkMap w).hom (h _)

end

end MerelFD.Polarization

end

-- Polarization.SectionBaseMapConstant
section

/-!
# Constant sections after affine extension of scalars

For a reduced connected proper scheme with a rational point, the trivial
line has only scalar sections after any affine base extension. No reducedness
condition on the base algebra is needed.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem ringScalar_injective (p : X ⟶ Spec (.of R)) (t : Spec (.of R) ⟶ X)
    (ht : t ≫ p = 𝟙 _) : Function.Injective (ringScalar p) := by
  intro a b h
  have he := congrArg (coeffPull t) h
  rw [coeffPull_ringScalar_comp, coeffPull_ringScalar_comp, ht] at he
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).injective
  apply TopCat.Presheaf.section_ext (Spec (.of R)).sheaf ⊤
  exact fun x _ => congrFun he x

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    [IsProper A.hom] [PreconnectedSpace A.left] [AlgebraicGeometry.IsReduced A.left]
    (s : Spec (.of K) ⟶ A.left) (hs : s ≫ A.hom = 𝟙 _)

include hs in
theorem section_constant (a : Coeff A.left) (ha : IsSection 1 a) :
    ∃ k : K, a = sectionScalar A k := by
  have hu : ∀ x ∈ (⊤ : A.left.Opens), FrameAt (1 : GermLine A.left) 1 x := by
    intro x _
    change UnitRegularAt (1 / 1) x
    rw [div_one]
    exact unit_regular_one x
  obtain ⟨w, hw⟩ := section_on_frame _ hu ha
  obtain ⟨k, hk⟩ :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).surjective (s.appTop w)
  refine ⟨k, funext fun x => ?_⟩
  change a x = A.left.presheaf.germ ⊤ x trivial (A.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv k))
  rw [hk, proper_appTop_constant A.hom s hs, hw x trivial]
  simp

variable (R : Type u) [CommRing R] [Algebra K R]

include hs in
theorem section_base_constant (b : Coeff (sectionBaseScheme A R)) (hb : IsSection 1 b) :
    ∃ r : R, b = ringScalar (sectionBaseSnd A R) r := by
  classical
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let B := Module.Free.chooseBasis K R
  have hb' : IsSection (linePull (sectionBaseFst A R) (1 : GermLine A.left)) b := by
    rw [map_one]
    exact hb
  obtain ⟨F, a, h⟩ := section_base_expand B hb'
  choose k hk using fun i => section_constant A s hs (a i).val (a i).property
  refine ⟨∑ i ∈ F, B i * algebraMap K R (k i), ?_⟩
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hk i]
  exact congrArg _ (funext (sectionScalar_base A R (k i)))

include hs in
theorem section_base_constant_unique (b : Coeff (sectionBaseScheme A R)) (hb : IsSection 1 b) :
    ∃! r : R, b = ringScalar (sectionBaseSnd A R) r := by
  obtain ⟨r, hr⟩ := section_base_constant A s hs R b hb
  exact ⟨r, hr, fun t ht => ringScalar_injective _ (chartBaseSection R A.hom s hs)
    (chartBaseSection_snd R A.hom s hs) (ht.symm.trans hr)⟩

include hs in
theorem section_base_point_injective (b c : Coeff (sectionBaseScheme A R))
    (hb : IsSection 1 b) (hc : IsSection 1 c)
    (h : coeffPull (chartBaseSection R A.hom s hs) b =
      coeffPull (chartBaseSection R A.hom s hs) c) : b = c := by
  obtain ⟨r, rfl⟩ := section_base_constant A s hs R b hb
  obtain ⟨t, rfl⟩ := section_base_constant A s hs R c hc
  rw [coeffPull_ringScalar_comp, coeffPull_ringScalar_comp, chartBaseSection_snd] at h
  exact congrArg _ (ringScalar_injective _ (𝟙 _) (Category.id_comp _) h)

end MerelFD.Polarization

end

-- Polarization.SectionBaseDescent
section

/-!
# Descent of triviality from an affine base extension

On a proper integral scheme with a rational point, nonzero sections of a
line and its inverse have nonzero constant product. A trivialization after
scalar extension supplies both sections by expanding in a basis of the algebra.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Seesaw TopologicalSpace

universe u

/-- A section that is a unit in each stalk is a global frame. -/
theorem frame_of_unit_section {X : Scheme.{u}} {L : GermLine X} {a : Coeff X}
    (ha : IsSection L a) (hu : ∀ x, IsUnit (a x)) : IsFrame L (fun x => (hu x).unit) := by
  intro x
  obtain ⟨U, hx, z, hz⟩ := ha x
  have he (y : X) (hy : y ∈ U) :
      X.presheaf.germ U y hy z = (↑((hu y).unit / L.val x y) : X.presheaf.stalk y) := by
    rw [hz y hy, div_eq_mul_inv, Units.val_mul, IsUnit.unit_spec, mul_comm]
  have h : IsUnit z := X.toRingedSpace.isUnit_of_isUnit_germ U z fun y hy =>
    (he y hy).symm ▸ ((hu y).unit / L.val x y).isUnit
  exact ⟨U, hx, h.unit, he⟩

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [IsProper A.hom]
    (s : Spec (.of K) ⟶ A.left) (hs : s ≫ A.hom = 𝟙 _) (L : GermLine A.left)

include hs in
theorem trivial_of_product_ne_zero [PreconnectedSpace A.left] [AlgebraicGeometry.IsReduced A.left]
    (a b : Coeff A.left) (ha : IsSection L a) (hb : IsSection L⁻¹ b)
    (h : a * b ≠ 0) : Trivial L := by
  have hab := isSection_mul ha hb
  rw [mul_inv_cancel] at hab
  obtain ⟨k, hk⟩ := section_constant A s hs _ hab
  have hk0 : k ≠ 0 := by
    intro he
    rw [he, map_zero] at hk
    exact h hk
  have hu : IsUnit (a * b) := hk.symm ▸ (isUnit_iff_ne_zero.mpr hk0).map (sectionScalar A)
  exact ⟨_, frame_of_unit_section ha (IsUnit.mul_iff.mp hu).1.apply⟩

omit [IsProper A.hom] in
private theorem nonzero_generic [IsIntegral A.left] (a : Coeff A.left)
    (ha : IsSection L a) (hne : a ≠ 0) : a (genericPoint A.left) ≠ 0 := by
  intro h
  have : (⟨a, ha⟩ : SectionSpace A L) = 0 := generic_section_injective A L h
  exact hne (congrArg Subtype.val this)

include hs in
/-- Two nonzero sections of mutually inverse lines force triviality. -/
theorem trivial_of_nonzero_section_pair [IsIntegral A.left]
    (a b : Coeff A.left) (ha : IsSection L a) (hb : IsSection L⁻¹ b)
    (hna : a ≠ 0) (hnb : b ≠ 0) : Trivial L := by
  apply trivial_of_product_ne_zero A s hs L a b ha hb
  intro h
  exact mul_ne_zero (nonzero_generic A L a ha hna) (nonzero_generic A L⁻¹ b hb hnb)
    (congrFun h (genericPoint A.left))

variable (R : Type u) [CommRing R] [Algebra K R]

/-- A nonzero section after extension of scalars implies one over the field. -/
theorem section_base_nonzero (b : Coeff (sectionBaseScheme A R))
    (hb : IsSection (linePull (sectionBaseFst A R) L) b) (hne : b ≠ 0) :
    ∃ a : Coeff A.left, IsSection L a ∧ a ≠ 0 := by
  classical
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let B := Module.Free.chooseBasis K R
  obtain ⟨F, a, h⟩ := section_base_expand B hb
  by_contra! hall
  apply hne
  rw [h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hall _ (a i).property]
  exact (congrArg (_ * ·) (map_zero (coeffPullHom (sectionBaseFst A R)))).trans (mul_zero _)

include hs in
/-- Triviality descends along every nonzero algebra over the base field. -/
theorem section_base_descent [IsIntegral A.left] [Nontrivial R]
    (h : Trivial (linePull (sectionBaseFst A R) L)) : Trivial L := by
  obtain ⟨u, hu⟩ := h
  have hv : IsFrame (linePull (sectionBaseFst A R) L⁻¹) u⁻¹ := by
    rw [map_inv]
    intro x
    change UnitRegularAt (u⁻¹ / ((linePull (sectionBaseFst A R) L).val x)⁻¹) x
    rw [← inv_div']
    exact unit_regular_inv (hu x)
  let y := chartBaseSection R A.hom s hs (Classical.arbitrary (Spec (.of R)))
  obtain ⟨a, ha, hna⟩ := section_base_nonzero A L R _ (isSection_of_frame hu)
    (fun h0 => (u y).ne_zero (congrFun h0 y))
  obtain ⟨b, hb, hnb⟩ := section_base_nonzero A L⁻¹ R _ (isSection_of_frame hv)
    (fun h0 => (u⁻¹ y).ne_zero (congrFun h0 y))
  exact trivial_of_nonzero_section_pair A s hs L a b ha hb hna hnb

end MerelFD.Polarization

end

-- Polarization.FibreDescent
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u

/-- Recover the scalar action defined by an arbitrary map of affine spectra. -/
noncomputable abbrev specMapAlgebra {R S : Type u} [CommRing R] [CommRing S]
    (f : Spec (.of S) ⟶ Spec (.of R)) : Algebra R S :=
  (Spec.preimage f).hom.toAlgebra

theorem specMapAlgebra_eq {R S : Type u} [CommRing R] [CommRing S]
    (f : Spec (.of S) ⟶ Spec (.of R)) :
    let _ := specMapAlgebra f
    f = Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
  (Spec.map_preimage f).symm

/-- A rational point of the first factor supplies a section of each fibre.
On this proper integral fibre we can descend triviality from a field extension. -/
theorem fibre_descend {K F : Type u} [Field K] [Field F] (W Z : Over (Spec (.of K)))
    [IsProper W.hom] [GeometricallyIntegral W.hom]
    (w : Spec (.of K) ⟶ W.left) (hw : w ≫ W.hom = 𝟙 _)
    (q : Spec (.of F) ⟶ Z.left) (E : Type u) [Field E] [Algebra F E]
    (H : GermLine (pullback W.hom Z.hom))
    (h : let p := pullback.snd W.hom Z.hom
         let j := pullback.fst p q
         let B := Over.mk (pullback.snd p q)
         Trivial (linePull (sectionBaseFst B E) (linePull j H))) :
    Trivial (linePull (pullback.fst (pullback.snd W.hom Z.hom) q) H) := by
  let p := pullback.snd W.hom Z.hom
  let j := pullback.fst p q
  let B := Over.mk (pullback.snd p q)
  have hp : GeometricallyIntegral p :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd W.hom Z.hom))
  have hB : IsIntegral B.left :=
    GeometricallyIntegral.geometrically_isIntegral q _ _ (IsPullback.of_hasPullback p q)
  have hproper : IsProper B.hom :=
    inferInstanceAs (IsProper (pullback.snd (pullback.snd W.hom Z.hom) q))
  let i := pullback.lift (q ≫ Z.hom ≫ w) q (by
    rw [Category.assoc, Category.assoc, hw, Category.comp_id])
  have hi : i ≫ p = 𝟙 _ ≫ q := (pullback.lift_snd _ _ _).trans (Category.id_comp q).symm
  let s := pullback.lift i (𝟙 _) hi
  have hs : s ≫ B.hom = 𝟙 _ := pullback.lift_snd _ _ _
  exact section_base_descent B s hs (linePull j H) E h

end MerelFD.Polarization

end
