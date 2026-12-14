import Conjectures.Erdos.MerelFrobeniusDegree.B02
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Flat.Localization
import Conjectures.Erdos.MerelFrobeniusDegree.D12
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Stalk
import Conjectures.Erdos.MerelFrobeniusDegree.B01
import Conjectures.Erdos.MerelFrobeniusDegree.D10

-- Polarization.Denominator
section

/-!
# Denominator ideals of a rational function

Over a nonempty affine open a single fraction computes all denominator
ideals. The corresponding ideal quotient commutes with passage to the
stalks since these are flat over the affine coordinate ring.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] (a : X.functionField)

/-- Germs whose product with a given rational function is regular at the point. -/
noncomputable def denomAt (x : X) : Ideal (X.presheaf.stalk x) :=
  (1 : Submodule (X.presheaf.stalk x) X.functionField).colon {a}

theorem mem_denomAt (x : X) (r : X.presheaf.stalk x) :
    r ∈ denomAt a x ↔ algebraMap (X.presheaf.stalk x) X.functionField r * a ∈
      Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  rw [denomAt, Submodule.mem_colon_singleton, Submodule.mem_one, Algebra.smul_def]
  rfl

/-- The denominator ideal is the unit ideal exactly at points of regularity. -/
theorem denomAt_eq_top_iff (x : X) :
    denomAt a x = ⊤ ↔ a ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  rw [Ideal.eq_top_iff_one, mem_denomAt, map_one, one_mul]

theorem exists_stalk_fraction (x : X) :
    ∃ b c : X.presheaf.stalk x, c ≠ 0 ∧
      a = algebraMap (X.presheaf.stalk x) X.functionField b /
        algebraMap (X.presheaf.stalk x) X.functionField c := by
  obtain ⟨b, c, hc, ha⟩ := IsFractionRing.div_surjective (X.presheaf.stalk x) a
  exact ⟨b, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ha.symm⟩

/-- Compute the denominator ideal from any representation as a fraction. -/
theorem denomAt_eq_colon (x : X) (b c : X.presheaf.stalk x) (hc : c ≠ 0)
    (ha : a = algebraMap (X.presheaf.stalk x) X.functionField b /
      algebraMap (X.presheaf.stalk x) X.functionField c) :
    denomAt a x = (Ideal.span {c}).colon (Ideal.span {b}) := by
  have hi := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  have hc' := (map_ne_zero_iff _ hi).mpr hc
  ext r
  rw [mem_denomAt, ha, ← mul_div_assoc, ← map_mul, Set.mem_range,
    Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton']
  apply exists_congr
  intro d
  rw [eq_div_iff hc', ← map_mul, hi.eq_iff]

/-- One fraction of sections over any nonempty affine open represents the function. -/
theorem exists_affine_fraction (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    ∃ b c : Γ(X, U), c ≠ 0 ∧ a = X.germToFunctionField U b / X.germToFunctionField U c := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨b, c, hc, ha⟩ := IsFractionRing.div_surjective Γ(X, U) a
  exact ⟨b, c, mem_nonZeroDivisors_iff_ne_zero.mp hc, ha.symm⟩

omit [IsIntegral X] in
private theorem flat_germ_of_affine (U : X.Opens) (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    (X.presheaf.germ U y hy).hom.Flat := by
  let z : U := ⟨y, hy⟩
  let _ := X.presheaf.algebra_section_stalk z
  have := hU.isLocalization_stalk z
  exact (RingHom.flat_algebraMap_iff (R := Γ(X, U)) (S := X.presheaf.stalk z)).mpr
    (IsLocalization.flat _ (hU.primeIdealOf z).asIdeal.primeCompl)

/-- A fraction of sections describes every denominator ideal on its affine open. -/
theorem denomAt_eq_map (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (b c : Γ(X, U))
    (hc : c ≠ 0) (ha : a = X.germToFunctionField U b / X.germToFunctionField U c)
    (y : X) (hy : y ∈ U) :
    denomAt a y = ((Ideal.span {c}).colon (Ideal.span {b})).map (X.presheaf.germ U y hy).hom := by
  rw [flat_map_colon _ (flat_germ_of_affine U hU y hy), Ideal.map_span, Set.image_singleton]
  apply denomAt_eq_colon
  · exact (map_ne_zero_iff _ (germ_injective_of_isIntegral X y hy)).mpr hc
  · change a = algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy b) /
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy c)
    rwa [X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField]

/-- The stalkwise ideals locally come from an ideal of the ring of sections. -/
theorem denomAt_locally (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ I : Ideal Γ(X, U),
      ∀ y : X, ∀ hy : y ∈ U, denomAt a y = I.map (X.presheaf.germ U y hy).hom := by
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨b, c, hc, ha⟩ := exists_affine_fraction a U hU
  exact ⟨U, hx, _, denomAt_eq_map a U hU b c hc ha⟩

end MerelFD.Polarization

end

-- Polarization.PrincipalCharts
section

/-!
# Gluing ideals given on open charts

An ideal of sections extends to the whole scheme by direct image from its
open chart. Intersecting these extensions over a finite subcover imposes
the prescribed germ conditions on all charts.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Intersection TopologicalSpace

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
  (J : ∀ x : X, Ideal (X.presheaf.stalk x))

private theorem extend_chart (U : X.Opens) (I : Ideal Γ(X, U))
    (hI : ∀ y : X, ∀ hy : y ∈ U, J y = I.map (X.presheaf.germ U y hy).hom) :
    ∃ H : X.IdealSheafData, ∀ (V : X.affineOpens) (t : Γ(X, V)),
      t ∈ H.ideal V ↔ ∀ y : X, y ∈ U → ∀ hy : y ∈ V.1,
        (X.presheaf.germ V.1 y hy).hom t ∈ J y := by
  have : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set X)
  let r := (U.ι.appLE U ⊤ U.ι_preimage_self.ge).hom
  let L : U.toScheme.IdealSheafData := Scheme.IdealSheafData.ofIdealTop (I.map r)
  have he (y : U.toScheme) : stalkIdeal L y = (J (U.ι y)).map (U.ι.stalkMap y).hom := by
    unfold L
    rw [stalkIdeal_ofIdealTop, hI (U.ι y) y.property, Ideal.map_map, Ideal.map_map]
    apply congrArg (fun g : Γ(X, U) →+* U.toScheme.presheaf.stalk y => I.map g)
    exact RingHom.ext fun s =>
      (U.toScheme.presheaf.germ_res_apply (homOfLE U.ι_preimage_self.ge) y trivial
        (U.ι.app U s)).trans (U.ι.germ_stalkMap_apply U y y.property s).symm
  have hm (y : U.toScheme) (a : X.presheaf.stalk (U.ι y)) :
      (U.ι.stalkMap y).hom a ∈ stalkIdeal L y ↔ a ∈ J (U.ι y) := by
    rw [he, ← Ideal.mem_comap, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap y))]
  refine ⟨L.map U.ι, fun V t => ?_⟩
  rw [mem_map_ideal_iff_germ_mem]
  exact ⟨fun h y hy hv => (hm ⟨y, hy⟩ _).mp (h ⟨y, hy⟩ hv),
    fun h y hv => (hm y _).mpr (h (U.ι y) y.property hv)⟩

/-- Locally extended ideals determine an ideal sheaf, without a
principality assumption on the stalks or the ideals of sections. -/
theorem exists_ideal_of_charts
    (hl : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ I : Ideal Γ(X, U),
      ∀ y : X, ∀ hy : y ∈ U, J y = I.map (X.presheaf.germ U y hy).hom) :
    ∃ H : X.IdealSheafData, ∀ x, stalkIdeal H x = J x := by
  choose U hu I hI using hl
  choose L hL using fun x => extend_chart J (U x) (I x) (hI x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hu x⟩)
  let H : X.IdealSheafData := ⨅ i : F, L i
  refine ⟨H, fun x => ?_⟩
  obtain ⟨V, hV, hx, hsub⟩ := exists_isAffineOpen_mem_and_subset (hu x)
  let W : X.affineOpens := ⟨V, hV⟩
  rw [stalkIdeal_eq_map H W x hx]
  unfold H
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  apply le_antisymm
  · obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Ideal.map_le_iff_le_comap.mpr fun t ht =>
      (hL i W t).mp (Ideal.mem_iInf.mp ht ⟨i, hi⟩) x hi' hx
  · rw [hI x x (hu x)]
    refine Ideal.map_le_iff_le_comap.mpr fun s hs => ?_
    let i : V ⟶ U x := homOfLE hsub
    have ht : X.presheaf.map i.op s ∈ ⨅ j : F, (L j).ideal W := by
      refine Ideal.mem_iInf.mpr fun j => (hL j W _).mpr fun y _ hy => ?_
      rw [hI x y (hsub hy)]
      exact (X.presheaf.germ_res_apply i y hy s).symm ▸ Ideal.mem_map_of_mem _ hs
    rw [Ideal.mem_comap]
    exact (X.presheaf.germ_res_apply i x hx s) ▸ Ideal.mem_map_of_mem _ ht

end MerelFD.Polarization

end

-- Polarization.AffineMembership
section

/-!
# Affine opens detected by their functions

When all functions on an affine open are regular at a point, the resulting
map from the spectrum of the local ring agrees with the canonical one over
the function field. Separatedness identifies the two maps everywhere.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing

universe u

private theorem factor_through_injective {R S T : CommRingCat.{u}} (f : R ⟶ T) (g : S ⟶ T)
    (hg : Function.Injective g) (h : ∀ a : R, f a ∈ Set.range g) :
    ∃ i : R ⟶ S, i ≫ g = f := by
  choose i hi using h
  let φ : R →+* S :=
    { toFun := i
      map_zero' := hg (by rw [hi, map_zero, map_zero])
      map_one' := hg (by rw [hi, map_one, map_one])
      map_add' := fun a b => hg (by rw [hi, map_add, map_add, hi, hi])
      map_mul' := fun a b => hg (by rw [hi, map_mul, map_mul, hi, hi]) }
  refine ⟨CommRingCat.ofHom φ, ?_⟩
  ext a
  exact hi a

private theorem dominant_of_injective {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : Function.Injective f) : IsDominant (Spec.map f) := by
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f.hom).mpr
  rw [(RingHom.injective_iff_ker_eq_bot f.hom).mp hf]
  exact bot_le

/-- The domain of regularity of all the functions on an affine open is that open. -/
theorem mem_affine_iff {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (x : X) :
    x ∈ U ↔ ∀ a : Γ(X, U), X.germToFunctionField U a ∈
      Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  constructor
  · exact fun hx a => ⟨X.presheaf.germ U x hx a, X.algebraMap_germ_eq_germToFunctionField hx a⟩
  intro h
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hs : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  let i : X.presheaf.stalk x ⟶ X.functionField := X.presheaf.stalkSpecializes hs
  have hi : Function.Injective i := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  obtain ⟨g, hg⟩ := factor_through_injective (X.germToFunctionField U) i hi h
  have : IsDominant (Spec.map i) := dominant_of_injective i hi
  have he : Spec.map g ≫ hU.fromSpec = X.fromSpecStalk x := by
    apply ext_of_isDominant (Spec.map i)
    rw [← Spec.map_comp_assoc, hg]
    exact (hU.fromSpecStalk_eq_fromSpecStalk hη).trans
      (Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs).symm
  change x ∈ (U : Set X)
  rw [← hU.range_fromSpec]
  refine ⟨Spec.map g (closedPoint (X.presheaf.stalk x)), ?_⟩
  exact (congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ X =>
    f (closedPoint (X.presheaf.stalk x))) he).trans Scheme.fromSpecStalk_closedPoint

end MerelFD.Polarization

end

-- Polarization.PoleIdeal
section

/-! # Pole divisors without a factorization hypothesis
The denominator ideal is the unit ideal exactly where the rational
function is regular. It is locally principal when Frobenius is flat. -/

namespace MerelFD.Polarization

open AlgebraicGeometry MerelFD.Intersection
universe u

variable {X : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    {p : ℕ} [Fact p.Prime] (hf : ∀ x : X, StalkFrobeniusFlat p x)

include hf

theorem pole_ideal (a : X.functionField) :
    ∃ H : X.IdealSheafData, PrincipalStalks H ∧ ∀ x : X, stalkIdeal H x = denomAt a x := by
  obtain ⟨H, he⟩ := exists_ideal_of_charts _ (denomAt_locally a)
  refine ⟨H, ?_, he⟩
  intro x
  obtain ⟨hchar, hflat⟩ := hf x
  obtain ⟨b, c, hc, ha⟩ := exists_stalk_fraction a x
  rw [he, denomAt_eq_colon a x b c hc ha]
  exact (principal_colon p hflat c b).principal

theorem affine_boundary_piece [X.IsSeparated] {U : X.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (x : X) (hx : x ∉ U) :
    ∃ D : Movable X, x ∈ D.val.support ∧ (D.val.support : Set X) ⊆ (U : Set X)ᶜ := by
  obtain ⟨z, hz⟩ := not_forall.mp (mt (mem_affine_iff hU x).mpr hx)
  obtain ⟨H, hp, he⟩ := pole_ideal hf (X.germToFunctionField U z)
  have hu (y : X) (hy : y ∈ U) : y ∉ H.support := by
    rw [← stalkIdeal_eq_top_iff_notMem_support, he, denomAt_eq_top_iff]
    exact (mem_affine_iff hU y).mp hy z
  have hn : (H.support : Set X) ≠ Set.univ := by
    obtain ⟨y, hy⟩ := (show Nonempty U from inferInstance).some
    exact Set.nonempty_compl.mp ⟨y, hu y hy⟩
  refine ⟨⟨H, hp, hn⟩, ?_, fun y hy h => hu y h hy⟩
  change x ∈ H.support
  by_contra h
  have htop := (stalkIdeal_eq_top_iff_notMem_support H x).mpr h
  rw [he, denomAt_eq_top_iff] at htop
  exact hz htop

end MerelFD.Polarization

end

-- Polarization.AffineBoundary
section

/-! # Realizing the boundary of an affine open by one effective divisor

Choose a function with a pole at the generic point of each irreducible
part of the boundary, and multiply their denominator ideals. -/

namespace MerelFD.Polarization

open AlgebraicGeometry MerelFD.Intersection TopologicalSpace
universe u

variable {X : Scheme.{u}}

section
variable [IrreducibleSpace X]

private theorem cover_finite (C : Set X) (S : Set (Set X)) (hS : S.Finite)
    (h : ∀ Z ∈ S, ∃ D : Movable X,
      Z ⊆ (D.val.support : Set X) ∧ (D.val.support : Set X) ⊆ C) :
    ∃ D : Movable X, ⋃₀ S ⊆ (D.val.support : Set X) ∧ (D.val.support : Set X) ⊆ C := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    refine ⟨1, by simp, ?_⟩
    change (((⊤ : X.IdealSheafData).support) : Set X) ⊆ C
    simp
  | @insert Z S _ _ ih =>
    obtain ⟨D, h₁, h₂⟩ := h Z (Set.mem_insert _ _)
    obtain ⟨E, k₁, k₂⟩ := ih (fun W hW => h W (Set.mem_insert_of_mem _ hW))
    refine ⟨D * E, ?_, ?_⟩
    · rw [Set.sUnion_insert]
      exact Set.union_subset_union h₁ k₁
    · exact Set.union_subset h₂ k₂

theorem realize_support [NoetherianSpace X] (C : Set X) (hc : IsClosed C)
    (h : ∀ x ∈ C, ∃ D : Movable X, x ∈ D.val.support ∧ (D.val.support : Set X) ⊆ C) :
    ∃ D : Movable X, (D.val.support : Set X) = C := by
  obtain ⟨S, hS, hclosed, hirr, hs⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  suffices ∀ Z ∈ S, ∃ D : Movable X,
      Z ⊆ (D.val.support : Set X) ∧ (D.val.support : Set X) ⊆ C by
    obtain ⟨D, h₁, h₂⟩ := cover_finite C S hS this
    rw [← hs] at h₁
    exact ⟨D, Set.Subset.antisymm h₂ h₁⟩
  intro Z hZ
  let x := (hirr Z hZ).genericPoint
  have he : closure ({x} : Set X) = Z := (hirr Z hZ).isGenericPoint_genericPoint (hclosed Z hZ)
  obtain ⟨D, hx, hd⟩ := h x (by
    rw [hs]
    exact Set.mem_sUnion_of_mem (he ▸ (subset_closure (Set.mem_singleton x))) hZ)
  exact ⟨D, he ▸ closure_minimal (Set.singleton_subset_iff.mpr hx) D.val.support.isClosed, hd⟩

end

theorem affine_boundary [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [X.IsSeparated]
    {p : ℕ} [Fact p.Prime] (hf : ∀ x : X, StalkFrobeniusFlat p x)
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ∃ D : Movable X, D.val.support.compl = U := by
  obtain ⟨D, hD⟩ := realize_support (U : Set X)ᶜ U.isOpen.isClosed_compl
    (affine_boundary_piece hf hU)
  refine ⟨D, TopologicalSpace.Opens.ext ?_⟩
  change (D.val.support : Set X)ᶜ = _
  rw [hD, compl_compl]

end MerelFD.Polarization

end

-- Polarization.GroupBoundary
section

/-! # Effective divisors with prescribed affine complements on finite-field groups -/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection
universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [GeometricallyConnected A.hom] (G : PointLaw A)

include G

theorem group_irreducible : IrreducibleSpace A.left := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  have : Surjective k := ⟨Function.surjective_to_subsingleton
    (α := Spec (.of (AlgebraicClosure K))) k⟩
  have : IrreducibleSpace (pullback A.hom k : Scheme.{u}) := baseChange_irreducible k G
  exact Function.Surjective.irreducibleSpace (pullback.fst A.hom k).continuous
    (pullback.fst A.hom k).surjective

theorem group_integral [IsReduced A.left] : IsIntegral A.left := by
  have := group_irreducible G
  exact isIntegral_of_irreducibleSpace_of_isReduced A.left

variable [Fintype K] [IsIntegral A.left]

theorem group_boundary {U : A.left.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ∃ D : Movable A.left, D.val.support.compl = U := by
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : AlgebraicGeometry.IsNoetherian A.left := ⟨⟩
  have : A.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  exact affine_boundary (stalkFrobeniusFlat_finiteField (p := ringChar K) G) hU

theorem group_divisor :
    ∃ D : Movable A.left, IsAffineOpen D.val.support.compl := by
  let x : A.left := Classical.arbitrary _
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : A.left.Opens) from trivial)
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  obtain ⟨D, hD⟩ := group_boundary G hV
  exact ⟨D, hD.symm ▸ hV⟩

end MerelFD.Polarization

end
