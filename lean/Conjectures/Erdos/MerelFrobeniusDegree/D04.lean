import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

-- Intersection.TranslateExtension
section

/-!
# Dimension and support after algebraic extension of the ground field

An integral morphism preserves strict specializations by incomparability on
an affine neighbourhood. Thus it cannot increase the length of a chain of
irreducible closed subsets in its source relative to its target.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

private theorem comparable_primes {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) {p q : PrimeSpectrum S} (hpq : p ≤ q)
    (he : p.comap f = q.comap f) : p = q := by
  let _ := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  by_contra hne
  have hlt := Ideal.IsIntegral.under_lt_under (R := R)
    ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr (lt_of_le_of_ne hpq hne))
  exact hlt.ne (congrArg PrimeSpectrum.asIdeal he)

private theorem eq_of_specializes_of_integral {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] {x y : X} (hxy : x ⤳ y) (e : f x = f y) : x = y := by
  obtain ⟨U, hU, hy, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : Y.Opens) from Set.mem_univ _)
  have hx : f x ∈ U := e.symm ▸ hy
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  have hxy' : (⟨x, hx⟩ : V) ⤳ (⟨y, hy⟩ : V) := (subtype_specializes_iff _ _).mpr hxy
  have hp : hV.primeIdealOf ⟨x, hx⟩ ≤ hV.primeIdealOf ⟨y, hy⟩ :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr (hxy'.map hV.isoSpec.hom.continuous)
  have he : (hV.primeIdealOf ⟨x, hx⟩).comap (f.app U).hom =
      (hV.primeIdealOf ⟨y, hy⟩).comap (f.app U).hom := by
    rw [f.app_eq_appLE, IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hx,
      IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hy]
    exact congrArg hU.primeIdealOf (Subtype.ext e)
  simpa only [hV.fromSpec_primeIdealOf] using
    congrArg hV.fromSpec (comparable_primes _ (f.isIntegral_app U hU) hp he)

private theorem dim_le_of_integral {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let _ : PartialOrder ↥X := specializationOrder ↥X
  let _ : PartialOrder ↥Y := specializationOrder ↥Y
  have hs : StrictMono f := by
    intro x y h
    have hxy : y ⤳ x := h.le
    exact lt_of_le_of_ne (hxy.map f.continuous)
      (fun e => h.ne (eq_of_specializes_of_integral f hxy e.symm).symm)
  exact Order.krullDim_le_of_strictMono _
    (irreducibleSetEquivPoints.symm.strictMono.comp (hs.comp irreducibleSetEquivPoints.strictMono))

variable (Ω : Type u) [Field Ω] {K : Type u} [Field K] [Algebra K Ω]
  {A : Over (Spec (.of K))} {g : ℕ}

/-- The original dimension bound applies over any algebraic extension. -/
theorem dim_baseChange_le [Algebra.IsIntegral K Ω] (hdim : topologicalKrullDim A.left ≤ g) :
    topologicalKrullDim ((Over.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj A).left ≤ g := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : IsIntegralHom k := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  exact (dim_le_of_integral (pullback.fst A.hom k)).trans hdim

/-- A proper support remains proper under any field extension. -/
theorem support_baseChange_ne_univ (D : A.left.IdealSheafData)
    (hd : (D.support : Set A.left) ≠ Set.univ) :
    ((D.comap (pullback.fst A.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))).support :
      Set ↥(pullback A.hom (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) : Scheme.{u})) ≠
      Set.univ := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : Surjective k := ⟨Function.surjective_to_subsingleton (α := Spec (.of Ω)) k⟩
  intro h
  rw [D.support_comap, TopologicalSpace.Closeds.coe_preimage] at h
  apply hd
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z, rfl⟩ := (pullback.fst A.hom k).surjective x
  exact (Set.ext_iff.mp h z).mpr (Set.mem_univ z)

end MerelFD.Intersection

end

-- Intersection.NormalizedDimension
section

/-!
# Dimension after algebraic extension

Surjective closed maps lift specialization chains. This supplies the
reverse inequality required for positivity on the extended group.
-/

namespace MerelFD.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order
universe u

private theorem coheight_le_of_lift {α β : Type*} [PartialOrder α] [PartialOrder β] (f : α → β)
    (h : ∀ a : α, ∀ b : β, f a < b → ∃ a', a < a' ∧ f a' = b) (a : α) :
    coheight (f a) ≤ coheight a := by
  refine coheight_le_iff'.mpr fun p hp => ?_
  induction p using RelSeries.inductionOn generalizing a with
  | singleton x => simp
  | cons p x hx ih =>
    simp only [RelSeries.head_cons] at hp
    obtain ⟨a', ha, he⟩ := h a p.head (hp ▸ hx)
    grw [RelSeries.cons_length, Nat.cast_add, Nat.cast_one, ih a' he.symm]
    exact coheight_add_one_le ha

theorem dim_le_of_closed_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hc : IsClosedMap f) [Surjective f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  let _ : PartialOrder ↥X := specializationOrder ↥X
  let _ : PartialOrder ↥Y := specializationOrder ↥Y
  have hl (x : X) : height (f x) ≤ height x := by
    apply coheight_le_of_lift (α := (↥X)ᵒᵈ) (β := (↥Y)ᵒᵈ)
      (fun a => OrderDual.toDual (f a.ofDual)) _ (OrderDual.toDual x)
    intro a b h
    have hab : f a.ofDual ⤳ b.ofDual := h.le
    obtain ⟨c, hc', he⟩ := hc.specializingMap (a := a.ofDual) (b := b.ofDual) hab
    refine ⟨OrderDual.toDual c, lt_of_le_of_ne hc' ?_, he⟩
    intro he'
    exact h.ne ((congrArg (fun z : (↥X)ᵒᵈ => OrderDual.toDual (f z.ofDual)) he').trans
      (congrArg OrderDual.toDual he))
  rw [topologicalKrullDim, topologicalKrullDim,
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥Y)),
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := ↥X)), krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  exact (WithBot.coe_le_coe.mpr (hl x)).trans (height_le_krullDim x)

theorem dim_baseChange_eq (Ω : Type u) [Field Ω] {K : Type u} [Field K] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] {A : Over (Spec (.of K))} {g : ℕ}
    (hdim : topologicalKrullDim A.left = g) :
    topologicalKrullDim ((Over.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj A).left = g := by
  let k := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : IsIntegralHom k := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : Surjective k := ⟨Function.surjective_to_subsingleton (α := Spec (.of Ω)) k⟩
  exact le_antisymm (dim_baseChange_le Ω (A := A) hdim.le) (hdim.ge.trans
    (dim_le_of_closed_surjective (pullback.fst A.hom k) (pullback.fst A.hom k).isClosedMap))

end MerelFD.Intersection

end
