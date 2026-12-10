import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26AnyUniformizer
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26ZeroParameter
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open CategoryTheory AlgebraicGeometry GoldbachNode

namespace ParshinThickness

theorem parameter_at_crossing {A : Type} [CommRing A] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of A)} {y : X} {b : A} (h : Node f y b) : b ∈ (f y).asIdeal := by
  obtain ⟨Y,u,v,z,hu,hv,comm,hz,cross⟩ := h
  have hb : nodeBase b (v z) = f y :=
    ((congrArg (fun t : Y ⟶ Spec (.of A) => t z) comm).symm).trans (congrArg f hz)
  rw [← hb]
  change scalar b b ∈ (v z).asIdeal
  rw [← coord_mul]
  exact (v z).asIdeal.mul_mem_left _ (cross 1)

/-- An arbitrary node parameter over the original base yields a positive
uniformizer exponent whenever the generic fibre is smooth. -/
theorem exists_thickness_of_node {A : Type} [CommRing A] [IsDedekindDomain A]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of A)} [LocallyOfFinitePresentation f]
    [Smooth (f.fiberToSpecResidueField (⊥ : PrimeSpectrum A))] {y : X}
    {b : A} (hn : Node f y b) : ∃ m, Thick f (f y).asIdeal y m := by
  let P := (f y).asIdeal
  have hb : b ∈ P := parameter_at_crossing hn
  have hnz : b ≠ 0 := fun h => not_node_zero_of_smooth_generic y (h ▸ hn)
  have hp : P ≠ ⊥ := fun h => hnz (Ideal.mem_bot.mp (h ▸ hb : b ∈ (⊥ : Ideal A)))
  have : P.IsPrime := (f y).isPrime
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hp
  let L := Localization.AtPrime P
  have : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp _
  obtain ⟨π,hπ,hπ₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hp (f y).isPrime.ne_top 1
  rw [pow_one] at hπ
  have hπ' := uniformizer_at_prime P hπ hπ₂
  have hb' : algebraMap A L b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A L)).mpr hnz
  obtain ⟨m,hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb' hπ'
  obtain ⟨c,hc,d,hd,hcd⟩ := equal_after_unit_multipliers P b (π ^ m) (by rwa [map_pow])
  exact ⟨m,π,hπ,hπ₂,(node_iff_scale d _ hd).mpr (hcd ▸ (node_iff_scale c _ hc).mp hn)⟩

end ParshinThickness
