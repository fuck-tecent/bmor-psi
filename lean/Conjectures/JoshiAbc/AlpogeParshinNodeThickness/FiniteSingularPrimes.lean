import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.UnmarkedModelTools

open CategoryTheory AlgebraicGeometry IsDedekindDomain MarkedReduction

namespace ParshinThickness

/-- Finiteness applies to the singular fibres of the specified model itself. -/
theorem finite_singular_primes {A E : Type} [CommRing A] [IsDedekindDomain A]
    [Field E] [Algebra A E] [IsFractionRing A E]
    {C X : Scheme.{0}} (t : C ⟶ Spec (.of E)) [Smooth t] (f : X ⟶ Spec (.of A))
    [IsProper f] (i : C ⟶ X) (sq : IsPullback i t f (Spec.map (CommRingCat.ofHom (algebraMap A E)))) :
    {P : PrimeSpectrum A | ∃ y : X, f y = P ∧ ¬(f.stalkMap y).hom.FormallySmooth}.Finite := by
  classical
  have : Smooth (f.fiberToSpecResidueField (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)) :=
    property_generic_residue_fiber _ f t i inferInstance sq
  have generic : ∀ y : X, f y = (⊥ : PrimeSpectrum A) → y ∈ f.smoothLocus :=
    fun y hy => generic_fiber_subset_smoothLocus f hy
  obtain ⟨a, ha, hu, _⟩ := common_open_of_proper f f f.smoothLocus f.smoothLocus generic generic
  let point (v : HeightOneSpectrum A) : PrimeSpectrum A := ⟨v.asIdeal, v.isPrime⟩
  have hf : {v : HeightOneSpectrum A | a ∈ v.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)).subset ?_
    exact fun v hv => Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  refine (hf.image point).subset ?_
  rintro P ⟨y, rfl, hns⟩
  have hy : y ∉ f.smoothLocus := hns
  have hp : (f y).asIdeal ≠ ⊥ := by
    intro h
    exact hy (generic y (PrimeSpectrum.ext h))
  have hm : a ∈ (f y).asIdeal := by
    by_contra hm
    exact hy (hu y hm)
  exact ⟨⟨(f y).asIdeal, (f y).isPrime, hp⟩, hm, rfl⟩

end ParshinThickness
