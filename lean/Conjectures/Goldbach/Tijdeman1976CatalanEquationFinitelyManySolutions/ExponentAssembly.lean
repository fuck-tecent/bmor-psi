import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.FixedPair
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Quadratic

namespace TijdemanReduction

theorem finite_of_bounded_odd_exponents
    (h : ∃ N : ℕ, ∀ t ∈ DistinctOddPrimeExponentSolutions,
      t.2.2.1 ≤ N ∧ t.2.2.2 ≤ N) : Solutions.Finite := by
  obtain ⟨N,hN⟩ := h
  apply finite_of_distinct_odd_prime_exponent_finiteness
  let pairs := (Finset.Iic N ×ˢ Finset.Iic N).filter fun z : ℕ × ℕ =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≠ 2 ∧ z.2 ≠ 2
  let fiber (z : ℕ × ℕ) : Set (ℕ × ℕ) :=
    {w | 2 ≤ w.1 ∧ 2 ≤ w.2 ∧ (w.1 : ℤ)^z.1 - (w.2 : ℤ)^z.2 = 1}
  let tag (z w : ℕ × ℕ) : Quadruple := (w.1,w.2,z.1,z.2)
  have hf : (⋃ z ∈ (pairs : Set (ℕ × ℕ)), tag z '' fiber z).Finite := by
    apply pairs.finite_toSet.biUnion
    intro z hz
    obtain ⟨_,hp,hq,hp2,hq2⟩ := Finset.mem_filter.mp hz
    exact (TijdemanApproximation.fixed_prime_pair_finite z.1 z.2 hp hq hp2 hq2).image _
  apply hf.subset
  rintro ⟨x,y,p,q⟩ ht
  obtain ⟨hP,hQ⟩ := hN _ ht
  obtain ⟨⟨⟨hx,hy,_,_,he⟩,hp,hq⟩,hp2,hq2,_⟩ := ht
  have hz : (p,q) ∈ pairs := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hP, Finset.mem_Iic.mpr hQ⟩,
     hp,hq,hp2,hq2⟩
  exact Set.mem_iUnion₂.mpr ⟨(p,q), hz, (x,y), ⟨hx,hy,he⟩, rfl⟩


end TijdemanReduction
