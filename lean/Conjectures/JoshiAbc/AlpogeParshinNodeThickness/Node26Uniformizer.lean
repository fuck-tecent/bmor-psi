import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26SpreadParameter
import Mathlib.RingTheory.Unramified.LocalRing

open IsLocalRing

namespace ParshinThickness

theorem irreducible_of_mem_notMem_square {S : Type*} [CommRing S] [IsLocalRing S]
    {a : S} (ha : a ∈ maximalIdeal S) (h2 : a ∉ maximalIdeal S ^ 2) : Irreducible a := by
  refine ⟨(mem_nonunits_iff.mp ha), ?_⟩
  intro x y he
  by_contra! h
  apply h2
  rw [he, pow_two]
  exact Ideal.mul_mem_mul (mem_nonunits_iff.mpr h.1) (mem_nonunits_iff.mpr h.2)

theorem uniformizer_at_prime {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsMaximal] {π : A} (h : π ∈ p) (h2 : π ∉ p ^ 2) :
    Irreducible (algebraMap A (Localization.AtPrime p) π) := by
  let L := Localization.AtPrime p
  apply irreducible_of_mem_notMem_square
  · change π ∈ (maximalIdeal L).under A
    rwa [IsLocalization.AtPrime.under_maximalIdeal L p]
  · change π ∉ (maximalIdeal L ^ 2).under A
    rwa [IsLocalization.AtPrime.under_maximalIdeal_pow p L 2]

theorem uniformizer_unramified {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Algebra.EssFiniteType A B]
    [Algebra.FormallyUnramified A B] {π : A} (hπ : Irreducible π) :
    Irreducible (algebraMap A B π) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at hπ ⊢
  rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := B), hπ,
    Ideal.map_span, Set.image_singleton]

end ParshinThickness
