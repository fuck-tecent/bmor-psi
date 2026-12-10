import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Transport
import Conjectures.JoshiAbc.AlpogeParshinNodeThickness.Node26Uniformizer
import Mathlib.RingTheory.DedekindDomain.Dvr

open CategoryTheory AlgebraicGeometry

namespace ParshinThickness

theorem equal_after_unit_multipliers {A : Type} [CommRing A] [IsDomain A]
    (P : Ideal A) [P.IsPrime] (a b : A)
    (hab : Associated (algebraMap A (Localization.AtPrime P) a) (algebraMap A _ b)) :
    ∃ c ∉ P, ∃ d ∉ P, c * a = d * b := by
  let L := Localization.AtPrime P
  let g := algebraMap A L
  obtain ⟨u,hu⟩ := hab
  obtain ⟨⟨c,d⟩,hcd⟩ := IsLocalization.surj P.primeCompl (u : L)
  have hc : IsUnit (g c) := hcd ▸ u.isUnit.mul (IsLocalization.map_units L d)
  refine ⟨c, (IsLocalization.AtPrime.isUnit_to_map_iff L P c).mp hc, d, d.property, ?_⟩
  apply FaithfulSMul.algebraMap_injective A L
  change g (c * a) = g ((d : A) * b)
  rw [map_mul, map_mul, ← hcd, ← hu]
  ring

theorem change_uniformizer_of_local_scaling {A : Type} [CommRing A] [IsDedekindDomain A]
    {X : Scheme.{0}} {f : X ⟶ Spec (.of A)} {y : X}
    (scaling : ∀ c b : A, c ∉ (f y).asIdeal → (Node f y b ↔ Node f y (c * b)))
    {m : ℕ} (h : Thick f (f y).asIdeal y m) (τ : A)
    (hτ : τ ∈ (f y).asIdeal) (hτ₂ : τ ∉ (f y).asIdeal ^ 2) : Node f y (τ ^ m) := by
  let P := (f y).asIdeal
  obtain ⟨π,hπ,hπ₂,hn⟩ := h
  have hp : P ≠ ⊥ := by
    intro hp
    have hzero : τ = 0 := (Ideal.mem_bot.mp (hp ▸ hτ : τ ∈ (⊥ : Ideal A)))
    exact hτ₂ (hzero ▸ Ideal.zero_mem _)
  have : P.IsPrime := (f y).isPrime
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹P.IsPrime› hp
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp _
  have ha := IsDiscreteValuationRing.associated_of_irreducible (Localization.AtPrime P)
    (uniformizer_at_prime P hπ hπ₂) (uniformizer_at_prime P hτ hτ₂)
  obtain ⟨c,hc,d,hd,hcd⟩ := equal_after_unit_multipliers P (π ^ m) (τ ^ m)
    (by simpa only [map_pow] using ha.pow_pow (n := m))
  exact (scaling d _ hd).mpr (hcd ▸ (scaling c _ hc).mp hn)

end ParshinThickness
