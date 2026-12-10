import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Conjectures.Goldbach.FqMonicThreeIrreducibles.PlaneBranchResultant
import Conjectures.Goldbach.FqMonicThreeIrreducibles.PlaneResultantDegree

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem resultantNonzeroOfMonicIrreducible {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (F H : Polynomial R) (hm : F.Monic) (hi : Irreducible F)
    (hn : ¬ F ∣ H) : F.resultant H ≠ 0 := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have him : Irreducible (F.map φ) := (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  have hnd : ¬ (F.map φ) ∣ H.map φ := fun h => hn ((Polynomial.map_dvd_map φ hφ hm).mp h)
  have hc := (him.isCoprime_or_dvd (H.map φ)).resolve_right hnd
  have hres := resultant_ne_zero (F.map φ) (H.map φ) hc
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map] at hres
  intro he
  exact hres (he ▸ φ.map_zero)

theorem planeBezoutOnBranches {k ι : Type*} [Field k] [Fintype k]
    (F H : Polynomial (Polynomial k)) (hm : F.Monic) (hi : Irreducible F)
    (hn : ¬ F ∣ H) (a : ℕ)
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree)
    (hH : ∀ j, H.coeff j ≠ 0 → (H.coeff j).natDegree + j ≤ a)
    (S : k → Finset ι) (y : k → ι → PowerSeries k)
    (hd : ∀ x, Set.InjOn (fun i => PowerSeries.constantCoeff (y x i)) (S x : Set ι))
    (he : ∀ x, ∀ i ∈ S x, (F.map (branchTranslate x)).eval (y x i) = 0) :
    (∑ x : k, ∑ i ∈ S x, ((H.map (branchTranslate x)).eval (y x i)).order) ≤
      (↑(F.natDegree * a) : ℕ∞) := by
  exact (totalBranchOrderLeNatDegree F H hm.ne_zero (resultantNonzeroOfMonicIrreducible F H hm hi hn)
    S y hd he).trans (ENat.natCast_le_natCast.mpr (planeResultantDegree F H a hF hH))

end GoldbachDesk.Hayes
