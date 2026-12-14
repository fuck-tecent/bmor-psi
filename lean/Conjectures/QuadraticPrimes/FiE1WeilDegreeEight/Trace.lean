import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Norm
import Conjectures.QuadraticPrimes.FiE1WeilDegreeEight.Euler
-- Fiber partition adapted from PostgrhPolyaVinogradovBurgessShortChars.WeilLFunction.
namespace FiWeil
noncomputable section
open Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
open Polynomial Finset
open scoped Classical IntermediateField
local instance instGFTrace (p n : ℕ) [Fact p.Prime] : Fintype (GaloisField p n) := Fintype.ofFinite _

def extSum (q k : ℕ) [NeZero q] [Fact q.Prime] (χ' : DirichletCharacter ℂ q)
    (A : (ZMod q)[X]) : ℂ :=
  ∑ x : GaloisField q k, χ' (Algebra.norm (ZMod q) (aeval x A))

lemma trace_ext {q k : ℕ} [NeZero q] (hq : Nat.Prime q) (hk : 1 ≤ k)
    [Fact q.Prime] (χ' : DirichletCharacter ℂ q) (A : (ZMod q)[X]) :
    extSum q k χ' A = traceSum k χ' A := by
  let L := GaloisField q k
  have hval : ∀ (P : (ZMod q)[X]) (x : L), minpoly (ZMod q) x = P →
      χ' (Algebra.norm (ZMod q) (aeval x A)) =
        (qpolyChar χ' A P) ^ (k / P.natDegree) := by
    intro P x hmin
    rw [norm_eval, hmin, GaloisField.finrank q (by omega : k ≠ 0), map_pow]
    rfl
  unfold traceSum
  have hpart : ∀ x ∈ (Finset.univ : Finset L),
      minpoly (ZMod q) x ∈ irredMonicsDividing q k := by
    intro x _
    have hx_int : IsIntegral (ZMod q) x := IsIntegral.of_finite _ _
    rw [mem_irredMonicsDividing hq hk]
    refine ⟨minpoly.monic hx_int, minpoly.irreducible hx_int, ?_⟩
    have hfr := IntermediateField.adjoin.finrank hx_int
    have hmul := Module.finrank_mul_finrank (ZMod q) (ZMod q)⟮x⟯ L
    rw [GaloisField.finrank q (by omega), hfr] at hmul
    exact ⟨Module.finrank (ZMod q)⟮x⟯ L, hmul.symm⟩
  unfold extSum
  dsimp only [L] at hpart ⊢
  rw [← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [mem_irredMonicsDividing hq hk] at hP
  obtain ⟨hPm, hPi, hd⟩ := hP
  obtain ⟨hcard, hmem⟩ := card_aroots_eq_natDegree_of_irred_dvd hq hk hPm hPi hd
  have hflt_eq : (Finset.univ : Finset L).filter (fun x => minpoly (ZMod q) x = P) =
      (P.aroots L).toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    exact hmem x
  have hconst : ∀ x ∈ (Finset.univ : Finset L).filter (fun x => minpoly (ZMod q) x = P),
      χ' (Algebra.norm (ZMod q) (aeval x A)) =
        (qpolyChar χ' A P) ^ (k / P.natDegree) := by
    intro x hx
    exact hval P x (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hflt_eq, hcard, nsmul_eq_mul]

lemma sum_one {q : ℕ} [NeZero q] (hq : Nat.Prime q) [Fact q.Prime]
    (χ : DirichletCharacter ℂ q) (f : (ZMod q)[X]) :
    traceSum 1 χ f = ∑ x : ZMod q, χ (f.eval x) := by
  rw [← trace_ext hq le_rfl]
  unfold extSum
  refine Fintype.sum_equiv (GaloisField.equivZmodP q).toEquiv _ _ fun x => ?_
  congr 1
  let σ := GaloisField.equivZmodP q
  have he : aeval x f = algebraMap (ZMod q) (GaloisField q 1) (f.eval (σ x)) := by
    apply σ.injective
    rw [← aeval_algHom_apply, AlgEquiv.commutes, aeval_def, Algebra.algebraMap_self, eval₂_id]
    rfl
  rw [he, Algebra.norm_algebraMap, GaloisField.finrank q one_ne_zero, pow_one]
  rfl
end
end FiWeil
