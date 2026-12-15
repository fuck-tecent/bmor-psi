import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

namespace Fermat519.RealNine
open NumberField Polynomial Module
variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

private noncomputable def shifted : ℤ[X] :=
  X^9+19*X^8+152*X^7+665*X^6+1729*X^5+2717*X^4+2508*X^3+1254*X^2+285*X+19

theorem g_irreducible_Z : Irreducible (g (X : ℤ[X])) := by
  apply (MulEquiv.irreducible_iff (taylorEquiv (2:ℤ))).mp
  have hs : taylorEquiv (2:ℤ) (g X) = shifted := by
    have hx : taylorEquiv (2:ℤ) X = X+2 := by
      change (taylor (2:ℤ)) X = X+2
      rw [taylor_X,map_ofNat]
    simp only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,hx,shifted]
    ring
  rw [hs]
  have hm : shifted.Monic := by unfold shifted; monicity!
  have hd : shifted.natDegree = 9 := by unfold shifted; compute_degree!
  have hp : (Ideal.span {(19:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (19:ℤ)≠0)).mpr (by norm_num)
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [coe_lt_degree,hd] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;>
      norm_num [shifted,coeff_add,coeff_X_pow,coeff_mul_X_pow,coeff_mul_X,coeff_X]
  · rw [←natDegree_pos_iff_degree_pos,hd]; decide
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [shifted,coeff_add,coeff_X_pow,coeff_mul_X_pow,coeff_mul_X,coeff_X]

theorem g_irreducible_Q : Irreducible (g (X : ℚ[X])) := by
  have hm : (g (X : ℤ[X])).Monic := by unfold g; monicity!
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp g_irreducible_Z
  simpa only [g,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_ofNat] using h

theorem minpoly_g (ht : g t = 0) : minpoly ℚ (t:K) = g (X:ℚ[X]) := by
  apply (minpoly.eq_of_irreducible_of_monic g_irreducible_Q _ _).symm
  · simp only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,aeval_X]
    have h := congrArg (algebraMap (𝓞 K) K) ht
    simp only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] at h
    exact h
  · unfold g; monicity!

theorem adjoin_t (hd : finrank ℚ K = 9) (ht : g t = 0) :
    Algebra.adjoin ℚ ({algebraMap (𝓞 K) K t} : Set K) = ⊤ := by
  change Algebra.adjoin ℚ ({(t:K)} : Set K) = ⊤
  apply Algebra.adjoin_eq_top_of_primitive_element (IsIntegral.of_finite ℚ (t:K)).isAlgebraic
  rw [Field.primitive_element_iff_minpoly_natDegree_eq,minpoly_g ht,hd]
  unfold g; compute_degree!

end Fermat519.RealNine
