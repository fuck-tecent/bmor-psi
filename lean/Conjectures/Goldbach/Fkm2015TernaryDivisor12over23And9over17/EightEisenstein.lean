import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightIdentities
import Mathlib.FieldTheory.Minpoly.Field

/-!
# The two Eisenstein obstructions

This generalizes the monomial Eisenstein argument in
Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred to a nonzero
multiple of the variable and the minimal-polynomial argument in the
team's FriedlanderIwaniec1985Tau3Ap58over115.SixEisenstein to any exponent.
-/

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DifferentialIrred.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/


noncomputable section

namespace Dwork.FKM.Reduction

variable {k : Type*} [Field k]

theorem irreducible_monomial {n : ℕ} (hn : 2 ≤ n) {c : k} (hc : c ≠ 0) :
    Irreducible (Polynomial.X ^ n -
      Polynomial.C (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C c) *
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X) :
          Polynomial (FractionRing (Polynomial k))) := by
  let f : Polynomial (Polynomial k) :=
    Polynomial.X ^ n - Polynomial.C (Polynomial.C c * Polynomial.X)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hf_natDeg : f.natDegree = n := by simp [f, -map_mul]
  let P : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hlead : f.leadingCoeff ∉ P := by
    rw [hf_monic.leadingCoeff, Ideal.mem_span_singleton]
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp at hdeg
  have hcoeff : ∀ m : ℕ, (m : WithBot ℕ) < f.degree → f.coeff m ∈ P := by
    intro m hm
    have hmlt : m < n := by
      rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_natDeg] at hm
      exact_mod_cast hm
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      show m ≠ n by omega, ↓reduceIte, zero_sub]
    by_cases hm0 : m = 0
    · subst hm0; simp [P, Ideal.mem_span_singleton]
    · simp [hm0]
  have hdeg0 : 0 < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_natDeg]
    exact_mod_cast (show 0 < n by omega)
  have h0_not_sq : f.coeff 0 ∉ P ^ 2 := by
    have hc0 : f.coeff 0 = -(Polynomial.C c * Polynomial.X) := by
      simp [f, show (0 : ℕ) ≠ n by omega]
    rw [hc0, Ideal.neg_mem_iff, show P ^ 2 = Ideal.span {Polynomial.X ^ 2} by
      simp [P, Ideal.span_singleton_pow], Ideal.mem_span_singleton]
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) Polynomial.X_ne_zero)
    simp [hc] at hdeg
  have hf_irred : Irreducible f :=
    Polynomial.irreducible_of_eisenstein_criterion hP_prime hlead hcoeff hdeg0 h0_not_sq
      hf_monic.isPrimitive
  have hmap_irred :=
    (hf_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial k))).mp hf_irred
  simpa [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    using hmap_irred

theorem dim_ge {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (T : Module.End K (Fin 8 → K)) (W : Submodule K (Fin 8 → K)) (hb : W ≠ ⊥)
    (hstab : ∀ w ∈ W, T w ∈ W) {a s : K} (hs : s ≠ 0)
    (hpow : ∀ w ∈ W, (T ^ n) w = (s ^ n * a) • w)
    (hi : Irreducible (Polynomial.X ^ n - Polynomial.C a)) :
    n ≤ Module.finrank K W := by
  let L : Module.End K W := s⁻¹ • T.restrict hstab
  have hL : L ^ n = a • (1 : Module.End K W) := by
    unfold L
    rw [smul_pow, Module.End.pow_restrict]
    refine LinearMap.ext fun w => Subtype.ext ?_
    change (s⁻¹)^n • (T ^ n) w.1 = a • w.1
    rw [hpow w.1 w.2, smul_smul, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hs)]
  have : Nontrivial W := by
    obtain ⟨x,hx,hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    exact ⟨⟨⟨x,hx⟩, 0, fun h => hxn (congrArg Subtype.val h)⟩⟩
  let f : Polynomial K := Polynomial.X ^ n - Polynomial.C a
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have heval : Polynomial.aeval L f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hL]
    rw [Algebra.algebraMap_eq_smul_one, sub_self]
  have hmin : f = minpoly K L := minpoly.eq_of_irreducible_of_monic hi heval hm
  have hd : f ∣ L.charpoly := by rw [hmin]; exact LinearMap.minpoly_dvd_charpoly L
  have hle := Polynomial.natDegree_le_of_dvd hd L.charpoly_monic.ne_zero
  rw [LinearMap.charpoly_natDegree, show f.natDegree = n by simp [f]] at hle
  exact hle

end Dwork.FKM.Reduction
