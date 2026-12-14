import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of AxiomMath.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Hecke/EulerProducts/RayCharacterFiniteCorrection.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathIdealFiniteEulerCorrection : (by
  exact ∀ (K : Type) [Field K] [NumberField K]
      (w : Ideal (NumberField.RingOfIntegers K) → ℂ), (∀ I, ‖w I‖ ≤ 1) →
      ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)),
      let E := fun s : ℂ => ∏ P ∈ S, (1 - w P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
      Differentiable ℂ E ∧ ∀ s : ℂ, 0 < s.re → E s ≠ 0) := by
  intro K _ _ w hw S E
  have hn (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
      1 < Ideal.absNorm P.asIdeal := by
    have hpos : 0 < Ideal.absNorm P.asIdeal := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)
    exact lt_of_le_of_ne hpos (fun h => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h.symm))
  constructor
  · apply Differentiable.fun_finsetProd
    intro P _
    have hP : (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn P)))
    exact (differentiable_const 1).sub (((differentiable_id.neg).const_cpow (Or.inl hP)).const_mul _)
  · intro s hs
    apply Finset.prod_ne_zero_iff.mpr
    intro P _
    have hP := hn P
    have hpow : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hP) (neg_neg_of_pos hs)
    have hprod : ‖w P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans_lt hpow
    intro hz
    have heq := (sub_eq_zero.mp hz).symm
    rw [heq, norm_one] at hprod
    exact (lt_irrefl 1) hprod
