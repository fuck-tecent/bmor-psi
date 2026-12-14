import Mathlib

namespace Hermite1873

open Polynomial

theorem aeval_int (g : ℤ[X]) (m : ℤ) : aeval (m : ℂ) g = ((g.eval m : ℤ) : ℂ) := by
  rw [aeval_def, eval₂_eq_eval_map, Polynomial.eval_intCast_map]
  simp

/-- `exp 1` is not a root of an integer polynomial with nonzero constant term. -/
theorem complex_exp_one_not_root (q : ℤ[X]) (hq0 : q.eval 0 ≠ 0) :
    aeval (Complex.exp 1) q ≠ 0 := by
  intro hq
  set d := q.natDegree with hd
  let f : ℤ[X] := ∏ k ∈ Finset.range d, (X - C ((k + 1 : ℕ) : ℤ))
  have hf0 : f.eval 0 ≠ 0 := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [zero_sub, neg_ne_zero]
    exact_mod_cast Nat.succ_ne_zero k
  have hfne : f ≠ 0 := (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _).ne_zero
  have hroot : ∀ k ∈ Finset.range d, (((k + 1 : ℕ) : ℂ)) ∈ f.aroots ℂ := by
    intro k hk
    rw [mem_aroots]
    refine ⟨hfne, ?_⟩
    simp only [f, map_prod]
    apply Finset.prod_eq_zero hk
    simp
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set A : ℝ := ∑ k ∈ Finset.range d, |(q.coeff (k + 1) : ℝ)| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (|c|)).const_mul (A * |c|)
  rw [mul_zero] at hlim
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 1 one_pos)
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes
    (n0 + 1 + (eval 0 f).natAbs + 1 + (q.eval 0).natAbs + 1)
  obtain ⟨n, hn, g, -, hg⟩ := hc p (by omega) pp
  set M : ℤ := ∑ k ∈ Finset.range d, q.coeff (k + 1) * g.eval ((k + 1 : ℕ) : ℤ) with hM
  set N : ℤ := q.coeff 0 * n + p * M with hN
  set S1 : ℂ := ∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℂ) * Complex.exp 1 ^ (k + 1) with hS1
  have hsum : S1 + (q.coeff 0 : ℂ) = 0 := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hq
    simpa [zsmul_eq_mul] using hq
  have e1 : ∀ k : ℕ, Complex.exp (((k + 1 : ℕ) : ℂ)) = Complex.exp 1 ^ (k + 1) := fun k => by
    rw [← Complex.exp_nat_mul, mul_one]
  have e2 : ∀ k : ℕ, aeval (((k + 1 : ℕ)) : ℂ) g = ((g.eval ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) :=
    fun k => by
      rw [← aeval_int]
      norm_cast
  have hNeq : (N : ℂ) = -∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℂ) *
      ((n : ℂ) * Complex.exp (((k + 1 : ℕ) : ℂ)) - (p : ℂ) * aeval (((k + 1 : ℕ)) : ℂ) g) := by
    have hR : ∑ k ∈ Finset.range d, (q.coeff (k + 1) : ℂ) *
        ((n : ℂ) * Complex.exp (((k + 1 : ℕ) : ℂ)) - (p : ℂ) * aeval (((k + 1 : ℕ)) : ℂ) g) =
        (n : ℂ) * S1 - (p : ℂ) * (M : ℂ) := by
      rw [hS1, hM, Int.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, e2]
      push_cast
      ring
    rw [hR, hN]
    push_cast
    linear_combination (n : ℂ) * hsum
  have hbound : ‖(N : ℂ)‖ ≤ A * (c ^ p / ((p - 1).factorial : ℝ)) := by
    rw [hNeq, norm_neg, hA, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_mul, Complex.norm_intCast]
    have h := hg (hroot k hk)
    simp only [zsmul_eq_mul, nsmul_eq_mul] at h
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel pp.one_le
  have hcp : c ^ p ≤ |c| * |c| ^ (p - 1) := by
    calc c ^ p ≤ |c ^ p| := le_abs_self _
      _ = |c| ^ (p - 1 + 1) := by rw [abs_pow, hp1]
      _ = |c| * |c| ^ (p - 1) := by rw [pow_succ']
  have hfac : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hsmall : ‖(N : ℂ)‖ < 1 := by
    have h1 := hn0 (p - 1) (by omega)
    have h2 : A * (c ^ p / ((p - 1).factorial : ℝ)) ≤
        A * |c| * (|c| ^ (p - 1) / ((p - 1).factorial : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcp hfac.le) hA0
      calc A * (c ^ p / ((p - 1).factorial : ℝ)) ≤ _ := h3
        _ = A * |c| * (|c| ^ (p - 1) / ((p - 1).factorial : ℝ)) := by ring
    exact lt_of_le_of_lt (hbound.trans h2) h1
  have hN0 : N = 0 := by
    rw [Complex.norm_intCast] at hsmall
    have : |N| < 1 := by exact_mod_cast hsmall
    exact Int.abs_lt_one_iff.mp this
  have hdvd : (p : ℤ) ∣ q.coeff 0 * n := by
    refine ⟨-M, ?_⟩
    rw [hN] at hN0
    linarith
  rcases (Nat.prime_iff_prime_int.mp pp).dvd_or_dvd hdvd with h | h
  · rw [coeff_zero_eq_eval_zero] at h
    have h' := Nat.le_of_dvd (Int.natAbs_pos.mpr hq0) (Int.natCast_dvd.mp h)
    omega
  · exact hn h

end Hermite1873

open Polynomial in
theorem Conjectures.Goldbach.Hermite1873TranscendenceOfE : (letI := Classical.propDecidable;
Transcendental ℚ (Real.exp 1)) := by
  intro halg
  have hZ : IsAlgebraic ℤ (Real.exp 1) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr halg
  obtain ⟨q, hq0, hq⟩ := hZ
  obtain ⟨q', hq', hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 0
  have hq'0 : q'.eval 0 ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  have hq'e : aeval (Real.exp 1) q' = 0 := by
    rw [hq', map_mul, map_pow] at hq
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (pow_ne_zero _ (by simp))
    · exact h
  apply Hermite1873.complex_exp_one_not_root q' hq'0
  have h := aeval_algebraMap_apply ℂ (Real.exp 1) q'
  rw [hq'e] at h
  simpa using h

