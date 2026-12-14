import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIExtendedFourier

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Extended Type I Assembly for Box Primes

This module combines the Fourier and divisor bounds from `TypeIExtendedFourier.lean`
with `halfRoot_expSum_l2_bound` from `TypeIExtended.lean` to prove
`dyadic_boxPrimeCount_typeI_bound` and `boxPrimeCount_typeI_extended`.
-/

section DyadicExtendedTypeI

private lemma dyadic_fourier_per_r_bound {X D₀ : ℕ}
    (hX : 100000 ≤ X) (hD₀ : 1 ≤ D₀) {r : ℕ} (hr : r ∈ Finset.Icc 1 D₀) :
    let N := (boxP2 X) ^ 2
    let Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
    32 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * Real.sqrt log2D *
      (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
      Real.sqrt ((Nat.divisors r).card : ℝ) := by
  intro N Dset log2D
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog2D_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have h1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast h2D0_ge1
    linarith [Real.log_nonneg h1]
  have hN_ge1 : 1 ≤ N := by
    have hp := box_params_ge hX
    have : 4 ≤ boxP2 X := le_trans hp.1 hp.2.1
    dsimp only [N]; nlinarith
  rw [Finset.mem_Icc] at hr
  set Pset := Dset.sigma (fun d => negOneSqRoots d)
  have hsig : (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
      ‖∑ n ∈ Finset.Icc 1 N,
        boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) =
      ∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
        boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ := by
    rw [Finset.sum_sigma]
  rw [hsig]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Pset (fun _ => (1 : ℝ))
    (fun p => ‖∑ n ∈ Finset.Icc 1 N,
      boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hPcard : (Pset.card : ℝ) ≤ 2 * (D₀ : ℝ) * log2D := by
    have hc : (Pset.card : ℝ) = ∑ d ∈ Dset, (rho d : ℝ) := by
      dsimp only [Pset]; rw [Finset.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro d _; rw [card_negOneSqRoots_eq_rho]
    rw [hc]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun d => D₀ ≤ d) (oddSqfModuli (2 * D₀)))
      (f := fun d => (rho d : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    have hbd := sum_rho_oddSqf_le h2D0_ge1
    have h2 : ((2 * D₀ : ℕ) : ℝ) = 2 * (D₀ : ℝ) := by push_cast; ring
    dsimp only [Dset, log2D]
    calc (∑ d ∈ (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d), (rho d : ℝ))
        ≤ ((2 * D₀ : ℕ) : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) := hsub.trans hbd
      _ = 2 * (D₀ : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) := by rw [h2]
  have hl2 : (∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
        boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) ≤
      500 * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
        (((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors r).card : ℝ)) *
        ((boxPrimes X).card : ℝ) := by
    have hraw := halfRoot_expSum_l2_bound hD₀ hN_ge1 hr.1 (boxPrimeSqInd X)
    rw [sum_norm_sq_boxPrimeSqInd] at hraw
    rw [show (∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
        boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2) =
        ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d, ‖∑ n ∈ Finset.Icc 1 N,
          boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ ^ 2 from
      Finset.sum_sigma _ _ _]
    exact hraw
  have hfac_sq : ((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) ≤
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have h4N : 4 * (N : ℝ) + 4 ≤ 9 * (N : ℝ) := by linarith
    have hsq1 : (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) ^ 2 = 9 * (N : ℝ) * (r : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (Nat.cast_nonneg r)]; ring
    have hsq2 : (6 * Real.sqrt (D₀ : ℝ)) ^ 2 = 36 * (D₀ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D₀)]; ring
    have hcross : 0 ≤ 2 * (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) * (6 * Real.sqrt (D₀ : ℝ)) := by
      positivity
    nlinarith [show (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 =
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) ^ 2 +
      2 * (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ)) * (6 * Real.sqrt (D₀ : ℝ)) +
      (6 * Real.sqrt (D₀ : ℝ)) ^ 2 by ring]
  have hsum_sq_le : (∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
      boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖) ^ 2 ≤
      (32 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * Real.sqrt log2D *
        (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) ^ 2 := by
    have hprod := mul_le_mul hPcard hl2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    have h1 : (2 * (D₀ : ℝ) * log2D) *
        (500 * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
          (((4 * (N : ℝ) + 4) * (r : ℝ) + 32 * (D₀ : ℝ)) * ((Nat.divisors r).card : ℝ)) *
          ((boxPrimes X).card : ℝ)) ≤
        1024 * ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * log2D *
          (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 *
          ((Nat.divisors r).card : ℝ) := by
      have ha : 0 ≤ ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * log2D *
          (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 * ((Nat.divisors r).card : ℝ) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hfac_sq ha
      nlinarith [mul_nonneg ha (sq_nonneg (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)))]
    have hrhs_sq : (32 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * Real.sqrt log2D *
        (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) ^ 2 =
        1024 * ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * log2D *
          (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ^ 2 *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) ^ 2 *
          ((Nat.divisors r).card : ℝ) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hrhs_sq]
    exact (hcs.trans hprod).trans h1
  have hlhs_nn : 0 ≤ ∑ p ∈ Pset, ‖∑ n ∈ Finset.Icc 1 N,
      boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot p.1 p.2 : ℝ) / (p.1 : ℝ)))‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hrhs_nn : 0 ≤ 32 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * Real.sqrt log2D *
      (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
      Real.sqrt ((Nat.divisors r).card : ℝ) := by positivity
  nlinarith

private lemma dyadic_fourier_r_sum_bound {N D₀ L : ℕ}
    (hD₀ : 1 ≤ D₀) (hL : 1 ≤ L) :
    let H₀ := max 1 (D₀ / L)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    let w : ℕ → ℝ := fun r =>
      ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
    (∑ r ∈ Finset.Icc 1 D₀, w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
      (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
      Real.sqrt ((Nat.divisors r).card : ℝ)) ≤
    30 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
      (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 2 := by
  intro H₀ log2D w
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog2D_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have h1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast h2D0_ge1
    linarith [Real.log_nonneg h1]
  have hH0_ge1 : 1 ≤ H₀ := le_max_left 1 (D₀ / L)
  have hH0_le_D0 : H₀ ≤ D₀ := max_le hD₀ (Nat.div_le_self D₀ L)
  have hD0_div_L : (D₀ : ℝ) / (L : ℝ) ≤ 2 * (H₀ : ℝ) := by
    have h1 : D₀ < (D₀ / L + 1) * L := by
      have hrem := Nat.mod_lt D₀ (by omega : 0 < L)
      have hdiv := Nat.div_add_mod D₀ L
      nlinarith
    have h2 : (D₀ : ℝ) ≤ ((D₀ / L : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) := by
      have : (D₀ : ℝ) < (((D₀ / L + 1) * L : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    have h3 : ((D₀ / L : ℕ) : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast le_max_right 1 (D₀ / L)
    have h4 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0_ge1
    rw [div_le_iff₀ hL_pos]; nlinarith
  have hsplit : Finset.Icc 1 D₀ = Finset.Icc 1 H₀ ∪ Finset.Icc (H₀ + 1) D₀ := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H₀) (Finset.Icc (H₀ + 1) D₀) := by
    rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hlogH0 : Real.log (H₀ : ℝ) + 1 ≤ log2D := by
    dsimp only [log2D]
    have hle : (H₀ : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : H₀ ≤ 2 * D₀)
    linarith [Real.log_le_log (by exact_mod_cast hH0_ge1) hle]
  have hlogD0 : Real.log (D₀ : ℝ) + 1 ≤ log2D := by
    dsimp only [log2D]
    have hle : (D₀ : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : D₀ ≤ 2 * D₀)
    linarith [Real.log_le_log hD0_pos hle]
  have hr_lo : (∑ r ∈ Finset.Icc 1 H₀, w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) ≤
      6 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 2 := by
    set B₀ : ℝ := 3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)
    have hB0_nn : 0 ≤ B₀ := by positivity
    have hpt_lo : ∀ r ∈ Finset.Icc 1 H₀,
        w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
          Real.sqrt ((Nat.divisors r).card : ℝ) ≤
        B₀ * (Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ) +
          ((N : ℝ) / (D₀ : ℝ)) * Real.sqrt ((Nat.divisors r).card : ℝ)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
      have hw_le : w r ≤ 1 / (r : ℝ) := by
        have hmin : min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) ≤ (L : ℝ) := min_le_left _ _
        have hmin_nn : 0 ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := le_min (by positivity) (by positivity)
        dsimp only [w]
        calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
            ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn hmin 2) (by positivity)
          _ = 1 / (r : ℝ) := by field_simp
      have hB_le : 3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ) ≤ B₀ := by
        dsimp only [B₀]
        rw [Real.sqrt_mul (Nat.cast_nonneg N)]
        have hsq : Real.sqrt (r : ℝ) ≤ Real.sqrt (H₀ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hr.2)
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      have h1 : w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ≤ 1 / (r : ℝ) + (N : ℝ) / (D₀ : ℝ) := by
        have ha := mul_le_mul_of_nonneg_right hw_le (by positivity : 0 ≤ 1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ))
        have hb : (1 / (r : ℝ)) * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) = 1 / (r : ℝ) + (N : ℝ) / (D₀ : ℝ) := by
          field_simp
        linarith
      have h2 := mul_le_mul h1 hB_le (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg ((Nat.divisors r).card : ℝ))
      linarith only [h3, show ((1 : ℝ) / (r : ℝ) + (N : ℝ) / (D₀ : ℝ)) * B₀ *
          Real.sqrt ((Nat.divisors r).card : ℝ) =
          B₀ * (Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ) +
            ((N : ℝ) / (D₀ : ℝ)) * Real.sqrt ((Nat.divisors r).card : ℝ)) by ring]
    calc _ ≤ ∑ r ∈ Finset.Icc 1 H₀, B₀ * (Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ) +
          ((N : ℝ) / (D₀ : ℝ)) * Real.sqrt ((Nat.divisors r).card : ℝ)) :=
          Finset.sum_le_sum hpt_lo
      _ = B₀ * ((∑ r ∈ Finset.Icc 1 H₀, Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ)) +
          ((N : ℝ) / (D₀ : ℝ)) * ∑ r ∈ Finset.Icc 1 H₀, Real.sqrt ((Nat.divisors r).card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ B₀ * (log2D ^ 2 + ((N : ℝ) / (D₀ : ℝ)) * ((H₀ : ℝ) * log2D)) := by
          apply mul_le_mul_of_nonneg_left _ hB0_nn
          have hs1 : (∑ r ∈ Finset.Icc 1 H₀, Real.sqrt ((Nat.divisors r).card : ℝ) / (r : ℝ)) ≤ log2D ^ 2 :=
            (sum_sqrt_tau_div_h_le hH0_ge1).trans
              (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hH0_ge1 : (1 : ℝ) ≤ (H₀ : ℝ))]) hlogH0 2)
          have hs2 : (∑ r ∈ Finset.Icc 1 H₀, Real.sqrt ((Nat.divisors r).card : ℝ)) ≤ (H₀ : ℝ) * log2D :=
            (sum_sqrt_tau_le hH0_ge1).trans (mul_le_mul_of_nonneg_left hlogH0 (Nat.cast_nonneg H₀))
          nlinarith [show (0 : ℝ) ≤ (N : ℝ) / (D₀ : ℝ) by positivity]
      _ ≤ 6 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 2 := by
          have hB6 : B₀ ≤ 6 * (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) := by
            dsimp only [B₀]; linarith [Real.sqrt_nonneg ((N : ℝ) * (H₀ : ℝ))]
          have hlog_sq : log2D ≤ log2D ^ 2 := by nlinarith
          have hpar : log2D ^ 2 + ((N : ℝ) / (D₀ : ℝ)) * ((H₀ : ℝ) * log2D) ≤
              (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * log2D ^ 2 := by
            have h1 : ((N : ℝ) / (D₀ : ℝ)) * ((H₀ : ℝ) * log2D) = ((N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) * log2D := by ring
            rw [h1]; nlinarith [show (0 : ℝ) ≤ (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) by positivity]
          have hmul := mul_le_mul hB6 hpar (by positivity) (by positivity)
          linarith
  have hr_hi : (∑ r ∈ Finset.Icc (H₀ + 1) D₀, w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) ≤
      24 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D := by
    have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast hH0_ge1
    have hpt_hi : ∀ r ∈ Finset.Icc (H₀ + 1) D₀,
        w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
          Real.sqrt ((Nat.divisors r).card : ℝ) ≤
        4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) +
           6 * Real.sqrt (D₀ : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hH0_le_r : (H₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : H₀ ≤ r)
      have hw_le : w r ≤ (4 * (H₀ : ℝ) ^ 2) / ((r : ℝ) ^ 3) := by
        have hmin : min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) ≤ (D₀ : ℝ) / (r : ℝ) := min_le_right _ _
        have hmin_nn : 0 ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := le_min (by positivity) (by positivity)
        have hdl : ((D₀ : ℝ) / (L : ℝ)) ^ 2 ≤ 4 * (H₀ : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hD0_div_L 2; linarith
        dsimp only [w]
        calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
            ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * ((D₀ : ℝ) / (r : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn hmin 2) (by positivity)
          _ = ((D₀ : ℝ) / (L : ℝ)) ^ 2 / ((r : ℝ) ^ 3) := by ring
          _ ≤ (4 * (H₀ : ℝ) ^ 2) / ((r : ℝ) ^ 3) := div_le_div_of_nonneg_right hdl (by positivity)
      have hinv_r : 1 / (r : ℝ) ≤ 1 / (H₀ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hH0_pos hH0_le_r
      have h1 : w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) ≤
          4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) / ((r : ℝ) ^ 2) := by
        have ha := mul_le_mul_of_nonneg_right hw_le (by positivity : 0 ≤ 1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ))
        have hb : (4 * (H₀ : ℝ) ^ 2 / ((r : ℝ) ^ 3)) * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) =
            4 * (H₀ : ℝ) ^ 2 * (1 / (r : ℝ) + (N : ℝ) / (D₀ : ℝ)) / ((r : ℝ) ^ 2) := by field_simp
        have hc : 4 * (H₀ : ℝ) ^ 2 * (1 / (r : ℝ) + (N : ℝ) / (D₀ : ℝ)) / ((r : ℝ) ^ 2) ≤
            4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) / ((r : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)))
        (Real.sqrt_nonneg ((Nat.divisors r).card : ℝ))
      have hsq_r : Real.sqrt (r : ℝ) / ((r : ℝ) ^ 2) = 1 / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
        have hsr_ne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
        field_simp; nlinarith
      have heq : 4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) / ((r : ℝ) ^ 2) *
          (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
          Real.sqrt ((Nat.divisors r).card : ℝ) =
          4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
            (3 * Real.sqrt (N : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) +
             6 * Real.sqrt (D₀ : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) := by
        calc _ = 4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
              (3 * Real.sqrt (N : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) * (Real.sqrt (r : ℝ) / ((r : ℝ) ^ 2))) +
               6 * Real.sqrt (D₀ : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) := by ring
          _ = _ := by rw [hsq_r]; ring
      linarith only [hmul, heq]
    calc _ ≤ 4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
              Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) +
           6 * Real.sqrt (D₀ : ℝ) * (∑ r ∈ Finset.Icc (H₀ + 1) D₀,
              Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) := by
          rw [Finset.mul_sum]
          have h1 : ∀ r ∈ Finset.Icc (H₀ + 1) D₀,
              4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
                (3 * Real.sqrt (N : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) +
                 6 * Real.sqrt (D₀ : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) =
              (4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ))) *
                (3 * Real.sqrt (N : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)))) +
              (4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ))) *
                (6 * Real.sqrt (D₀ : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) := by
            intro r _; ring
          calc _ ≤ ∑ r ∈ Finset.Icc (H₀ + 1) D₀,
                4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
                  (3 * Real.sqrt (N : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) +
                   6 * Real.sqrt (D₀ : ℝ) * (Real.sqrt ((Nat.divisors r).card : ℝ) / ((r : ℝ) ^ 2))) :=
                Finset.sum_le_sum hpt_hi
            _ = _ := by
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
      _ ≤ 4 * (H₀ : ℝ) ^ 2 * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt (N : ℝ) * (log2D / Real.sqrt (H₀ : ℝ)) +
           6 * Real.sqrt (D₀ : ℝ) * (log2D / (H₀ : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have ht1 := (sum_sqrt_tau_div_h32_tail_le hH0_ge1 hD₀).trans
            (div_le_div_of_nonneg_right hlogD0 (Real.sqrt_nonneg _))
          have ht2 := (sum_sqrt_tau_div_h2_tail_le hH0_ge1 hD₀).trans
            (div_le_div_of_nonneg_right hlogD0 (Nat.cast_nonneg _))
          exact add_le_add
            (mul_le_mul_of_nonneg_left ht1 (by positivity))
            (mul_le_mul_of_nonneg_left ht2 (by positivity))
      _ = 4 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) * log2D := by
          have hH0_ne : (H₀ : ℝ) ≠ 0 := hH0_pos.ne'
          have hsr_ne : Real.sqrt (H₀ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hH0_pos).ne'
          have hsq : (H₀ : ℝ) / Real.sqrt (H₀ : ℝ) = Real.sqrt (H₀ : ℝ) := by
            rw [div_eq_iff hsr_ne, Real.mul_self_sqrt hH0_pos.le]
          have hfac1 : (H₀ : ℝ) * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ)) = 1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) := by
            field_simp
          have hfac2 : (H₀ : ℝ) * (3 * Real.sqrt (N : ℝ) * (log2D / Real.sqrt (H₀ : ℝ)) +
              6 * Real.sqrt (D₀ : ℝ) * (log2D / (H₀ : ℝ))) =
              (3 * (Real.sqrt (N : ℝ) * Real.sqrt (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ)) * log2D := by
            calc _ = 3 * Real.sqrt (N : ℝ) * ((H₀ : ℝ) / Real.sqrt (H₀ : ℝ)) * log2D +
                  6 * Real.sqrt (D₀ : ℝ) * ((H₀ : ℝ) / (H₀ : ℝ)) * log2D := by ring
              _ = 3 * Real.sqrt (N : ℝ) * Real.sqrt (H₀ : ℝ) * log2D +
                  6 * Real.sqrt (D₀ : ℝ) * 1 * log2D := by rw [hsq, div_self hH0_ne]
              _ = _ := by ring
          rw [Real.sqrt_mul (Nat.cast_nonneg N)]
          calc _ = 4 * ((H₀ : ℝ) * (1 / (H₀ : ℝ) + (N : ℝ) / (D₀ : ℝ))) *
                ((H₀ : ℝ) * (3 * Real.sqrt (N : ℝ) * (log2D / Real.sqrt (H₀ : ℝ)) +
                  6 * Real.sqrt (D₀ : ℝ) * (log2D / (H₀ : ℝ)))) := by ring
            _ = _ := by rw [hfac1, hfac2]; ring
      _ ≤ 24 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D := by
          have h1 : 3 * Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + 6 * Real.sqrt (D₀ : ℝ) ≤
              6 * (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) := by
            linarith only [Real.sqrt_nonneg ((N : ℝ) * (H₀ : ℝ))]
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)))
          have hmul2 := mul_le_mul_of_nonneg_right hmul (by linarith only [hlog2D_ge1] : 0 ≤ log2D)
          linarith only [hmul2]
  have hsum_r : (∑ r ∈ Finset.Icc 1 D₀, w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) ≤
      30 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 2 := by
    rw [hsplit, Finset.sum_union hdisj]
    have hlog_sq : log2D ≤ log2D ^ 2 := by nlinarith only [hlog2D_ge1]
    have hhi2 : 24 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ≤
        24 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    linarith only [hr_lo, hr_hi, hhi2]
  exact hsum_r

private lemma dyadic_fourier_l2_sum_bound {X D₀ L : ℕ}
    (hX : 100000 ≤ X) (hD₀ : 1 ≤ D₀) (hL : 1 ≤ L) :
    let N := (boxP2 X) ^ 2
    let Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
    let H₀ := max 1 (D₀ / L)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    let w : ℕ → ℝ := fun r =>
      ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
    (∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
      1000 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
        (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 := by
  intro N Dset H₀ log2D w
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog2D_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have h1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast h2D0_ge1
    linarith [Real.log_nonneg h1]
  have hw_nn : ∀ r : ℕ, 0 ≤ w r := fun r => by dsimp only [w]; positivity
  set C₀ : ℝ := 32 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) * Real.sqrt log2D
  have hC0_nn : 0 ≤ C₀ := by positivity
  have hstep : (∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
      C₀ * (∑ r ∈ Finset.Icc 1 D₀, w r * (1 + (r : ℝ) * (N : ℝ) / (D₀ : ℝ)) *
        (3 * Real.sqrt (N : ℝ) * Real.sqrt (r : ℝ) + 6 * Real.sqrt (D₀ : ℝ)) *
        Real.sqrt ((Nat.divisors r).card : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    have h1 := mul_le_mul_of_nonneg_left (dyadic_fourier_per_r_bound hX hD₀ hr) (hw_nn r)
    dsimp only [C₀] at *; linarith only [h1]
  have hsum_r := dyadic_fourier_r_sum_bound (N := N) hD₀ hL
  have hsq_log : Real.sqrt log2D ≤ log2D := by
    have h1 : Real.sqrt log2D ^ 2 = log2D := Real.sq_sqrt (by linarith only [hlog2D_ge1])
    nlinarith only [h1, hlog2D_ge1, Real.sqrt_nonneg log2D]
  calc _ ≤ C₀ * (30 * (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 2) :=
        hstep.trans (mul_le_mul_of_nonneg_left hsum_r hC0_nn)
    _ = 960 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
          (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * (Real.sqrt log2D * log2D ^ 2) := by
        dsimp only [C₀]; ring
    _ ≤ 1000 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
          (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
          (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 := by
        have h1 : Real.sqrt log2D * log2D ^ 2 ≤ log2D ^ 3 := by
          have := mul_le_mul_of_nonneg_right hsq_log (sq_nonneg log2D)
          linarith only [this, show log2D * log2D ^ 2 = log2D ^ 3 by ring]
        have hbase : 0 ≤ Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
            (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) := by positivity
        have h2 := mul_le_mul_of_nonneg_left h1 hbase
        have h3 : 0 ≤ Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
            (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
            (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 := by positivity
        linarith only [h2, h3]


/-- Elementary bound `sum_{p in boxPrimes X} 1 / p <= 3` for `X >= 100000`. -/
lemma sum_inv_boxPrimes_le_three {X : ℕ} (hX : 100000 ≤ X) :
    (∑ p ∈ boxPrimes X, (1 : ℝ) / (p : ℝ)) ≤ 3 := by
  have hp1_ge4 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hp1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hcard_le : (boxPrimes X).card ≤ boxP2 X := by
    have hsub : boxPrimes X ⊆ Finset.Icc 1 (boxP2 X) := by
      intro p hp
      have hp' := mem_boxPrimes_iff.mp hp
      have hpI := Finset.mem_Icc.mp hp'.1
      exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, hpI.2⟩
    calc (boxPrimes X).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
      _ = boxP2 X := by rw [Nat.card_Icc]; omega
  have hp2_le : boxP2 X ≤ 3 * boxP1 X := by
    unfold boxP1 at hp1_ge4 ⊢; unfold boxP2; omega
  calc (∑ p ∈ boxPrimes X, (1 : ℝ) / (p : ℝ))
      ≤ ∑ _p ∈ boxPrimes X, (1 : ℝ) / (boxP1 X : ℝ) := by
        apply Finset.sum_le_sum; intro p hp
        have hp' := mem_boxPrimes_iff.mp hp
        have hge : (boxP1 X : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp'.1).1
        exact div_le_div_of_nonneg_left (by norm_num) hp1_pos hge
    _ = ((boxPrimes X).card : ℝ) / (boxP1 X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (3 * (boxP1 X : ℝ)) / (boxP1 X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hp1_pos.le
        exact_mod_cast (hcard_le.trans hp2_le)
    _ = 3 := by field_simp

/-- Bound for the `p | d` bad-prime sum over `oddSqfModuli D`:
    both `countEvenCong` + main term and `rho d * |{p | d}|`. -/
lemma sum_bad_prime_oddSqf_le {X D : ℕ} (hX : 100000 ≤ X) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
        ((countEvenCong (p ^ 2) d (boxK X) : ℝ) +
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      3 * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        9 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 ∧
    (∑ d ∈ oddSqfModuli D,
      (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) ≤
      6 * (D : ℝ) * (Real.log (D : ℝ) + 1) := by
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    linarith
  have hp1_ge4 := (box_params_ge hX).1
  -- Per-prime helper on `(oddSqfModuli D).filter (p | .)`
  have hper_p : ∀ p ∈ boxPrimes X,
      (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ)) ≤
        (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) ∧
      (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ)) ≤
        2 * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) ∧
      (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) ≤
        (Real.log (D : ℝ) + 1) ^ 2 ∧
      (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
        2 * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
    intro p hp
    have hp_pr := (mem_boxPrimes_iff.mp hp).2
    have hp_pos : 0 < p := hp_pr.pos
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    by_cases hpD : p ≤ D
    · have hDp_ge1 : 1 ≤ D / p := Nat.div_pos hpD hp_pos
      have himg_sub : ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p) ⊆
          oddSqfModuli (D / p) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
        simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd ⊢
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.2) hp_pos, Nat.div_le_div_right hd.1.1.2⟩,
          ?_, ?_⟩
        · rcases hd.2 with ⟨r, rfl⟩
          rw [Nat.mul_div_right r hp_pos]; exact (Nat.odd_mul.mp hd.1.2.1).2
        · rcases hd.2 with ⟨r, rfl⟩
          rw [Nat.mul_div_right r hp_pos]; exact hd.1.2.2.squarefree_of_dvd (dvd_mul_left r p)
      have hinj : Set.InjOn (fun d : ℕ => d / p)
          (((oddSqfModuli D).filter (fun d => p ∣ d) : Finset ℕ) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
      have hlogDp_le : Real.log ((D / p : ℕ) : ℝ) + 1 ≤ Real.log (D : ℝ) + 1 := by
        have h1 : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.div_le_self D p
        linarith [Real.log_le_log (by exact_mod_cast hDp_ge1) h1]
      have hDp_le : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos_r]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le D p)
      have hrho_le2 : ∀ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (rho d : ℝ) ≤ 2 * (rho (d / p) : ℝ) := by
        intro d hd
        simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd
        have hcop : Nat.Coprime p (d / p) := by
          rw [hp_pr.coprime_iff_not_dvd]; intro hdiv
          rcases hd.2 with ⟨m, rfl⟩
          rw [Nat.mul_div_right m hp_pos] at hdiv
          rcases hdiv with ⟨r, rfl⟩
          exact hp_pr.not_isUnit (hd.1.2.2 p ⟨r, by ring⟩)
        have hmul : rho d = rho p * rho (d / p) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hd.2]
          exact rho_mul_of_coprime hcop
        have hrp : rho p ≤ 2 := rho_prime_le_two hp_pr
        rw [hmul]; push_cast
        have : (rho p : ℝ) ≤ 2 := by exact_mod_cast hrp
        nlinarith [show (0 : ℝ) ≤ (rho (d / p) : ℝ) from Nat.cast_nonneg _]
      have hsum1 : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ)) ≤
          (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) := by
        have hre : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ)) =
            ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), (rho m : ℝ) :=
          (Finset.sum_image (f := fun m : ℕ => (rho m : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
        rw [hre]
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg himg_sub (f := fun m : ℕ => (rho m : ℝ))
          (fun _ _ _ => Nat.cast_nonneg _)
        have hbd := sum_rho_oddSqf_le hDp_ge1
        have hlogDp_nn : 0 ≤ Real.log ((D / p : ℕ) : ℝ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast hDp_ge1 : (1 : ℝ) ≤ ((D / p : ℕ) : ℝ))]
        have hmul := mul_le_mul hDp_le hlogDp_le hlogDp_nn (by positivity)
        calc _ ≤ ((D / p : ℕ) : ℝ) * (Real.log ((D / p : ℕ) : ℝ) + 1) := hsub.trans hbd
          _ ≤ ((D : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) := hmul
          _ = (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) := by ring
      have hsum2 : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ)) ≤
          2 * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ)) := by
        calc _ ≤ ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), 2 * (rho (d / p) : ℝ) :=
              Finset.sum_le_sum hrho_le2
          _ = 2 * ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((D : ℝ) * (Real.log (D : ℝ) + 1) * ((1 : ℝ) / (p : ℝ))) := by linarith
          _ = _ := by ring
      have hsum3 : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) ≤
          (Real.log (D : ℝ) + 1) ^ 2 := by
        have hre : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) =
            ∑ m ∈ ((oddSqfModuli D).filter (fun d => p ∣ d)).image (fun d => d / p), (rho m : ℝ) / (m : ℝ) :=
          (Finset.sum_image (f := fun m : ℕ => (rho m : ℝ) / (m : ℝ)) (fun a ha b hb h => hinj ha hb h)).symm
        rw [hre]
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg himg_sub (f := fun m : ℕ => (rho m : ℝ) / (m : ℝ))
          (fun _ _ _ => by positivity)
        have hbd := sum_rho_div_oddSqf_le hDp_ge1
        have hlogDp_nn : 0 ≤ Real.log ((D / p : ℕ) : ℝ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast hDp_ge1 : (1 : ℝ) ≤ ((D / p : ℕ) : ℝ))]
        exact (hsub.trans hbd).trans (pow_le_pow_left₀ hlogDp_nn hlogDp_le 2)
      have hsum4 : (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
          2 * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
        calc (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ))
            ≤ ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
                (2 / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) := by
              apply Finset.sum_le_sum; intro d hd
              have hd_dvd : p ∣ d := (Finset.mem_filter.mp hd).2
              have hd_eq : (d : ℝ) = (p : ℝ) * ((d / p : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
              have h1 := hrho_le2 d hd
              rw [hd_eq]
              have h2 : (rho d : ℝ) / ((p : ℝ) * ((d / p : ℕ) : ℝ)) ≤
                  (2 * (rho (d / p) : ℝ)) / ((p : ℝ) * ((d / p : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right h1 (by positivity)
              calc _ ≤ (2 * (rho (d / p) : ℝ)) / ((p : ℝ) * ((d / p : ℕ) : ℝ)) := h2
                _ = (2 / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) := by ring
          _ = (2 / (p : ℝ)) * ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
                (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (2 / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum3 (by positivity)
          _ = 2 * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / (p : ℝ)) := by ring
      exact ⟨hsum1, hsum2, hsum3, hsum4⟩
    · have hemp : (oddSqfModuli D).filter (fun d => p ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd hpd
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
        have := Nat.le_of_dvd (by omega) hpd; omega
      rw [hemp]; simp only [Finset.sum_empty]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hinv3 := sum_inv_boxPrimes_le_three hX
  constructor
  · -- First bound: `countEvenCong (p^2) d K + K * rho d / d`
    have hpt : ∀ d ∈ oddSqfModuli D, ∀ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
        (countEvenCong (p ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) ≤
        ((boxK X : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) +
          (rho (d / p) : ℝ) + (boxK X : ℝ) * ((rho d : ℝ) / (d : ℝ)) := by
      intro d hd p hp
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd
      have hp' := Finset.mem_filter.mp hp
      have hp_m := mem_boxPrimes_iff.mp hp'.1
      have hp_pr := hp_m.2
      have hp_ge4 : 4 ≤ p := le_trans hp1_ge4 (Finset.mem_Icc.mp hp_m.1).1
      rw [countEvenCong_sq_eq_div_of_prime_dvd hp_pr (by omega) hd.2.2 hp'.2]
      have hdp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp'.2) hp_pr.pos
      have hdp_odd : Odd (d / p) := by
        rcases hp'.2 with ⟨m, rfl⟩
        rw [Nat.mul_div_right m hp_pr.pos]; exact (Nat.odd_mul.mp hd.2.1).2
      have hdp_cop : Nat.Coprime p (d / p) := by
        rw [hp_pr.coprime_iff_not_dvd]; intro hdiv
        rcases hp'.2 with ⟨m, rfl⟩
        rw [Nat.mul_div_right m hp_pr.pos] at hdiv
        rcases hdiv with ⟨r, rfl⟩
        exact hp_pr.not_isUnit (hd.2.2 p ⟨r, by ring⟩)
      have happrox := abs_countEvenCong_sub_main_le (c := p) (d := d / p) (M := boxK X / p)
        hdp_pos hdp_odd hdp_cop
      have hKp_le : ((boxK X / p : ℕ) : ℝ) ≤ (boxK X : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hp_pr.pos : (0 : ℝ) < (p : ℝ))]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (boxK X) p)
      have h1 : (countEvenCong p (d / p) (boxK X / p) : ℝ) ≤
          ((boxK X / p : ℕ) : ℝ) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) + (rho (d / p) : ℝ) := by
        have := (abs_le.mp happrox).2
        linarith [show ((boxK X / p : ℕ) : ℝ) * (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ) =
          ((boxK X / p : ℕ) : ℝ) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) by ring]
      have h2 : ((boxK X / p : ℕ) : ℝ) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) ≤
          ((boxK X : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hKp_le (by positivity)
      linarith [show (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) = (boxK X : ℝ) * ((rho d : ℝ) / (d : ℝ)) by ring]
    have hsw : (∑ d ∈ oddSqfModuli D, ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
        (((boxK X : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) +
          (rho (d / p) : ℝ) + (boxK X : ℝ) * ((rho d : ℝ) / (d : ℝ)))) =
        ∑ p ∈ boxPrimes X, ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
          (((boxK X : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) +
            (rho (d / p) : ℝ) + (boxK X : ℝ) * ((rho d : ℝ) / (d : ℝ))) := by
      trans (∑ d ∈ oddSqfModuli D, ∑ p ∈ boxPrimes X,
        if p ∣ d then (((boxK X : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) +
          (rho (d / p) : ℝ) + (boxK X : ℝ) * ((rho d : ℝ) / (d : ℝ))) else 0)
      · apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
    calc (∑ d ∈ oddSqfModuli D, ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
          ((countEvenCong (p ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)))
        ≤ ∑ p ∈ boxPrimes X, ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
            (((boxK X : ℝ) / (p : ℝ)) * ((rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) +
              (rho (d / p) : ℝ) + (boxK X : ℝ) * ((rho d : ℝ) / (d : ℝ))) := by
          rw [← hsw]
          exact Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (hpt d hd))
      _ ≤ ∑ p ∈ boxPrimes X,
            ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
              ((1 : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          rcases hper_p p hp with ⟨h1, _, h3, h4⟩
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have ha : ((boxK X : ℝ) / (p : ℝ)) * (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d),
              (rho (d / p) : ℝ) / ((d / p : ℕ) : ℝ)) ≤
              ((boxK X : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          have hb : (boxK X : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
              (boxK X : ℝ) * (2 * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
          linarith [show ((boxK X : ℝ) / (p : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 =
            (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((1 : ℝ) / (p : ℝ)) by ring]
      _ = ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) *
            ∑ p ∈ boxPrimes X, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((D : ℝ) * (Real.log (D : ℝ) + 1) + 3 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * 3 :=
            mul_le_mul_of_nonneg_left hinv3 (by positivity)
      _ = 3 * (D : ℝ) * (Real.log (D : ℝ) + 1) + 9 * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by ring
  · -- Second bound: `sum rho d * |{p | d}|`
    have hsw : (∑ d ∈ oddSqfModuli D, (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) =
        ∑ p ∈ boxPrimes X, ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ) := by
      trans (∑ d ∈ oddSqfModuli D, ∑ p ∈ boxPrimes X, if p ∣ d then (rho d : ℝ) else 0)
      · apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_filter]
    rw [hsw]
    calc (∑ p ∈ boxPrimes X, ∑ d ∈ (oddSqfModuli D).filter (fun d => p ∣ d), (rho d : ℝ))
        ≤ ∑ p ∈ boxPrimes X, (2 * (D : ℝ) * (Real.log (D : ℝ) + 1)) * ((1 : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          exact (hper_p p hp).2.1
      _ = (2 * (D : ℝ) * (Real.log (D : ℝ) + 1)) * ∑ p ∈ boxPrimes X, (1 : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (D : ℝ) * (Real.log (D : ℝ) + 1)) * 3 :=
          mul_le_mul_of_nonneg_left hinv3 (by positivity)
      _ = 6 * (D : ℝ) * (Real.log (D : ℝ) + 1) := by ring

/-- Dyadic extended Type I bound for `boxPrimeCount X` over `d ∈ oddSqfModuli (2 * D₀)` with `D₀ ≤ d`. -/
theorem dyadic_boxPrimeCount_typeI_bound {X D₀ L : ℕ} (hX : 100000 ≤ X)
    (hD₀ : 1 ≤ D₀) (hL : 1 ≤ L) (h2L : 2 * L < boxK X) :
    let Dset := (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d)
    let N := (boxP2 X) ^ 2
    let H₀ := max 1 (D₀ / L)
    let log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
    (∑ d ∈ Dset,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      4 * (L : ℝ) * ((boxPrimes X).card : ℝ) * log2D +
      1000 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
        (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 +
      100 * (D₀ : ℝ) * log2D ^ 2 +
      9 * (boxK X : ℝ) * log2D ^ 2 := by
  intro Dset N H₀ log2D
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h2D0_ge1 : 1 ≤ 2 * D₀ := by omega
  have hlog_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have := Real.log_nonneg (by exact_mod_cast h2D0_ge1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ))
    linarith
  have hH0_ge1 : 1 ≤ H₀ := le_max_left 1 _
  have hH0_le_D0 : H₀ ≤ D₀ := max_le hD₀ (Nat.div_le_self D₀ L)
  have hD0_div_L : (D₀ : ℝ) / (L : ℝ) ≤ 2 * (H₀ : ℝ) := by
    have h1 : D₀ ≤ (D₀ / L + 1) * L := by
      have := Nat.div_add_mod D₀ L
      have hlt := Nat.mod_lt D₀ (by omega : 0 < L)
      nlinarith
    have h2 : (D₀ : ℝ) ≤ ((D₀ / L : ℕ) + 1 : ℝ) * (L : ℝ) := by exact_mod_cast h1
    have h3 : ((D₀ / L : ℕ) : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast le_max_right 1 (D₀ / L)
    have h4 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH0_ge1
    rw [div_le_iff₀ hL_pos]; nlinarith
  have hN_ge1 : 1 ≤ N := by
    have hp := box_params_ge hX
    have : 4 ≤ boxP2 X := le_trans hp.1 hp.2.1
    dsimp only [N]; nlinarith
  -- Define uniform frequency weight `w r` for `1 <= r <= D₀`
  let w : ℕ → ℝ := fun r =>
    ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
  have hw_nn : ∀ r : ℕ, 0 ≤ w r := fun r => by dsimp only [w]; positivity
  -- Step 1: Pointwise bound for each `d ∈ Dset`
  have hpt_d : ∀ d ∈ Dset,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X| ≤
      ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxPrimes X).card : ℝ) +
      (∑ r ∈ Finset.Icc 1 D₀, w r *
        ((∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ))) +
      (∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
        ((countEvenCong (p ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hdm := hdf.1
    rw [oddSqfModuli] at hdm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hdm
    have hd1 : 1 ≤ d := hdm.1.1
    have hd_le2 : d ≤ 2 * D₀ := hdm.1.2
    have hd_odd : Odd d := hdm.2.1
    set S := (boxPrimes X).filter (fun p => ¬ p ∣ d)
    set P := (boxPrimes X).filter (fun p => p ∣ d)
    rw [sum_boxPrimeCount_dvd_eq X d hX, Nat.cast_sum]
    have hsplit_sum : (∑ p ∈ boxPrimes X, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) =
        (∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) +
        (∑ p ∈ P, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) := by
      dsimp only [S, P]; rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (boxPrimes X) (fun p => p ∣ d) _).symm
    have hcard_split : ((boxPrimes X).card : ℝ) = (S.card : ℝ) + (P.card : ℝ) := by
      dsimp only [S, P]
      have h := Finset.card_filter_add_card_filter_not (s := boxPrimes X) (p := fun p => p ∣ d)
      have hc : (P.card : ℝ) + (S.card : ℝ) = ((boxPrimes X).card : ℝ) := by exact_mod_cast h
      linarith
    have hmain_split : ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X =
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (S.card : ℝ) +
        ∑ _p ∈ P, (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) := by
      unfold boxMainTerm; rw [hcard_split, Finset.sum_const, nsmul_eq_mul]; ring
    have htri : |((∑ p ∈ boxPrimes X, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X)| ≤
        |(∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) -
          ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (S.card : ℝ)| +
        ∑ p ∈ P, ((countEvenCong (p ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      rw [hsplit_sum, hmain_split]
      have heq : ((∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) +
            (∑ p ∈ P, (countEvenCong (p ^ 2) d (boxK X) : ℝ))) -
          (((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (S.card : ℝ) +
            ∑ _p ∈ P, (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) =
          ((∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) -
            ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (S.card : ℝ)) +
          ((∑ p ∈ P, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) -
            ∑ _p ∈ P, (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have h1 : 0 ≤ ∑ p ∈ P, (countEvenCong (p ^ 2) d (boxK X) : ℝ) :=
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have h2 : 0 ≤ ∑ _p ∈ P, (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      rw [Finset.sum_add_distrib, abs_le]; constructor <;> linarith
    -- Sandwich bound on coprime sum `S`
    have hsand := sum_countEvenCong_coprime_sandwich (X := X) hd1 hd_odd hL (le_of_lt h2L)
    have hfour_up := abs_smoothedCongSum_sub_main_le (X := X) (A := 1 - 2 * (L : ℤ))
      (B := (boxK X : ℤ)) hd1 hd_odd (by omega) hL
    have hfour_lo := abs_smoothedCongSum_sub_main_le (X := X) (A := 1)
      (B := (boxK X : ℤ) - 2 * (L : ℤ)) hd1 hd_odd (by omega) hL
    -- Bound the Fourier error by `∑ r ∈ Icc 1 D₀, w r * (...)`
    have hferr_le : (∑ r ∈ Finset.Icc 1 (d / 2),
        ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 *
          ((∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 N,
                boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) * (P.card : ℝ))) ≤
        ∑ r ∈ Finset.Icc 1 D₀, w r *
          ((∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 N,
                boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) * (P.card : ℝ)) := by
      have hsub : Finset.Icc 1 (d / 2) ⊆ Finset.Icc 1 D₀ := Finset.Icc_subset_Icc_right (by omega)
      calc _ ≤ ∑ r ∈ Finset.Icc 1 (d / 2), w r *
            ((∑ ν ∈ negOneSqRoots d,
                ‖∑ n ∈ Finset.Icc 1 N,
                  boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
              (rho d : ℝ) * (P.card : ℝ)) := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_Icc] at hr
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
            have hd_div : (d : ℝ) / (2 * (r : ℝ)) ≤ (D₀ : ℝ) / (r : ℝ) := by
              have h1 : (d : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hd_le2
              rw [div_le_div_iff₀ (by positivity) hr_pos]; nlinarith
            have hmin : min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ))) ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) :=
              min_le_min le_rfl hd_div
            have hmin_nn : 0 ≤ min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ))) := le_min (by positivity) (by positivity)
            have hsq := pow_le_pow_left₀ hmin_nn hmin 2
            have hinner_nn : 0 ≤ (∑ ν ∈ negOneSqRoots d,
                ‖∑ n ∈ Finset.Icc 1 N,
                  boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
              (rho d : ℝ) * (P.card : ℝ) :=
              (add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity))
            dsimp only [w]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by positivity)) hinner_nn
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ =>
            mul_nonneg (hw_nn r) (add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)))
    have hS_card_le : (S.card : ℝ) ≤ ((boxPrimes X).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hcop_abs : |(∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) -
        ((rho d : ℝ) / (d : ℝ)) * (boxK X : ℝ) * (S.card : ℝ)| ≤
        ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxPrimes X).card : ℝ) +
        ∑ r ∈ Finset.Icc 1 D₀, w r *
          ((∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 N,
                boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) * (P.card : ℝ)) := by
      have hup_m : (((boxK X : ℤ) - (1 - 2 * (L : ℤ)) + 1 : ℤ) : ℝ) = (boxK X : ℝ) + 2 * (L : ℝ) := by
        push_cast; ring
      have hlo_m : ((((boxK X : ℤ) - 2 * (L : ℤ)) - 1 + 1 : ℤ) : ℝ) = (boxK X : ℝ) - 2 * (L : ℝ) := by
        push_cast; ring
      rw [hup_m] at hfour_up
      rw [hlo_m] at hfour_lo
      have hsm_le : ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * (S.card : ℝ) ≤
          ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxPrimes X).card : ℝ) :=
        mul_le_mul_of_nonneg_left hS_card_le (by positivity)
      have hup_b := (abs_le.mp hfour_up).2
      have hlo_b := (abs_le.mp hfour_lo).1
      rw [abs_le]; constructor <;> linarith [hsand.1, hsand.2]
    linarith
  -- Step 2: Sum over `d ∈ Dset`
  have hsum_step := Finset.sum_le_sum hpt_d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_step
  -- Piece A: Smoothing loss
  have hPieceA : (∑ d ∈ Dset, ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxPrimes X).card : ℝ)) ≤
      4 * (L : ℝ) * ((boxPrimes X).card : ℝ) * log2D := by
    have hsum_rho : (∑ d ∈ Dset, (rho d : ℝ) / (d : ℝ)) ≤ 2 * log2D := by
      calc (∑ d ∈ Dset, (rho d : ℝ) / (d : ℝ))
          ≤ ∑ d ∈ Dset, (rho d : ℝ) / (D₀ : ℝ) := by
            apply Finset.sum_le_sum; intro d hd
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD0_pos
              (by exact_mod_cast (Finset.mem_filter.mp hd).2)
        _ = (1 / (D₀ : ℝ)) * ∑ d ∈ Dset, (rho d : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
        _ ≤ (1 / (D₀ : ℝ)) * ∑ d ∈ oddSqfModuli (2 * D₀), (rho d : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
              (by positivity)
        _ ≤ (1 / (D₀ : ℝ)) * (((2 * D₀ : ℕ) : ℝ) * log2D) :=
            mul_le_mul_of_nonneg_left (sum_rho_oddSqf_le h2D0_ge1) (by positivity)
        _ = 2 * log2D := by push_cast; field_simp
    calc (∑ d ∈ Dset, ((rho d : ℝ) / (d : ℝ)) * (2 * (L : ℝ)) * ((boxPrimes X).card : ℝ))
        = (2 * (L : ℝ) * ((boxPrimes X).card : ℝ)) * ∑ d ∈ Dset, (rho d : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      _ ≤ (2 * (L : ℝ) * ((boxPrimes X).card : ℝ)) * (2 * log2D) :=
          mul_le_mul_of_nonneg_left hsum_rho (by positivity)
      _ = 4 * (L : ℝ) * ((boxPrimes X).card : ℝ) * log2D := by ring
  -- Piece C: `p | d` sum over `Dset ⊆ oddSqfModuli (2 * D₀)`
  have hbad := sum_bad_prime_oddSqf_le hX h2D0_ge1
  have hPieceC : (∑ d ∈ Dset, ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
        ((countEvenCong (p ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      6 * (D₀ : ℝ) * log2D + 9 * (boxK X : ℝ) * log2D ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun d => D₀ ≤ d) (oddSqfModuli (2 * D₀)))
      (f := fun d => ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
        ((countEvenCong (p ^ 2) d (boxK X) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)))
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    have h1 := hsub.trans hbad.1
    have h2 : ((2 * D₀ : ℕ) : ℝ) = 2 * (D₀ : ℝ) := by push_cast; ring
    dsimp only [Dset, log2D]
    calc _ ≤ 3 * ((2 * D₀ : ℕ) : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) +
            9 * (boxK X : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 2 := h1
      _ = 6 * (D₀ : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) +
            9 * (boxK X : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) ^ 2 := by rw [h2]; ring
  -- Split Piece B into Fourier L2 sum and `w_r * rho d * P_d.card`
  have hPieceB_split : (∑ d ∈ Dset, ∑ r ∈ Finset.Icc 1 D₀, w r *
        ((∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ))) =
      (∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
      (∑ r ∈ Finset.Icc 1 D₀, w r) *
        (∑ d ∈ Dset, (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) := by
    rw [Finset.sum_comm]
    have h1 : ∀ r ∈ Finset.Icc 1 D₀,
        (∑ d ∈ Dset, w r * ((∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ))) =
        w r * (∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 N,
              boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
        w r * (∑ d ∈ Dset, (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) := by
      intro r _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul]
  -- Bound `∑ r ∈ Icc 1 D₀, w r <= 5 * log2D`
  have hsum_w : (∑ r ∈ Finset.Icc 1 D₀, w r) ≤ 5 * log2D := by
    have hsplit : Finset.Icc 1 D₀ = Finset.Icc 1 H₀ ∪ Finset.Icc (H₀ + 1) D₀ := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 H₀) (Finset.Icc (H₀ + 1) D₀) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : (∑ r ∈ Finset.Icc 1 H₀, w r) ≤ log2D := by
      calc (∑ r ∈ Finset.Icc 1 H₀, w r)
          ≤ ∑ r ∈ Finset.Icc 1 H₀, (1 : ℝ) / (r : ℝ) := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_Icc] at hr
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
            have hmin : min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) ≤ (L : ℝ) := min_le_left _ _
            have hmin_nn : 0 ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := le_min (by positivity) (by positivity)
            dsimp only [w]
            calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
                ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (L : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn hmin 2) (by positivity)
              _ = 1 / (r : ℝ) := by field_simp
        _ ≤ Real.log (H₀ : ℝ) + 1 := sum_inv_Icc_le_log_add_one hH0_ge1
        _ ≤ log2D := by
            dsimp only [log2D]
            have hle : (H₀ : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : H₀ ≤ 2 * D₀)
            linarith [Real.log_le_log (by exact_mod_cast hH0_ge1) hle]
    have hhi : (∑ r ∈ Finset.Icc (H₀ + 1) D₀, w r) ≤ 4 := by
      calc (∑ r ∈ Finset.Icc (H₀ + 1) D₀, w r)
          ≤ ∑ r ∈ Finset.Icc (H₀ + 1) D₀, (4 * (H₀ : ℝ) ^ 2) * ((1 : ℝ) / ((r : ℝ) ^ 3)) := by
            apply Finset.sum_le_sum; intro r hr
            rw [Finset.mem_Icc] at hr
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
            have hmin : min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) ≤ (D₀ : ℝ) / (r : ℝ) := min_le_right _ _
            have hmin_nn : 0 ≤ min (L : ℝ) ((D₀ : ℝ) / (r : ℝ)) := le_min (by positivity) (by positivity)
            have hsq := pow_le_pow_left₀ hmin_nn hmin 2
            have hdl : ((D₀ : ℝ) / (L : ℝ)) ^ 2 ≤ 4 * (H₀ : ℝ) ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hD0_div_L 2; linarith
            dsimp only [w]
            calc ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((D₀ : ℝ) / (r : ℝ))) ^ 2
                ≤ ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * ((D₀ : ℝ) / (r : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = ((D₀ : ℝ) / (L : ℝ)) ^ 2 * ((1 : ℝ) / ((r : ℝ) ^ 3)) := by ring
              _ ≤ (4 * (H₀ : ℝ) ^ 2) * ((1 : ℝ) / ((r : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_right hdl (by positivity)
        _ = (4 * (H₀ : ℝ) ^ 2) * ∑ r ∈ Finset.Icc (H₀ + 1) D₀, (1 : ℝ) / ((r : ℝ) ^ 3) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * (H₀ : ℝ) ^ 2) * (1 / ((H₀ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (sum_inv_cube_tail_le hH0_ge1) (by positivity)
        _ = 4 := by
            have hH0_ne : (H₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : H₀ ≠ 0)
            field_simp
    linarith
  have hPieceB2 : (∑ r ∈ Finset.Icc 1 D₀, w r) *
      (∑ d ∈ Dset, (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) ≤
      60 * (D₀ : ℝ) * log2D ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun d => D₀ ≤ d) (oddSqfModuli (2 * D₀)))
      (f := fun d => (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ))
      (fun _ _ _ => by positivity)
    have h2 : (∑ d ∈ Dset, (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) ≤
        12 * (D₀ : ℝ) * log2D := by
      have h1 := hsub.trans hbad.2
      have hcast : ((2 * D₀ : ℕ) : ℝ) = 2 * (D₀ : ℝ) := by push_cast; ring
      dsimp only [Dset, log2D]
      calc _ ≤ 6 * ((2 * D₀ : ℕ) : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) := h1
        _ = 12 * (D₀ : ℝ) * (Real.log ((2 * D₀ : ℕ) : ℝ) + 1) := by rw [hcast]; ring
    have h2_nn : 0 ≤ ∑ d ∈ Dset, (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    calc _ ≤ (5 * log2D) * (12 * (D₀ : ℝ) * log2D) := mul_le_mul hsum_w h2 h2_nn (by positivity)
      _ = 60 * (D₀ : ℝ) * log2D ^ 2 := by ring
  -- Piece B1: Main Fourier L2 term using `dyadic_fourier_l2_sum_bound`
  have hPieceB1 : (∑ r ∈ Finset.Icc 1 D₀, w r * ∑ d ∈ Dset, ∑ ν ∈ negOneSqRoots d,
        ‖∑ n ∈ Finset.Icc 1 N,
          boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) ≤
      1000 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
        (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 :=
    dyadic_fourier_l2_sum_bound hX hD₀ hL
  have hlog_sq : log2D ≤ log2D ^ 2 := by nlinarith only [hlog_ge1]
  have hD_comb : 6 * (D₀ : ℝ) * log2D + 60 * (D₀ : ℝ) * log2D ^ 2 ≤ 100 * (D₀ : ℝ) * log2D ^ 2 := by
    nlinarith only [hlog_sq, hD0_pos, hlog_ge1]
  linarith only [hsum_step, hPieceA, hPieceB_split, hPieceB1, hPieceB2, hPieceC, hD_comb]

end DyadicExtendedTypeI

section ExtendedTypeITheorem

/-- Asymptotic threshold for all auxiliary inequalities used in `boxPrimeCount_typeI_extended`. -/
private lemma eventually_box_extended_params :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let D₁ := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
      1 ≤ D₁ ∧
      (1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (D₁ : ℝ) ∧
      2 * D₁ < boxK X ∧
      100000 * (Real.log (X : ℝ) + 1) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
  have h48 : Filter.Tendsto (fun x : ℝ => x ^ ((48 : ℝ) / 100)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h02 : Filter.Tendsto (fun x : ℝ => x ^ ((2 : ℝ) / 100)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 400)).bound
    (show (0 : ℝ) < (1 : ℝ) / 40 by norm_num)
  have h400 : Filter.Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 400)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (100000 : ℝ) ≤ x ∧
      (4 : ℝ) ≤ x ^ ((48 : ℝ) / 100) ∧
      (16 : ℝ) ≤ x ^ ((2 : ℝ) / 100) ∧
      ‖Real.log x‖ ≤ (1 : ℝ) / 40 * ‖x ^ ((1 : ℝ) / 400)‖ ∧
      (40 : ℝ) ≤ x ^ ((1 : ℝ) / 400) := by
    refine (Filter.eventually_ge_atTop (100000 : ℝ)).and
      ((h48.eventually_ge_atTop 4).and
      ((h02.eventually_ge_atTop 16).and
      (hlo.and (h400.eventually_ge_atTop 40))))
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨max 100000 (Nat.ceil M), le_max_left _ _, fun X hX => ?_⟩
  have hX_ge : (100000 : ℕ) ≤ X := le_trans (le_max_left _ _) hX
  have hX_M : M ≤ (X : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast (le_trans (le_max_right _ _) hX))
  rcases hM (X : ℝ) hX_M with ⟨hX_r, hX48, hX02, hlog_bd, hX400⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  dsimp only
  set D₁ := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  have hD1_gt : (X : ℝ) ^ ((48 : ℝ) / 100) - 1 < (D₁ : ℝ) := Nat.sub_one_lt_floor _
  have hD1_half : (1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (D₁ : ℝ) := by linarith
  have hD1_ge1 : 1 ≤ D₁ := by
    have : (1 : ℝ) ≤ (D₁ : ℝ) := by linarith
    exact_mod_cast this
  have h2D1_lt : 2 * D₁ < boxK X := by
    have hD1_le : (D₁ : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hsqrt_gt : (X : ℝ) ^ ((1 : ℝ) / 2) - 1 < (Nat.sqrt X : ℝ) := by
      have hlt : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
      have hlt_r : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) * ((Nat.sqrt X : ℝ) + 1) := by exact_mod_cast hlt
      have hsq : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      nlinarith [Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2)]
    have hK_ge : (Nat.sqrt X : ℝ) / 4 - 1 ≤ (boxK X : ℝ) := by
      unfold boxK
      have hmod : Nat.sqrt X < 4 * (Nat.sqrt X / 4) + 4 := by omega
      have hmod_r : (Nat.sqrt X : ℝ) < 4 * ((Nat.sqrt X / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hmod
      linarith
    have hpow_mul : (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have h16 : 16 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← hpow_mul]
      have := mul_le_mul_of_nonneg_left hX02 (Real.rpow_nonneg hX_pos.le ((48 : ℝ) / 100))
      linarith
    have hlt_r : (2 * D₁ : ℝ) < (boxK X : ℝ) := by linarith
    exact_mod_cast hlt_r
  have hlog4 : 100000 * (Real.log (X : ℝ) + 1) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
    have hpow_nn : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 400) := Real.rpow_nonneg hX_pos.le _
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hpow_nn] at hlog_bd
    have h1 : Real.log (X : ℝ) + 1 ≤ (1 : ℝ) / 20 * (X : ℝ) ^ ((1 : ℝ) / 400) := by linarith
    have h4 := pow_le_pow_left₀ (by linarith) h1 4
    have hpow4 : ((X : ℝ) ^ ((1 : ℝ) / 400)) ^ 4 = (X : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    rw [mul_pow, hpow4] at h4
    have hc : (100000 : ℝ) * ((1 : ℝ) / 20) ^ 4 ≤ 1 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 100000)
    have hmul2 := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 100))
    linarith [show 100000 * (((1 : ℝ) / 20) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 100)) =
      (100000 * ((1 : ℝ) / 20) ^ 4) * (X : ℝ) ^ ((1 : ℝ) / 100) by ring]
  exact ⟨hD1_ge1, hD1_half, h2D1_lt, hlog4⟩

/-- Single dyadic block bound in powers of `X`: for `D₁ ≤ D₀ ≤ X^(56/100)`, the dyadic
    Type I error sum is at most `49000 * X^(73/100) * (log X + 1)^3`. -/
private lemma dyadic_block_rpow_bound {X D₀ : ℕ} (hX : 100000 ≤ X)
    (hD1_ge1 : 1 ≤ Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)))
    (hD1_half : (1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) : ℝ))
    (h2D1_lt : 2 * Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) < boxK X)
    (hD1_le_D0 : Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100)) ≤ D₀)
    (hD0_le : (D₀ : ℝ) ≤ (X : ℝ) ^ ((56 : ℝ) / 100)) :
    (∑ d ∈ (oddSqfModuli (2 * D₀)).filter (fun d => D₀ ≤ d),
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      49000 * (X : ℝ) ^ ((73 : ℝ) / 100) * (Real.log (X : ℝ) + 1) ^ 3 := by
  set L := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  set N := (boxP2 X) ^ 2
  set H₀ := max 1 (D₀ / L)
  set log2D := Real.log ((2 * D₀ : ℕ) : ℝ) + 1
  set logX := Real.log (X : ℝ) + 1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hD0_ge1 : 1 ≤ D₀ := le_trans hD1_ge1 hD1_le_D0
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD0_ge1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hD1_ge1
  have hlogX_ge1 : 1 ≤ logX := by
    dsimp only [logX]; linarith [Real.log_nonneg hX_ge1]
  have hlog2D_ge1 : 1 ≤ log2D := by
    dsimp only [log2D]
    have h1 : (1 : ℝ) ≤ ((2 * D₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * D₀)
    linarith [Real.log_nonneg h1]
  have hlog2D_le : log2D ≤ 2 * logX := by
    have hD0_le_X : (D₀ : ℝ) ≤ (X : ℝ) :=
      hD0_le.trans (by
        calc (X : ℝ) ^ ((56 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _)
    have h2D0_le : ((2 * D₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
      push_cast; nlinarith
    have hlog_le : Real.log ((2 * D₀ : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * D₀)) h2D0_le
    rw [Real.log_pow] at hlog_le; push_cast at hlog_le
    dsimp only [log2D, logX]; push_cast; linarith
  have hL_le : (L : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
    unfold boxP2
    have h1 : 2 * (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2) ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) :=
      Nat.mul_div_le _ 2
    have h2 : (2 : ℝ) * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast h1
    have h3 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Nat.floor_le (by positivity)
    linarith
  have hcard_le : ((boxPrimes X).card : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
    have hsub : boxPrimes X ⊆ Finset.Icc 1 (boxP2 X) := by
      intro p hp
      have hp' := mem_boxPrimes_iff.mp hp
      exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, (Finset.mem_Icc.mp hp'.1).2⟩
    have hc : (boxPrimes X).card ≤ boxP2 X := by
      calc (boxPrimes X).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsub
        _ = boxP2 X := by rw [Nat.card_Icc]; omega
    have hcr : ((boxPrimes X).card : ℝ) ≤ (boxP2 X : ℝ) := by exact_mod_cast hc
    have h25 : ((1 : ℝ) / 4) = ((25 : ℝ) / 100) := by norm_num
    rw [← h25]; linarith [Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 4)]
  have hN_le : (N : ℝ) ≤ (1 : ℝ) / 4 * (X : ℝ) ^ ((50 : ℝ) / 100) := by
    dsimp only [N]; push_cast
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (boxP2 X)) hP2_le 2
    have hp50 : ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (X : ℝ) ^ ((50 : ℝ) / 100) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    rw [div_pow, hp50] at hsq; linarith
  have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
    unfold boxK
    have h1 : (Nat.sqrt X / 4 : ℕ) ≤ Nat.sqrt X := Nat.div_le_self _ 4
    have h2 : (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le X
    have hsq : ((X : ℝ) ^ ((50 : ℝ) / 100)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have h3 : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
      nlinarith [Real.rpow_nonneg hX_pos.le ((50 : ℝ) / 100), (Nat.cast_nonneg (Nat.sqrt X) : (0 : ℝ) ≤ _)]
    exact le_trans (by exact_mod_cast h1) h3
  have hH0_eq : H₀ = D₀ / L := max_eq_right (Nat.div_pos hD1_le_D0 hD1_ge1)
  have hH0_le_div : (H₀ : ℝ) ≤ (D₀ : ℝ) / (L : ℝ) := by
    rw [hH0_eq, le_div_iff₀ hL_pos]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le D₀ L)
  have hH0_le_rpow : (H₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((8 : ℝ) / 100) := by
    have h1 : (D₀ : ℝ) / (L : ℝ) ≤ (X : ℝ) ^ ((56 : ℝ) / 100) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) :=
      div_le_div₀ (by positivity) hD0_le (by positivity) hD1_half
    have h2 : (X : ℝ) ^ ((56 : ℝ) / 100) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) =
        2 * (X : ℝ) ^ ((8 : ℝ) / 100) := by
      have hp : (X : ℝ) ^ ((56 : ℝ) / 100) = (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((8 : ℝ) / 100) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      rw [hp]
      have hne : (X : ℝ) ^ ((48 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      field_simp
    linarith
  have hNH0_div_D0 : (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := by
    have h1 : (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) ≤ (N : ℝ) / (L : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hH0_le_div (Nat.cast_nonneg N)
      have hd := div_le_div_of_nonneg_right hm hD0_pos.le
      have heq : (N : ℝ) * ((D₀ : ℝ) / (L : ℝ)) / (D₀ : ℝ) = (N : ℝ) / (L : ℝ) := by
        have hne : (D₀ : ℝ) ≠ 0 := hD0_pos.ne'
        field_simp
      linarith
    have h2 : (N : ℝ) / (L : ℝ) ≤ ((1 : ℝ) / 4 * (X : ℝ) ^ ((50 : ℝ) / 100)) /
        ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) :=
      div_le_div₀ (by positivity) hN_le (by positivity) hD1_half
    have h3 : ((1 : ℝ) / 4 * (X : ℝ) ^ ((50 : ℝ) / 100)) / ((1 : ℝ) / 2 * (X : ℝ) ^ ((48 : ℝ) / 100)) =
        (1 : ℝ) / 2 * (X : ℝ) ^ ((2 : ℝ) / 100) := by
      have hp : (X : ℝ) ^ ((50 : ℝ) / 100) = (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((2 : ℝ) / 100) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      rw [hp]
      have hne : (X : ℝ) ^ ((48 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
      field_simp; ring
    linarith [Real.rpow_nonneg hX_pos.le ((2 : ℝ) / 100)]
  have hdy := dyadic_boxPrimeCount_typeI_bound (X := X) (D₀ := D₀) (L := L) hX hD0_ge1 hD1_ge1 h2D1_lt
  -- Bound each of the 4 terms in `hdy` by `c_i * X^(73/100) * logX^3`
  have hX73_nn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) := Real.rpow_nonneg hX_pos.le _
  have hlog_pow1 : logX ≤ logX ^ 3 := le_self_pow₀ hlogX_ge1 (by norm_num)
  have hlog_pow2 : logX ^ 2 ≤ logX ^ 3 := pow_le_pow_right₀ hlogX_ge1 (by norm_num)
  have hT1 : 4 * (L : ℝ) * ((boxPrimes X).card : ℝ) * log2D ≤
      8 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
    have hm1 : (L : ℝ) * ((boxPrimes X).card : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) := by
      calc (L : ℝ) * ((boxPrimes X).card : ℝ)
          ≤ (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) :=
            mul_le_mul hL_le hcard_le (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ ((73 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hm2 := mul_le_mul hm1 hlog2D_le (by linarith only [hlog2D_ge1]) hX73_nn
    have hm3 := mul_le_mul_of_nonneg_left hlog_pow1 hX73_nn
    linarith only [hm2, hm3]
  have hT2 : 1000 * Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) *
        (1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ)) *
        (Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ)) * log2D ^ 3 ≤
      48000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
    have hs1 : Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ)) ≤ (X : ℝ) ^ ((405 : ℝ) / 1000) := by
      have hm : (D₀ : ℝ) * ((boxPrimes X).card : ℝ) ≤ (X : ℝ) ^ ((81 : ℝ) / 100) := by
        calc (D₀ : ℝ) * ((boxPrimes X).card : ℝ)
            ≤ (X : ℝ) ^ ((56 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) :=
              mul_le_mul hD0_le hcard_le (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) ^ ((81 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
      calc Real.sqrt ((D₀ : ℝ) * ((boxPrimes X).card : ℝ))
          ≤ Real.sqrt ((X : ℝ) ^ ((81 : ℝ) / 100)) := Real.sqrt_le_sqrt hm
        _ = (X : ℝ) ^ ((405 : ℝ) / 1000) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
    have hs2 : 1 + (N : ℝ) * (H₀ : ℝ) / (D₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((2 : ℝ) / 100) := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 100) := Real.one_le_rpow hX_ge1 (by norm_num)
      linarith only [hNH0_div_D0, h1]
    have hs3 : Real.sqrt ((N : ℝ) * (H₀ : ℝ)) + Real.sqrt (D₀ : ℝ) ≤ 3 * (X : ℝ) ^ ((29 : ℝ) / 100) := by
      have ha : Real.sqrt ((N : ℝ) * (H₀ : ℝ)) ≤ (X : ℝ) ^ ((29 : ℝ) / 100) := by
        have hm : (N : ℝ) * (H₀ : ℝ) ≤ (X : ℝ) ^ ((58 : ℝ) / 100) := by
          calc (N : ℝ) * (H₀ : ℝ)
              ≤ ((1 : ℝ) / 4 * (X : ℝ) ^ ((50 : ℝ) / 100)) * (2 * (X : ℝ) ^ ((8 : ℝ) / 100)) :=
                mul_le_mul hN_le hH0_le_rpow (Nat.cast_nonneg _) (by positivity)
            _ = (1 : ℝ) / 2 * ((X : ℝ) ^ ((50 : ℝ) / 100) * (X : ℝ) ^ ((8 : ℝ) / 100)) := by ring
            _ = (1 : ℝ) / 2 * (X : ℝ) ^ ((58 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
            _ ≤ (X : ℝ) ^ ((58 : ℝ) / 100) := by linarith [Real.rpow_nonneg hX_pos.le ((58 : ℝ) / 100)]
        calc Real.sqrt ((N : ℝ) * (H₀ : ℝ))
            ≤ Real.sqrt ((X : ℝ) ^ ((58 : ℝ) / 100)) := Real.sqrt_le_sqrt hm
          _ = (X : ℝ) ^ ((29 : ℝ) / 100) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
      have hb : Real.sqrt (D₀ : ℝ) ≤ (X : ℝ) ^ ((29 : ℝ) / 100) := by
        calc Real.sqrt (D₀ : ℝ)
            ≤ Real.sqrt ((X : ℝ) ^ ((56 : ℝ) / 100)) := Real.sqrt_le_sqrt hD0_le
          _ = (X : ℝ) ^ ((28 : ℝ) / 100) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; norm_num
          _ ≤ (X : ℝ) ^ ((29 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
      linarith only [ha, hb, Real.rpow_nonneg hX_pos.le ((29 : ℝ) / 100)]
    have hs4 : log2D ^ 3 ≤ 8 * logX ^ 3 := by
      have := pow_le_pow_left₀ (by linarith only [hlog2D_ge1]) hlog2D_le 3
      linarith only [this, show (2 * logX) ^ 3 = 8 * logX ^ 3 by ring]
    have hprod1 := mul_le_mul hs1 hs2 (by positivity) (by positivity)
    have hprod2 := mul_le_mul hprod1 hs3 (by positivity) (by positivity)
    have hprod3 := mul_le_mul hprod2 hs4 (by positivity) (by positivity)
    have hpow715 : (X : ℝ) ^ ((405 : ℝ) / 1000) * (X : ℝ) ^ ((2 : ℝ) / 100) * (X : ℝ) ^ ((29 : ℝ) / 100) =
        (X : ℝ) ^ ((715 : ℝ) / 1000) := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have h715_le : (X : ℝ) ^ ((715 : ℝ) / 1000) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hmul_c : (X : ℝ) ^ ((405 : ℝ) / 1000) * (2 * (X : ℝ) ^ ((2 : ℝ) / 100)) *
        (3 * (X : ℝ) ^ ((29 : ℝ) / 100)) * (8 * logX ^ 3) ≤
        48 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
      have heq : (X : ℝ) ^ ((405 : ℝ) / 1000) * (2 * (X : ℝ) ^ ((2 : ℝ) / 100)) *
          (3 * (X : ℝ) ^ ((29 : ℝ) / 100)) * (8 * logX ^ 3) =
          48 * ((X : ℝ) ^ ((405 : ℝ) / 1000) * (X : ℝ) ^ ((2 : ℝ) / 100) * (X : ℝ) ^ ((29 : ℝ) / 100)) *
            logX ^ 3 := by ring
      rw [heq, hpow715]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h715_le (by norm_num)) (by positivity)
    have hstep := mul_le_mul_of_nonneg_left (hprod3.trans hmul_c) (by norm_num : (0 : ℝ) ≤ 1000)
    linarith only [hstep]
  have hT3 : 100 * (D₀ : ℝ) * log2D ^ 2 ≤ 400 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
    have hD73 : (D₀ : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) :=
      hD0_le.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
    have hl2 : log2D ^ 2 ≤ 4 * logX ^ 3 := by
      have := pow_le_pow_left₀ (by linarith only [hlog2D_ge1]) hlog2D_le 2
      linarith only [this, hlog_pow2, show (2 * logX) ^ 2 = 4 * logX ^ 2 by ring]
    have hm := mul_le_mul hD73 hl2 (by positivity) hX73_nn
    linarith only [hm]
  have hT4 : 9 * (boxK X : ℝ) * log2D ^ 2 ≤ 36 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
    have hK73 : (boxK X : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) :=
      hK_le.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
    have hl2 : log2D ^ 2 ≤ 4 * logX ^ 3 := by
      have := pow_le_pow_left₀ (by linarith only [hlog2D_ge1]) hlog2D_le 2
      linarith only [this, hlog_pow2, show (2 * logX) ^ 2 = 4 * logX ^ 2 by ring]
    have hm := mul_le_mul hK73 hl2 (by positivity) hX73_nn
    linarith only [hm]
  have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by positivity
  linarith only [hdy, hT1, hT2, hT3, hT4, hnn]

/-- Extended Type I level of distribution `theta = 56/100` for `boxPrimeCount X`:
    summed remainder over `oddSqfModuli D` for all `1 <= D <= floor(X^(56/100))`
    is at most `X^(74/100)` for all sufficiently large `X`. -/
theorem boxPrimeCount_typeI_extended :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ D : ℕ, 1 ≤ D →
      D ≤ Nat.floor ((X : ℝ) ^ ((56 : ℝ) / 100)) →
      (∑ d ∈ oddSqfModuli D,
        |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
          ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by
  rcases eventually_box_extended_params with ⟨X₀, hX₀, hparams⟩
  refine ⟨X₀, hX₀, fun X hX D hD hD_le => ?_⟩
  have hX100 : 100000 ≤ X := le_trans hX₀ hX
  rcases hparams X hX with ⟨hD1_ge1, hD1_half, h2D1_lt, hlog4⟩
  set D₁ := Nat.floor ((X : ℝ) ^ ((48 : ℝ) / 100))
  set logX := Real.log (X : ℝ) + 1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge1 : 1 ≤ logX := by
    dsimp only [logX]; linarith [Real.log_nonneg hX_ge1]
  have hD_le_r : (D : ℝ) ≤ (X : ℝ) ^ ((56 : ℝ) / 100) :=
    le_trans (by exact_mod_cast hD_le) (Nat.floor_le (by positivity))
  have hD_le_X : D ≤ X := by
    have h1 : (D : ℝ) ≤ (X : ℝ) := hD_le_r.trans (by
      calc (X : ℝ) ^ ((56 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  let err : ℕ → ℝ := fun d =>
    |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxPrimeCount X n : ℕ) : ℝ) -
      ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|
  have herr_nn : ∀ d : ℕ, 0 ≤ err d := fun _ => abs_nonneg _
  -- Split `oddSqfModuli D` into `d <= D₁` and `D₁ < d`
  have hsplit : (∑ d ∈ oddSqfModuli D, err d) =
      (∑ d ∈ (oddSqfModuli D).filter (fun d => d ≤ D₁), err d) +
      (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁), err d) :=
    (Finset.sum_filter_add_sum_filter_not (oddSqfModuli D) (fun d => d ≤ D₁) err).symm
  -- Small moduli `d <= D₁` via `boxPrimeCount_typeI_error_sum_bound`
  have hsmall : (∑ d ∈ (oddSqfModuli D).filter (fun d => d ≤ D₁), err d) ≤
      5 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
    have hsub : (oddSqfModuli D).filter (fun d => d ≤ D₁) ⊆ oddSqfModuli D₁ := by
      intro d hd
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1.1, hd.2⟩, hd.1.2⟩
    have hle1 : (∑ d ∈ (oddSqfModuli D).filter (fun d => d ≤ D₁), err d) ≤
        ∑ d ∈ oddSqfModuli D₁, err d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => herr_nn _)
    have hbd := boxPrimeCount_typeI_error_sum_bound hX100 hD1_ge1
    have hD1_le : (D₁ : ℝ) ≤ (X : ℝ) ^ ((48 : ℝ) / 100) := Nat.floor_le (by positivity)
    have hD1_le_X : (D₁ : ℝ) ≤ (X : ℝ) := hD1_le.trans (by
      calc (X : ℝ) ^ ((48 : ℝ) / 100) ≤ (X : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _)
    have hlogD1_le : Real.log (D₁ : ℝ) + 1 ≤ logX := by
      dsimp only [logX]
      linarith [Real.log_le_log (by exact_mod_cast hD1_ge1) hD1_le_X]
    have hlogD1_ge1 : 1 ≤ Real.log (D₁ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hD1_ge1 : (1 : ℝ) ≤ (D₁ : ℝ))]
    have hcard_le : ((boxPrimes X).card : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
      have hsubp : boxPrimes X ⊆ Finset.Icc 1 (boxP2 X) := by
        intro p hp
        have hp' := mem_boxPrimes_iff.mp hp
        exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, (Finset.mem_Icc.mp hp'.1).2⟩
      have hc : (boxPrimes X).card ≤ boxP2 X := by
        calc (boxPrimes X).card ≤ (Finset.Icc 1 (boxP2 X)).card := Finset.card_le_card hsubp
          _ = boxP2 X := by rw [Nat.card_Icc]; omega
      have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((25 : ℝ) / 100) := by
        unfold boxP2
        have h1 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) :=
          Nat.div_le_self _ 2
        have h2 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
          Nat.floor_le (by positivity)
        have h25 : ((1 : ℝ) / 4) = ((25 : ℝ) / 100) := by norm_num
        rw [← h25]; exact le_trans (by exact_mod_cast h1) h2
      exact le_trans (by exact_mod_cast hc) hP2_le
    have hK_le : (boxK X : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
      unfold boxK
      have h1 : (Nat.sqrt X / 4 : ℕ) ≤ Nat.sqrt X := Nat.div_le_self _ 4
      have h2 : (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le X
      have hsq : ((X : ℝ) ^ ((50 : ℝ) / 100)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have h3 : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((50 : ℝ) / 100) := by
        nlinarith [Real.rpow_nonneg hX_pos.le ((50 : ℝ) / 100), (Nat.cast_nonneg (Nat.sqrt X) : (0 : ℝ) ≤ _)]
      exact le_trans (by exact_mod_cast h1 : ((Nat.sqrt X / 4 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ)) h3
    have h1 : (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) * ((boxPrimes X).card : ℝ) ≤
        (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
      have hm1 : (D₁ : ℝ) * ((boxPrimes X).card : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) := by
        calc (D₁ : ℝ) * ((boxPrimes X).card : ℝ)
            ≤ (X : ℝ) ^ ((48 : ℝ) / 100) * (X : ℝ) ^ ((25 : ℝ) / 100) :=
              mul_le_mul hD1_le hcard_le (Nat.cast_nonneg _) (by positivity)
          _ = (X : ℝ) ^ ((73 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
      have hl : Real.log (D₁ : ℝ) + 1 ≤ logX ^ 3 :=
        hlogD1_le.trans (le_self_pow₀ hlogX_ge1 (by norm_num))
      have hm2 := mul_le_mul hm1 hl (by linarith only [hlogD1_ge1]) (by positivity)
      linarith only [hm2]
    have h2 : (D₁ : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 2 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
      have hD73 : (D₁ : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) :=
        hD1_le.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      have hl : (Real.log (D₁ : ℝ) + 1) ^ 2 ≤ logX ^ 3 :=
        (pow_le_pow_left₀ (by linarith only [hlogD1_ge1]) hlogD1_le 2).trans (by nlinarith only [hlogX_ge1])
      exact mul_le_mul hD73 hl (by positivity) (by positivity)
    have h3 : 3 * (boxK X : ℝ) * (Real.log (D₁ : ℝ) + 1) ^ 3 ≤
        3 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by
      have hK73 : (boxK X : ℝ) ≤ (X : ℝ) ^ ((73 : ℝ) / 100) :=
        hK_le.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      have hl := pow_le_pow_left₀ (by linarith only [hlogD1_ge1]) hlogD1_le 3
      have hm := mul_le_mul hK73 hl (by positivity) (by positivity)
      linarith only [hm]
    have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 := by positivity
    linarith only [hle1, hbd, h1, h2, h3, hnn]
  -- Large moduli `D₁ < d <= D`: dyadic cover by `D₁ * 2^k` for `k ∈ Kset`
  set Kset := (Finset.range (Nat.log 2 X + 1)).filter (fun k => D₁ * 2 ^ k ≤ D)
  have hcover : (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁) ⊆
      Kset.biUnion (fun k => (oddSqfModuli (2 * (D₁ * 2 ^ k))).filter (fun d => D₁ * 2 ^ k ≤ d)) := by
    intro d hd
    simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd
    have hd_gt : D₁ < d := by omega
    have hq_pos : 1 ≤ d / D₁ := Nat.div_pos (by omega) hD1_ge1
    set k := Nat.log 2 (d / D₁)
    have hk_le : 2 ^ k ≤ d / D₁ := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : d / D₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d / D₁)
    have hD0_le_d : D₁ * 2 ^ k ≤ d := by
      calc D₁ * 2 ^ k ≤ D₁ * (d / D₁) := Nat.mul_le_mul_left D₁ hk_le
        _ ≤ d := Nat.mul_div_le d D₁
    have hd_le_2D0 : d ≤ 2 * (D₁ * 2 ^ k) := by
      have hrem : d < D₁ * (d / D₁ + 1) := by
        have := Nat.div_add_mod d D₁
        have := Nat.mod_lt d (by omega : 0 < D₁)
        nlinarith
      have hpow : d / D₁ + 1 ≤ 2 ^ (k + 1) := by omega
      have hmul : D₁ * (d / D₁ + 1) ≤ D₁ * 2 ^ (k + 1) := Nat.mul_le_mul_left D₁ hpow
      have h2 : D₁ * 2 ^ (k + 1) = 2 * (D₁ * 2 ^ k) := by rw [pow_succ]; ring
      omega
    have hk_range : k < Nat.log 2 X + 1 := by
      have hq_le_X : d / D₁ ≤ X := le_trans (Nat.div_le_self d D₁) (le_trans hd.1.1.2 hD_le_X)
      have hlog_le : Nat.log 2 (d / D₁) ≤ Nat.log 2 X := Nat.log_mono_right hq_le_X
      omega
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_range, le_trans hD0_le_d hd.1.1.2⟩, ?_⟩
    simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc]
    exact ⟨⟨⟨hd.1.1.1, hd_le_2D0⟩, hd.1.2⟩, hD0_le_d⟩
  have hKcard : (Kset.card : ℝ) ≤ 2 * logX := by
    have hc : Kset.card ≤ Nat.log 2 X + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlog2_pos : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hlog_bd : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hnat_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
    have hcr : (Kset.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast hc
    dsimp only [logX]; linarith
  have hbi_le : ∀ s : Finset ℕ,
      (∑ d ∈ s.biUnion (fun k => (oddSqfModuli (2 * (D₁ * 2 ^ k))).filter (fun d => D₁ * 2 ^ k ≤ d)), err d) ≤
      ∑ k ∈ s, ∑ d ∈ (oddSqfModuli (2 * (D₁ * 2 ^ k))).filter (fun d => D₁ * 2 ^ k ≤ d), err d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      set A := (oddSqfModuli (2 * (D₁ * 2 ^ a))).filter (fun d => D₁ * 2 ^ a ≤ d)
      set B := s.biUnion (fun k => (oddSqfModuli (2 * (D₁ * 2 ^ k))).filter (fun d => D₁ * 2 ^ k ≤ d))
      have hunion : (∑ d ∈ A ∪ B, err d) ≤ (∑ d ∈ A, err d) + ∑ d ∈ B, err d := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => herr_nn _))
      linarith only [hunion, ih]
  have hlarge : (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁), err d) ≤
      98000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by
    calc (∑ d ∈ (oddSqfModuli D).filter (fun d => ¬ d ≤ D₁), err d)
        ≤ ∑ d ∈ Kset.biUnion (fun k => (oddSqfModuli (2 * (D₁ * 2 ^ k))).filter (fun d => D₁ * 2 ^ k ≤ d)),
            err d :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => herr_nn _)
      _ ≤ ∑ k ∈ Kset, ∑ d ∈ (oddSqfModuli (2 * (D₁ * 2 ^ k))).filter (fun d => D₁ * 2 ^ k ≤ d), err d :=
          hbi_le Kset
      _ ≤ ∑ _k ∈ Kset, (49000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3) := by
          apply Finset.sum_le_sum; intro k hk
          have hk' := Finset.mem_filter.mp hk
          have hD1_le_D0 : D₁ ≤ D₁ * 2 ^ k := Nat.le_mul_of_pos_right D₁ (by positivity)
          have hD0_le_r : ((D₁ * 2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) ^ ((56 : ℝ) / 100) :=
            le_trans (by exact_mod_cast hk'.2) hD_le_r
          exact dyadic_block_rpow_bound hX100 hD1_ge1 hD1_half h2D1_lt hD1_le_D0 hD0_le_r
      _ = (Kset.card : ℝ) * (49000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * logX) * (49000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3) :=
          mul_le_mul_of_nonneg_right hKcard (by positivity)
      _ = 98000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by ring
  -- Combine small + large and absorb `100000 * logX^4 <= X^(1/100)`
  have hlog34 : logX ^ 3 ≤ logX ^ 4 := pow_le_pow_right₀ hlogX_ge1 (by norm_num)
  have hX73_nn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) := Real.rpow_nonneg hX_pos.le _
  have hsm4 : 5 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 3 ≤ 5 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by
    have := mul_le_mul_of_nonneg_left hlog34 hX73_nn; linarith only [this]
  have htot : (∑ d ∈ oddSqfModuli D, err d) ≤ 100000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by
    have hnn : 0 ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 := by positivity
    linarith only [hsplit, hsmall, hsm4, hlarge, hnn]
  have habsorb : 100000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4 ≤ (X : ℝ) ^ ((74 : ℝ) / 100) := by
    calc 100000 * (X : ℝ) ^ ((73 : ℝ) / 100) * logX ^ 4
        = (X : ℝ) ^ ((73 : ℝ) / 100) * (100000 * logX ^ 4) := by ring
      _ ≤ (X : ℝ) ^ ((73 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left hlog4 hX73_nn
      _ = (X : ℝ) ^ ((74 : ℝ) / 100) := by rw [← Real.rpow_add hX_pos]; norm_num
  exact htot.trans habsorb

end ExtendedTypeITheorem

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
