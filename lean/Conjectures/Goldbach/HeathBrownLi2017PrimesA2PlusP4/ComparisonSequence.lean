import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CongruenceDensity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Chebyshev lower bound on primeCounting from Mathlib Chebyshev.two_pow_le_lcmUpto. -/
theorem chebyshev_primeCounting_lower {n : ℕ} (hn : 7 ≤ n) :
    (n : ℝ) * Real.log 2 / Real.log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_le_iff₀ hlog_pos]
  have h1 := Nat.cast_le (α := ℝ).mpr (Chebyshev.two_pow_le_lcmUpto hn)
  have h2pow_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hlog_le := Real.log_le_log h2pow_pos h1
  have hlog_pow : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have hpsi := Chebyshev.psi_eq_log_lcmUpto n
  have hpsi_le : Chebyshev.psi (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * Real.log (n : ℝ) :=
    Chebyshev.psi_le_primeCounting_mul_log n
  linarith

/-- Elementary upper bound: sqrt n <= 2 * n / log n for all n >= 2. -/
lemma sqrt_le_two_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.sqrt n : ℝ) ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [le_div_iff₀ hlog_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_sqrt : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    have hsq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    ring
  have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hnat_sqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
    exact_mod_cast Nat.sqrt_le n
  have hmul : (Nat.sqrt n : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := by
    rw [hlog_sqrt]
    have h0 : 0 ≤ Real.log (Real.sqrt (n : ℝ)) := by
      apply Real.log_nonneg
      rw [Real.le_sqrt (by norm_num) hn_pos.le]
      norm_num
      exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hsq2 : Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) = 2 * (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    linarith
  linarith

/-- Chebyshev upper bound: primeCounting n <= 6 * n / log n for all n >= 2. -/
theorem chebyshev_primeCounting_upper {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 6 * (n : ℝ) / Real.log (n : ℝ) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcard_eq : Nat.primeCounting n = (Nat.primesLE n).card :=
    (Nat.primesLE_card_eq_primeCounting n).symm
  have hsplit : (Nat.primesLE n).card =
      ((Nat.primesLE n).filter (fun p => p ≤ Nat.sqrt n)).card +
      ((Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n)).card := by
    exact (Finset.card_filter_add_card_filter_not (s := Nat.primesLE n)
      (p := fun p => p ≤ Nat.sqrt n)).symm
  have hsmall : ((Nat.primesLE n).filter (fun p => p ≤ Nat.sqrt n)).card ≤ Nat.sqrt n := by
    have hsub : (Nat.primesLE n).filter (fun p => p ≤ Nat.sqrt n) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      have hprime : Nat.Prime p := Nat.prime_of_mem_primesLE hp.1
      exact ⟨hprime.one_le, hp.2⟩
    calc ((Nat.primesLE n).filter (fun p => p ≤ Nat.sqrt n)).card
        ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hsub
      _ = Nat.sqrt n := by simp
  have hbig : (((Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n)).card : ℝ) *
      (Real.log (n : ℝ) / 2) ≤ Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log n]
    have hsum_sub : ∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n), Real.log (p : ℝ) ≤
        ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      have hprime : Nat.Prime p := Nat.prime_of_mem_primesLE hp
      exact Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hlow : (((Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n)).card : ℝ) *
        (Real.log (n : ℝ) / 2) ≤
        ∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n), Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hlt : Nat.sqrt n < p := Nat.lt_of_not_ge hp.2
      have hsq_gt : n < p ^ 2 := by
        have h1 : n < (Nat.sqrt n + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt n
          nlinarith
        have h2 : Nat.sqrt n + 1 ≤ p := hlt
        nlinarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_lt : Real.log (n : ℝ) ≤ Real.log ((p : ℝ) ^ 2) :=
        Real.log_le_log hn_pos (by exact_mod_cast hsq_gt.le)
      rw [Real.log_pow] at hlog_lt
      push_cast at hlog_lt
      linarith
    exact le_trans hlow hsum_sub
  have htheta : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hlog4_lt : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    have hlog2 : Real.log 2 < 1 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have h2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      have h3 := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2
      rw [Real.log_exp] at h3
      exact h3
    linarith
  have hbig_bound : (((Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n)).card : ℝ) ≤
      4 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have h1 : (((Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n)).card : ℝ) *
        (Real.log (n : ℝ) / 2) ≤ 2 * (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    linarith
  have hsmall_bound : (((Nat.primesLE n).filter (fun p => p ≤ Nat.sqrt n)).card : ℝ) ≤
      2 * (n : ℝ) / Real.log (n : ℝ) :=
    le_trans (by exact_mod_cast hsmall) (sqrt_le_two_mul_div_log hn)
  have hsplit_r : (Nat.primeCounting n : ℝ) =
      (((Nat.primesLE n).filter (fun p => p ≤ Nat.sqrt n)).card : ℝ) +
      (((Nat.primesLE n).filter (fun p => ¬ p ≤ Nat.sqrt n)).card : ℝ) := by
    rw [hcard_eq, hsplit, Nat.cast_add]
  rw [hsplit_r]
  have hsum_eq : 2 * (n : ℝ) / Real.log (n : ℝ) + 4 * (n : ℝ) / Real.log (n : ℝ) =
      6 * (n : ℝ) / Real.log (n : ℝ) := by ring
  linarith

/-- Helper: log 2 >= 1/2. -/
lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
  linarith

/-- Upper bound on (oddPrimesIn X).card for X >= 256: at most 48 * X^(1/4) / log X. -/
theorem oddPrimesIn_card_upper {X : ℕ} (hX : 256 ≤ X) :
    ((oddPrimesIn X).card : ℝ) ≤ 48 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) := by
  set N := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX14_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have h256 : (4 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hpow : ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h256 (by norm_num)
    have h4eq : ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hN_ge4 : 4 ≤ N := Nat.le_floor hX14_ge4
  have hN_le : (N : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hsub : oddPrimesIn X ⊆ Nat.primesLE N := by
    intro p hp
    simp only [oddPrimesIn, Finset.mem_filter] at hp
    rcases hp with ⟨_, hp_prime, _, hp4⟩
    rw [Nat.mem_primesLE]
    refine ⟨?_, hp_prime⟩
    apply Nat.le_floor
    have hp4_r : (p : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hp4
    have hpow : ((p : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hp4_r (by norm_num)
    have hpeq : ((p : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (p : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      norm_num
    linarith
  have hcard_le : (oddPrimesIn X).card ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hsub
  have hpi := chebyshev_primeCounting_upper (n := N) (by omega)
  have hN_ge_pow : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (N : ℝ) := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 8) ≥ 2 := by
      have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (X : ℝ) := by
        have : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        linarith
      have hpow : ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) h256 (by norm_num)
      have h2eq : ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) = (2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hsq : (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    nlinarith
  have hlogN_ge : (1 : ℝ) / 8 * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
    have hpos8 : (0 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 8) := by positivity
    have h := Real.log_le_log hpos8 hN_ge_pow
    rw [Real.log_rpow hX_pos] at h
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc ((oddPrimesIn X).card : ℝ)
      ≤ (Nat.primeCounting N : ℝ) := by exact_mod_cast hcard_le
    _ ≤ 6 * (N : ℝ) / Real.log (N : ℝ) := hpi
    _ ≤ 6 * (X : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 8 * Real.log (X : ℝ)) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity) hlogN_ge
    _ = 48 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) := by ring

/-- Lower bound on mainTermA X for X >= 100000: at least (1/32) * X^(3/4) / log X. -/
theorem mainTermA_lower {X : ℕ} (hX : 100000 ≤ X) :
    (1 : ℝ) / 32 * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ) ≤ mainTermA X := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set P := Nat.floor (((X : ℝ) / 2) ^ ((1 : ℝ) / 4))
  have hP_ge14 : 14 ≤ P := by
    apply Nat.le_floor
    have h14 : (14 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) / 2 := by
      have : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hpow : ((14 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ ((X : ℝ) / 2) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h14 (by norm_num)
    have h14eq : ((14 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (14 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hP_le_r : (P : ℝ) ≤ ((X : ℝ) / 2) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hP4_le : P ^ 4 ≤ X / 2 := by
    have h1 : (P : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) / 2 := by
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg P) hP_le_r (by norm_num : (0 : ℝ) ≤ 4)
      rw [← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      simpa using hpow
    have h2 : (2 * P ^ 4 : ℕ) ≤ X := by
      have : ((2 * P ^ 4 : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  set S := (Nat.primesLE P).filter (fun p => p ≠ 2)
  have hS_sub : S ⊆ oddPrimesIn X := by
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp
    rcases hp with ⟨⟨hp_le, hp_prime⟩, hp_ne2⟩
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    have hp4 : p ^ 4 ≤ X := by
      have h1 : p ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hp_le 4
      omega
    have hpX : p ≤ X := by
      have h1 : p ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p
      omega
    simp only [oddPrimesIn, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp3, hpX⟩, hp_prime, hp_ne2, hp4⟩
  have hS_card : Nat.primeCounting P - 1 ≤ S.card := by
    have h2 : Nat.primesLE P ⊆ insert 2 S := by
      intro p hp
      by_cases hp2 : p = 2
      · subst hp2; simp
      · simp [S, hp, hp2]
    have hle := Finset.card_le_card h2
    have hle2 : (insert 2 S).card ≤ S.card + 1 := Finset.card_insert_le 2 S
    rw [Nat.primesLE_card_eq_primeCounting] at hle
    omega
  have hsqrt_lb : (1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Nat.sqrt (X / 2) / 2 : ℕ) : ℝ) := by
    have hX_half : (X : ℝ) / 2 - 1 ≤ ((X / 2 : ℕ) : ℝ) := by
      have h1 : 2 * (X / 2) + 1 ≥ X := by omega
      have h2 : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) + 1 ≥ (X : ℝ) := by exact_mod_cast h1
      linarith
    have hsq_half : (1 : ℝ) / 2 * (X : ℝ) ^ ((1 : ℝ) / 2) + 2 ≤ Real.sqrt ((X / 2 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hX12_ge : (300 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (300 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by
          have : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          linarith
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow
        exact hpow
      have hsq : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        norm_num
      nlinarith
    have hnat_sq : Real.sqrt ((X / 2 : ℕ) : ℝ) - 1 < (Nat.sqrt (X / 2) : ℝ) := by
      have hlt : (X / 2 : ℕ) < (Nat.sqrt (X / 2) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt (X / 2)
        nlinarith
      have hlt_r : ((X / 2 : ℕ) : ℝ) < ((Nat.sqrt (X / 2) : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsq_lt := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hlt_r
      rw [Real.sqrt_sq (by positivity)] at hsq_lt
      linarith
    have hdiv2 : (Nat.sqrt (X / 2) : ℝ) / 2 - 1 / 2 ≤ ((Nat.sqrt (X / 2) / 2 : ℕ) : ℝ) := by
      have h1 : 2 * (Nat.sqrt (X / 2) / 2) + 1 ≥ Nat.sqrt (X / 2) := by omega
      have h2 : (2 : ℝ) * ((Nat.sqrt (X / 2) / 2 : ℕ) : ℝ) + 1 ≥ (Nat.sqrt (X / 2) : ℝ) := by
        exact_mod_cast h1
      linarith
    linarith
  have hterm_lb : ∀ p ∈ S,
      (1 : ℝ) / 8 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) := by
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp
    rcases hp with ⟨⟨hp_le, hp_prime⟩, hp_ne2⟩
    have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    have hXp : X / 2 ≤ X - p ^ 4 := by
      have h1 : p ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hp_le 4
      omega
    have hM_ge : Nat.sqrt (X / 2) / 2 ≤ maxEvenIdx X p := by
      unfold maxEvenIdx
      exact Nat.div_le_div_right (Nat.sqrt_le_sqrt hXp)
    have hsub_ge : maxEvenIdx X p ≤ 2 * (maxEvenIdx X p - maxEvenIdx X p / p) := by
      have hdiv_le : 3 * (maxEvenIdx X p / p) ≤ maxEvenIdx X p := by
        calc 3 * (maxEvenIdx X p / p) ≤ p * (maxEvenIdx X p / p) := Nat.mul_le_mul_right _ hp3
          _ ≤ maxEvenIdx X p := Nat.mul_div_le _ _
      omega
    have hsub_r : (maxEvenIdx X p : ℝ) / 2 ≤ ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) := by
      have hcast : (maxEvenIdx X p : ℝ) ≤ 2 * ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) := by
        exact_mod_cast hsub_ge
      linarith
    have hM_r : ((Nat.sqrt (X / 2) / 2 : ℕ) : ℝ) ≤ (maxEvenIdx X p : ℝ) := by exact_mod_cast hM_ge
    linarith
  have hS_card_lb : (1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) ≤ (S.card : ℝ) := by
    have hpi := chebyshev_primeCounting_lower (n := P) (by omega)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
    have hlogP_le : Real.log (P : ℝ) ≤ (1 : ℝ) / 4 * Real.log (X : ℝ) := by
      have hPleX : (P : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (X : ℝ) / 2 ≤ (X : ℝ) := by linarith
        exact le_trans hP_le_r (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
      have hlog := Real.log_le_log hP_pos hPleX
      rw [Real.log_rpow hX_pos] at hlog
      exact hlog
    have hP_lb : (1 : ℝ) / 2 * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (P : ℝ) := by
      have h1 : ((X : ℝ) / 2) ^ ((1 : ℝ) / 4) - 1 < (P : ℝ) := Nat.sub_one_lt_floor _
      have hhalf14 : (3 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ ((X : ℝ) / 2) ^ ((1 : ℝ) / 4) := by
        have hcoef : ((3 : ℝ) / 4) ^ (4 : ℕ) ≤ (1 : ℝ) / 2 := by norm_num
        have hmul : ((3 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (X : ℝ) / 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hX_pos.le]
          norm_num
          nlinarith
        have hpow := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
        norm_num at hpow
        exact hpow
      have hX14_ge16 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h16 : (16 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
          have : (100000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
          linarith
        have hpow := Real.rpow_le_rpow (by positivity) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow
        exact hpow
      linarith
    have hpi_ge_half : (1 : ℝ) / 2 * ((P : ℝ) * Real.log 2 / Real.log (P : ℝ)) ≤
        (Nat.primeCounting P : ℝ) - 1 := by
      have hlogP_lt_P : 2 ≤ (P : ℝ) * Real.log 2 / Real.log (P : ℝ) := by
        rw [le_div_iff₀ hlogP_pos]
        have hlogP_le_sqrt : Real.log (P : ℝ) ≤ (P : ℝ) / 4 := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (P : ℝ) / 8)
          have hlog8 : Real.log 8 < 9 / 4 := by
            have he1 : (2.7 : ℝ) < Real.exp 1 := by
              have := Real.exp_one_gt_d9
              linarith
            have h16 : (16 : ℝ) < Real.exp 3 := by
              have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
                rw [← Real.exp_nat_mul]
                norm_num
              rw [he3]
              nlinarith [sq_nonneg (Real.exp 1)]
            have hlog16 : Real.log 16 < 3 := by
              have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 16) h16
              rwa [Real.log_exp] at h
            have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            have h16' : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h8, Real.log_pow]
            rw [h16', Real.log_pow] at hlog16
            push_cast at hlog16 ⊢
            linarith
          have hP8 : Real.log ((P : ℝ) / 8) = Real.log (P : ℝ) - Real.log 8 :=
            Real.log_div hP_pos.ne' (by norm_num)
          have hP_ge14_r : (14 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge14
          linarith
        have hlog2 := half_le_log_two
        nlinarith
      linarith
    have hS_r : (Nat.primeCounting P : ℝ) - 1 ≤ (S.card : ℝ) := by
      have h1 : Nat.primeCounting P ≤ S.card + 1 := by omega
      have h2 : (Nat.primeCounting P : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hfrac : (1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) ≤
        (1 : ℝ) / 2 * ((P : ℝ) * Real.log 2 / Real.log (P : ℝ)) := by
      have hnum : (1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (P : ℝ) * Real.log 2 := by
        have hlog2 := half_le_log_two
        nlinarith
      have hdiv : (1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4 * Real.log (X : ℝ)) ≤
          (P : ℝ) * Real.log 2 / Real.log (P : ℝ) := by
        apply div_le_div₀ (by positivity) hnum hlogP_pos hlogP_le
      have hsimp : (1 : ℝ) / 2 * ((1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) /
          ((1 : ℝ) / 4 * Real.log (X : ℝ))) =
          (1 : ℝ) / 2 * ((X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ)) := by ring
      have hlhs_eq : (1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) =
          (1 : ℝ) / 4 * ((X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ)) := by ring
      have hpos_rhs : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) := by positivity
      rw [hlhs_eq]
      linarith
    linarith
  have hmain_ge : (S.card : ℝ) * ((1 : ℝ) / 8 * (X : ℝ) ^ ((1 : ℝ) / 2)) ≤ mainTermA X := by
    unfold mainTermA
    calc (S.card : ℝ) * ((1 : ℝ) / 8 * (X : ℝ) ^ ((1 : ℝ) / 2))
        = ∑ _p ∈ S, ((1 : ℝ) / 8 * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) :=
          Finset.sum_le_sum hterm_lb
      _ ≤ ∑ p ∈ oddPrimesIn X, ((maxEvenIdx X p - maxEvenIdx X p / p : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => Nat.cast_nonneg _)
  have hmul_pow : (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hX_pos]
    norm_num
  calc (1 : ℝ) / 32 * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)
      = ((1 : ℝ) / 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ)) *
          ((1 : ℝ) / 8 * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [← hmul_pow]; ring
    _ ≤ (S.card : ℝ) * ((1 : ℝ) / 8 * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hS_card_lb (by positivity)
    _ ≤ mainTermA X := hmain_ge

/-- Combined asymptotic Type I error bound using Chebyshev upper bound on oddPrimesIn X. -/
theorem typeI_error_asymptotic {X D : ℕ} (hX : 256 ≤ X) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * mainTermA X|) ≤
      96 * (D : ℝ) * (Real.log (D : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) +
        (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (D : ℝ) + 1) ^ 3 := by
  have h1 := typeI_error_sum_bound X hD
  have h2 := oddPrimesIn_card_upper hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) hX_pos.le, sq]
    exact_mod_cast Nat.sqrt_le X
  have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ (D : ℝ))
    linarith
  have hterm1 : 2 * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((oddPrimesIn X).card : ℝ) ≤
      96 * (D : ℝ) * (Real.log (D : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (D : ℝ) * (Real.log (D : ℝ) + 1))
    calc 2 * (D : ℝ) * (Real.log (D : ℝ) + 1) * ((oddPrimesIn X).card : ℝ)
        ≤ 2 * (D : ℝ) * (Real.log (D : ℝ) + 1) *
            (48 * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ)) := hmul
      _ = 96 * (D : ℝ) * (Real.log (D : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 4) / Real.log (X : ℝ) := by
          ring
  have hterm2 : (Nat.sqrt X : ℝ) * (Real.log (D : ℝ) + 1) ^ 3 ≤
      (X : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (D : ℝ) + 1) ^ 3 :=
    mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
  linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-!
# Comparison Sequence for Heath-Brown and Li (2017)

We construct the completely multiplicative comparison weight `rhoCM n` extending the
local congruence density `rho` on odd primes:
  rhoCM(p) = 2 if p = 1 mod 4, 0 if p = 3 mod 4 or p = 2.
Through the exact Dirichlet convolution `rhoCM = r1 * hConv` (where `r1 n = sum_{d | n} chi4 d`),
we prove:
1. Elementary truncated sum asymptotic `sum_{n <= Y} rhoCM n = C2 * Y + O(Y^(3/4))` with `C2 >= 1/6`.
2. Weighted truncated sum asymptotic `sum_{n <= Y} rhoCM n * n^(-1/4) = (4/3) * C2 * Y^(3/4) + O(Y^(1/2))`.
3. Power-saving Type I error bound for the normalized comparison sequence `compSeq X n`
   matching the exact local density `rho d / d` of `repCount X n`.
4. Lower bound `sum_{p <= X prime} compSeq X p >= c_B * X^(3/4) / (log X)^2` from GRH in APs.
-/

/-- Completely multiplicative extension of rho on odd primes:
2^(Omega(n)) if all prime factors of n are 1 mod 4, and 0 otherwise. -/
def rhoCM (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if ∀ q ∈ n.primeFactors, q % 4 = 1 then 2 ^ n.primeFactorsList.length
  else 0

lemma rhoCM_zero : rhoCM 0 = 0 := by simp [rhoCM]

lemma rhoCM_one : rhoCM 1 = 1 := by simp [rhoCM]

lemma rhoCM_prime {p : ℕ} (hp : Nat.Prime p) :
    rhoCM p = if p % 4 = 1 then 2 else 0 := by
  unfold rhoCM
  rw [if_neg hp.ne_zero]
  have hpf : p.primeFactors = {p} := hp.primeFactors
  have hlen : p.primeFactorsList.length = 1 := by
    rw [Nat.primeFactorsList_prime hp]; rfl
  simp only [hpf, Finset.mem_singleton, forall_eq, hlen, pow_one]

lemma rhoCM_mul (m n : ℕ) : rhoCM (m * n) = rhoCM m * rhoCM n := by
  by_cases hm : m = 0
  · subst hm; simp [rhoCM]
  by_cases hn : n = 0
  · subst hn; simp [rhoCM]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  unfold rhoCM
  rw [if_neg hmn, if_neg hm, if_neg hn]
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm hn
  have hlen : (m * n).primeFactorsList.length =
      m.primeFactorsList.length + n.primeFactorsList.length := by
    have hperm := Nat.perm_primeFactorsList_mul hm hn
    rw [hperm.length_eq, List.length_append]
  by_cases h1 : ∀ q ∈ m.primeFactors, q % 4 = 1
  · by_cases h2 : ∀ q ∈ n.primeFactors, q % 4 = 1
    · have h12 : ∀ q ∈ (m * n).primeFactors, q % 4 = 1 := by
        rw [hpf]; intro q hq
        rcases Finset.mem_union.mp hq with hqm | hqn
        · exact h1 q hqm
        · exact h2 q hqn
      rw [if_pos h12, if_pos h1, if_pos h2, hlen, pow_add]
    · have hnot : ¬ ∀ q ∈ (m * n).primeFactors, q % 4 = 1 := by
        intro hall; apply h2; intro q hq
        exact hall q (hpf ▸ Finset.mem_union_right _ hq)
      rw [if_neg hnot, if_pos h1, if_neg h2, mul_zero]
  · have hnot : ¬ ∀ q ∈ (m * n).primeFactors, q % 4 = 1 := by
      intro hall; apply h1; intro q hq
      exact hall q (hpf ▸ Finset.mem_union_left _ hq)
    rw [if_neg hnot, if_neg h1, zero_mul]

lemma rhoCM_pow (n k : ℕ) : rhoCM (n ^ k) = (rhoCM n) ^ k := by
  induction k with
  | zero => simp [rhoCM_one]
  | succ k ih => rw [pow_succ, pow_succ, rhoCM_mul, ih]

lemma rhoCM_eq_rho_of_odd_sqf {d : ℕ} (hodd : Odd d) (hsqf : Squarefree d) :
    rhoCM d = rho d := by
  have hd_ne : d ≠ 0 := hsqf.ne_zero
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; rw [rhoCM_one, rho_one]
    · have hd2 : 2 ≤ d := by omega
      set p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      set m := d / p
      have hdm : d = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm_lt : m < d := Nat.div_lt_self (by omega) hp.one_lt
      have hm_ne : m ≠ 0 := by intro h; rw [h, mul_zero] at hdm; exact hd_ne hdm
      have hp_odd : Odd p := Odd.of_dvd_nat hodd hpd
      have hm_odd : Odd m := Odd.of_dvd_nat hodd ⟨p, by rw [mul_comm]; exact hdm⟩
      have hm_sqf : Squarefree m := hsqf.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hdm⟩
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hp2 : p * p ∣ d := by
          rcases hpm with ⟨k, hk⟩
          exact ⟨k, by rw [hdm, hk]; ring⟩
        exact hp.not_isUnit (hsqf p hp2)
      have hmul_rho : rho (p * m) = rho p * rho m := rho_mul_of_coprime hcop
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hp_odd; rcases hp_odd with ⟨k, hk⟩; omega
      have hrho_p : rho p = if p % 4 = 1 then 2 else 0 := by
        rcases hp.eq_two_or_odd with h2 | hmod2
        · exact absurd h2 hp_ne2
        · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases h4 with h1 | h3
          · rw [if_pos h1, rho_prime_eq_two hp h1]
          · rw [if_neg (by omega), rho_prime_eq_zero hp h3]
      rw [hdm, rhoCM_mul, hmul_rho, rhoCM_prime hp, hrho_p, ih m hm_lt hm_odd hm_sqf hm_ne]

/-- Non-principal Dirichlet character mod 4 taking values in Int. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have h : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  rw [h]
  have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

lemma chi4_pow (n k : ℕ) : chi4 (n ^ k) = (chi4 n) ^ k := by
  induction k with
  | zero => simp [chi4]
  | succ k ih => rw [pow_succ, pow_succ, chi4_mul, ih]

lemma abs_sum_chi4_Icc_le_one (a b : ℕ) :
    |(∑ n ∈ Finset.Icc a b, (chi4 n : ℝ))| ≤ 1 := by
  have hprefix : ∀ N : ℕ, ∑ n ∈ Finset.range N, (chi4 n : ℝ) =
      if N % 4 = 2 ∨ N % 4 = 3 then 1 else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold chi4
      have hN : N % 4 < 4 := Nat.mod_lt N (by norm_num)
      have hN1 : (N + 1) % 4 = (N % 4 + 1) % 4 := by omega
      rw [hN1]
      interval_cases (N % 4) <;> norm_num
  by_cases hab : a ≤ b
  · have hsplit : ∑ n ∈ Finset.Icc a b, (chi4 n : ℝ) =
        (∑ n ∈ Finset.range (b + 1), (chi4 n : ℝ)) - ∑ n ∈ Finset.range a, (chi4 n : ℝ) := by
      have hdisj : Disjoint (Finset.range a) (Finset.Icc a b) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.range a ∪ Finset.Icc a b = Finset.range (b + 1) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    rw [hsplit, hprefix (b + 1), hprefix a]
    split_ifs <;> norm_num
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, abs_zero]
    norm_num

/-- Divisor sum r1 n = sum_{d | n} chi4 d. -/
def r1 (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, chi4 d

lemma r1_zero : r1 0 = 0 := by simp [r1]

lemma r1_one : r1 1 = 1 := by simp [r1, chi4]

lemma r1_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    r1 (m * n) = r1 m * r1 n := by
  unfold r1
  rw [hcop.divisors_mul, Finset.sum_map, Finset.sum_mul_sum]
  have h1 : ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi4 (x.1.1 * x.1.2) =
      ∑ x ∈ m.divisors ×ˢ n.divisors, chi4 (x.1 * x.2) :=
    Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun x => chi4 (x.1 * x.2))
  change ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi4 (x.1.1 * x.1.2) = _
  rw [h1, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  exact chi4_mul a b

lemma r1_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    r1 (q ^ k) = ∑ j ∈ Finset.range (k + 1), (chi4 q) ^ j := by
  unfold r1
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  exact chi4_pow q j

/-- Alternating Leibniz truncated sum for L(1, chi4). -/
noncomputable def leibnizPartial (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ)

lemma leibniz_even_mono : Monotone (fun m : ℕ => leibnizPartial (2 * m)) := by
  apply monotone_nat_of_le_succ
  intro m
  unfold leibnizPartial
  have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev]; norm_num
  rw [hev, hodd]
  have hpos1 : (0 : ℝ) < ((2 * (2 * m) + 1 : ℕ) : ℝ) := by positivity
  have hle : ((2 * (2 * m) + 1 : ℕ) : ℝ) ≤ ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * (2 * m) + 1 ≤ 2 * (2 * m + 1) + 1)
  have hdiv : (1 : ℝ) / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) ≤
      (1 : ℝ) / ((2 * (2 * m) + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hpos1 hle
  have hneg : (-1 : ℝ) / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) =
      -((1 : ℝ) / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ)) := by ring
  rw [hneg]
  linarith

lemma leibniz_odd_anti : Antitone (fun m : ℕ => leibnizPartial (2 * m + 1)) := by
  apply antitone_nat_of_succ_le
  intro m
  unfold leibnizPartial
  have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  have hev : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
    rw [pow_succ, hodd]; norm_num
  rw [hodd, hev]
  have hpos1 : (0 : ℝ) < ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by positivity
  have hle : ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) ≤ ((2 * (2 * m + 1 + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * (2 * m + 1) + 1 ≤ 2 * (2 * m + 1 + 1) + 1)
  have hdiv : (1 : ℝ) / ((2 * (2 * m + 1 + 1) + 1 : ℕ) : ℝ) ≤
      (1 : ℝ) / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := one_div_le_one_div_of_le hpos1 hle
  have hneg : (-1 : ℝ) / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) =
      -((1 : ℝ) / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ)) := by ring
  rw [hneg]
  linarith

lemma leibniz_even_le_odd (m n : ℕ) :
    leibnizPartial (2 * m) ≤ leibnizPartial (2 * n + 1) := by
  set k := max m n
  have h1 : leibnizPartial (2 * m) ≤ leibnizPartial (2 * k) := leibniz_even_mono (le_max_left m n)
  have h2 : leibnizPartial (2 * k + 1) ≤ leibnizPartial (2 * n + 1) := leibniz_odd_anti (le_max_right m n)
  have h3 : leibnizPartial (2 * k) ≤ leibnizPartial (2 * k + 1) := by
    unfold leibnizPartial
    rw [Finset.sum_range_succ]
    have hev : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hev]
    have : (0 : ℝ) ≤ 1 / ((2 * (2 * k) + 1 : ℕ) : ℝ) := by positivity
    linarith
  linarith

/-- The constant L(1, chi4) defined as the supremum of even Leibniz truncated sums. -/
noncomputable def L4Const : ℝ :=
  ⨆ m : ℕ, leibnizPartial (2 * m)

lemma L4Const_bounds : (2 : ℝ) / 3 ≤ L4Const ∧ L4Const ≤ 1 := by
  have hbdd : BddAbove (Set.range (fun m : ℕ => leibnizPartial (2 * m))) := by
    refine ⟨leibnizPartial 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact leibniz_even_le_odd m 0
  constructor
  · have h1 : leibnizPartial (2 * 1) ≤ L4Const := le_ciSup hbdd 1
    have hval : leibnizPartial 2 = (2 : ℝ) / 3 := by
      unfold leibnizPartial
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    linarith
  · have h1 : L4Const ≤ leibnizPartial 1 := by
      apply ciSup_le
      intro m
      exact leibniz_even_le_odd m 0
    have hval : leibnizPartial 1 = 1 := by
      unfold leibnizPartial
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
    linarith

lemma abs_sum_chi4_div_sub_L4Const {M : ℕ} (hM : 1 ≤ M) :
    |(∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ)) - L4Const| ≤ 1 / (M : ℝ) := by
  set K := (M + 1) / 2
  have hsum_eq : ∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ) = leibnizPartial K := by
    have hodd_sum : ∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ) =
        ∑ d ∈ (Finset.Icc 1 M).filter (fun d => d % 2 = 1), (chi4 d : ℝ) / (d : ℝ) := by
      symm; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      by_cases hodd : d % 2 = 1
      · rw [if_pos hodd]
      · rw [if_neg hodd]
        unfold chi4
        have : d % 4 ≠ 1 ∧ d % 4 ≠ 3 := by omega
        rw [if_neg this.1, if_neg this.2]; simp
    rw [hodd_sum]
    unfold leibnizPartial
    symm
    apply Finset.sum_bij (fun k _ => 2 * k + 1)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      refine ⟨d / 2, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro k _
      unfold chi4
      by_cases hk : k % 2 = 0
      · have h1 : (2 * k + 1) % 4 = 1 := by omega
        have hp : (-1 : ℝ) ^ k = 1 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
          rw [pow_mul]; norm_num
        rw [if_pos h1, hp]; simp
      · have h3 : (2 * k + 1) % 4 = 3 := by omega
        have hp : (-1 : ℝ) ^ k = -1 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
          rw [pow_succ, pow_mul]; norm_num
        rw [if_neg (by omega), if_pos h3, hp]; simp
  rw [hsum_eq]
  have hbdd : BddAbove (Set.range (fun m : ℕ => leibnizPartial (2 * m))) := by
    refine ⟨leibnizPartial 1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact leibniz_even_le_odd m 0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  rcases Nat.even_or_odd K with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hK : K = 2 * m := by omega
    rw [hK]
    have hle1 : leibnizPartial (2 * m) ≤ L4Const := le_ciSup hbdd m
    have hle2 : L4Const ≤ leibnizPartial (2 * m + 1) := by
      apply ciSup_le; intro n; exact leibniz_even_le_odd n m
    have hdiff : leibnizPartial (2 * m + 1) - leibnizPartial (2 * m) =
        1 / ((2 * (2 * m) + 1 : ℕ) : ℝ) := by
      unfold leibnizPartial
      rw [Finset.sum_range_succ]
      have hev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [hev]; ring
    have hden : (M : ℝ) ≤ ((2 * (2 * m) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ 2 * (2 * m) + 1)
    have hstep : 1 / ((2 * (2 * m) + 1 : ℕ) : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos hden
    rw [abs_le]
    constructor <;> linarith
  · rw [hm]
    have hle1 : L4Const ≤ leibnizPartial (2 * m + 1) := by
      apply ciSup_le; intro n; exact leibniz_even_le_odd n m
    have hle2 : leibnizPartial (2 * (m + 1)) ≤ L4Const := le_ciSup hbdd (m + 1)
    have hdiff : leibnizPartial (2 * m + 1) - leibnizPartial (2 * (m + 1)) =
        1 / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by
      unfold leibnizPartial
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m, Finset.sum_range_succ (n := 2 * m + 1)]
      have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hodd]; ring
    have hden : (M : ℝ) ≤ ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ 2 * (2 * m + 1) + 1)
    have hstep : 1 / ((2 * (2 * m + 1) + 1 : ℕ) : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hM_pos hden
    rw [abs_le]
    constructor <;> linarith

/-- Elementary Dirichlet hyperbola bound for sum_{n <= Y} r1 n. -/
theorem sum_r1_asymptotic {Y : ℕ} (hY : 1 ≤ Y) :
    |(∑ n ∈ Finset.Icc 1 Y, (r1 n : ℝ)) - L4Const * (Y : ℝ)| ≤ 4 * Real.sqrt (Y : ℝ) := by
  set M := Nat.sqrt Y
  have hM : 1 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hM_sq : M * M ≤ Y := Nat.sqrt_le Y
  have hY_lt : Y < (M + 1) * (M + 1) := Nat.lt_succ_sqrt Y
  -- Rewrite sum_{n <= Y} r1 n = sum_{(d, k) : d*k <= Y} chi4 d
  set D := ((Finset.Icc 1 Y) ×ˢ (Finset.Icc 1 Y)).filter (fun dk => dk.1 * dk.2 ≤ Y)
  have hsum_D : ∑ n ∈ Finset.Icc 1 Y, (r1 n : ℝ) = ∑ dk ∈ D, (chi4 dk.1 : ℝ) := by
    unfold r1
    simp_rw [Int.cast_sum]
    rw [Finset.sum_sigma']
    apply Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 / x.2))
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hd_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hd_le : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.1
      exact ⟨⟨⟨hd_pos, by omega⟩, ⟨Nat.div_pos hd_le hd_pos, (Nat.div_le_self x.1 x.2).trans hx.1.2⟩⟩,
        by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
      have hfst : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have hsnd : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd heq
      have hx1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, hsnd, hfst]
      cases x₁; cases x₂; simp only at hfst hx1; subst hfst; subst hx1; rfl
    · intro dk hdk
      simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
      refine ⟨⟨dk.1 * dk.2, dk.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨by nlinarith, hdk.2⟩, ⟨dk.2, rfl⟩, by nlinarith⟩
      · exact Prod.ext rfl (Nat.mul_div_cancel_left dk.2 (by linarith [hdk.1.1.1] : 0 < dk.1))
    · intro _ _; rfl
  -- Partition D into d <= M and d > M (which forces k <= M)
  have hpart : ∑ dk ∈ D, (chi4 dk.1 : ℝ) =
      (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) * ((Y / d : ℕ) : ℝ)) +
      (∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ)) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not D (fun dk => dk.1 ≤ M) (fun dk => (chi4 dk.1 : ℝ))).symm
    rw [hsplit]
    congr 1
    · have hbij1 : ∑ dk ∈ D.filter (fun dk => dk.1 ≤ M), (chi4 dk.1 : ℝ) =
          ∑ d ∈ Finset.Icc 1 M, ∑ _k ∈ Finset.Icc 1 (Y / d), (chi4 d : ℝ) := by
        symm
        rw [Finset.sum_sigma']
        apply Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.1, x.2))
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
          simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hdm : x.1 ≤ Y := le_trans hx.1.2 (by nlinarith)
          have hmul : x.1 * x.2 ≤ Y := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hx.2.2
            linarith
          exact ⟨⟨⟨⟨hx.1.1, hdm⟩, ⟨hx.2.1, le_trans hx.2.2 (Nat.div_le_self Y x.1)⟩⟩, hmul⟩, hx.1.2⟩
        · intro x₁ _ x₂ _ heq
          cases x₁; cases x₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
        · intro dk hdk
          simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
          refine ⟨⟨dk.1, dk.2⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc]
          exact ⟨⟨hdk.1.1.1.1, hdk.2⟩, ⟨hdk.1.1.2.1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩⟩
        · intro _ _; rfl
      rw [hbij1]
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
      simp
    · symm
      rw [Finset.sum_sigma']
      apply Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1))
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
        simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hkm : x.1 ≤ Y := le_trans hx.1.2 (by nlinarith)
        have hmul : x.2 * x.1 ≤ Y := (Nat.le_div_iff_mul_le (by omega : 0 < x.1)).mp hx.2.2
        exact ⟨⟨⟨⟨by omega, le_trans hx.2.2 (Nat.div_le_self Y x.1)⟩, ⟨hx.1.1, hkm⟩⟩, hmul⟩, by omega⟩
      · intro x₁ _ x₂ _ heq
        cases x₁; cases x₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
      · intro dk hdk
        simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdk
        have hk_le : dk.2 ≤ M := by
          by_contra hgt
          have : (M + 1) * (M + 1) ≤ dk.1 * dk.2 := Nat.mul_le_mul (by omega) (by omega)
          omega
        refine ⟨⟨dk.2, dk.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hdk.1.1.2.1, hk_le⟩, ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr hdk.1.2⟩⟩
      · intro _ _; rfl
  rw [hsum_D, hpart]
  -- Bound the two error parts
  have hS2 : |∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ)| ≤ (M : ℝ) := by
    calc |∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 M, |∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => abs_sum_chi4_Icc_le_one (M + 1) (Y / k))
      _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hS1_frac : |(∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) * ((Y / d : ℕ) : ℝ)) -
      (Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ))| ≤ (M : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 M, ((chi4 d : ℝ) * ((Y / d : ℕ) : ℝ) - (Y : ℝ) * ((chi4 d : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 M, |(chi4 d : ℝ) * ((Y / d : ℕ) : ℝ) - (Y : ℝ) * ((chi4 d : ℝ) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          simp only [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hrew2 : (chi4 d : ℝ) * ((Y / d : ℕ) : ℝ) - (Y : ℝ) * ((chi4 d : ℝ) / (d : ℝ)) =
              (chi4 d : ℝ) * (((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)) := by ring
          rw [hrew2, abs_mul]
          have hchi_le : |(chi4 d : ℝ)| ≤ 1 := by
            unfold chi4; split_ifs <;> norm_num
          have hfrac : |((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)| ≤ 1 := by
            have h1 : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd_pos]
              exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le Y d)
            have h2 : (Y : ℝ) / (d : ℝ) ≤ ((Y / d : ℕ) : ℝ) + 1 := by
              rw [div_le_iff₀ hd_pos]
              have hlt : Y < d * (Y / d + 1) := by
                have := Nat.lt_div_mul_add (a := Y) (by omega : 0 < d)
                nlinarith
              have : (Y : ℝ) ≤ (d : ℝ) * (((Y / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
              linarith
            rw [abs_le]; constructor <;> linarith
          calc |(chi4 d : ℝ)| * |((Y / d : ℕ) : ℝ) - (Y : ℝ) / (d : ℝ)|
              ≤ 1 * 1 := mul_le_mul hchi_le hfrac (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
      _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hL4_err : |(Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ)) - L4Const * (Y : ℝ)| ≤
      (Y : ℝ) / (M : ℝ) := by
    have hrew3 : (Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ)) - L4Const * (Y : ℝ) =
        (Y : ℝ) * ((∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ)) - L4Const) := by ring
    rw [hrew3, abs_mul, abs_of_nonneg (Nat.cast_nonneg Y)]
    calc (Y : ℝ) * |(∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ)) - L4Const|
        ≤ (Y : ℝ) * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_sum_chi4_div_sub_L4Const hM) (Nat.cast_nonneg Y)
      _ = (Y : ℝ) / (M : ℝ) := by ring
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg M) (Nat.cast_nonneg Y), sq]
    exact_mod_cast hM_sq
  have hY_div_M : (Y : ℝ) / (M : ℝ) ≤ 2 * Real.sqrt (Y : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [div_le_iff₀ hM_pos]
    have hsqrt_le : Real.sqrt (Y : ℝ) ≤ (M : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (Y : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith : Y ≤ (M + 1) ^ 2)
      push_cast at this; linarith
    have hM1_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hY_eq : (Y : ℝ) = Real.sqrt (Y : ℝ) * Real.sqrt (Y : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg Y)).symm
    nlinarith [Real.sqrt_nonneg (Y : ℝ)]
  have htri : |((∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) * ((Y / d : ℕ) : ℝ)) +
      (∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ))) -
      L4Const * (Y : ℝ)| ≤
      |(∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) * ((Y / d : ℕ) : ℝ)) -
        (Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ))| +
      |(Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ)) - L4Const * (Y : ℝ)| +
      |∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ)| := by
    set A := ∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) * ((Y / d : ℕ) : ℝ)
    set B := (Y : ℝ) * (∑ d ∈ Finset.Icc 1 M, (chi4 d : ℝ) / (d : ℝ))
    set C := ∑ k ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc (M + 1) (Y / k), (chi4 d : ℝ)
    have h1 : A + C - L4Const * (Y : ℝ) = (A - B) + (B - L4Const * (Y : ℝ)) + C := by ring
    rw [h1]
    calc |(A - B) + (B - L4Const * (Y : ℝ)) + C|
        ≤ |(A - B) + (B - L4Const * (Y : ℝ))| + |C| := abs_add_le _ _
      _ ≤ |A - B| + |B - L4Const * (Y : ℝ)| + |C| := by linarith [abs_add_le (A - B) (B - L4Const * (Y : ℝ))]
  linarith

/-- Prime-power values of the multiplicative convolution factor hConv with rhoCM = r1 * hConv. -/
def hPrimePow (q k : ℕ) : ℤ :=
  if k = 0 then 1
  else if q = 2 then (if k = 1 then -1 else 0)
  else if q % 4 = 3 then (if k = 2 then -1 else 0)
  else if q % 4 = 1 then (if k = 1 then 0 else (2 : ℤ) ^ (k - 2))
  else 0

/-- Multiplicative convolution factor hConv satisfying rhoCM = r1 * hConv. -/
def hConv (n : ℕ) : ℤ :=
  if n = 0 then 0
  else ∏ q ∈ n.primeFactors, hPrimePow q (n.factorization q)

lemma hConv_zero : hConv 0 = 0 := by simp [hConv]

lemma hConv_one : hConv 1 = 1 := by simp [hConv]

lemma hConv_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    hConv (q ^ k) = hPrimePow q k := by
  by_cases hk : k = 0
  · subst hk; simp [hConv, hPrimePow]
  · unfold hConv
    rw [if_neg (pow_ne_zero k hq.ne_zero), Nat.primeFactors_pow q hk, hq.primeFactors,
      Finset.prod_singleton, hq.factorization_pow, Finsupp.single_eq_same]

lemma hConv_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    hConv (m * n) = hConv m * hConv n := by
  by_cases hm : m = 0
  · subst hm; simp [hConv]
  by_cases hn : n = 0
  · subst hn; simp [hConv]
  unfold hConv
  rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, Nat.primeFactors_mul hm hn]
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.prod_union hdisj]
  congr 1
  · apply Finset.prod_congr rfl; intro q hq
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    have h0 : n.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hdvd; exact Finset.disjoint_left.mp hdisj hq (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdvd, hn⟩))
    rw [h0, add_zero]
  · apply Finset.prod_congr rfl; intro q hq
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    have h0 : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hdvd; exact Finset.disjoint_right.mp hdisj hq (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdvd, hm⟩))
    rw [h0, zero_add]

lemma rhoCM_eq_conv_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    (rhoCM (q ^ k) : ℤ) = ∑ j ∈ Finset.range (k + 1), r1 (q ^ (k - j)) * hPrimePow q j := by
  by_cases hq2 : q = 2
  · subst hq2
    have hr1_2 : ∀ m : ℕ, r1 (2 ^ m) = 1 := by
      intro m
      rw [r1_prime_pow Nat.prime_two]
      have hchi2 : chi4 2 = 0 := by simp [chi4]
      rw [hchi2, Finset.sum_range_succ']
      simp [zero_pow]
    cases k with
    | zero => simp [rhoCM_one, r1_one, hPrimePow]
    | succ k =>
      have hrho0 : rhoCM (2 ^ (k + 1)) = 0 := by
        rw [rhoCM_pow, rhoCM_prime Nat.prime_two]; norm_num
      rw [hrho0, Nat.cast_zero]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range k, r1 (2 ^ (k + 1 - (j + 1 + 1))) * hPrimePow 2 (j + 1 + 1) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        unfold hPrimePow; simp
      rw [hrest, zero_add, hr1_2, hr1_2]
      unfold hPrimePow; norm_num
  · rcases hq.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hq2
    · have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h4 with hq1 | hq3
      · have hr1_1 : ∀ m : ℕ, r1 (q ^ m) = (m : ℤ) + 1 := by
          intro m
          rw [r1_prime_pow hq]
          have hchi : chi4 q = 1 := by unfold chi4; rw [if_pos hq1]
          simp [hchi]
        have hrho1 : (rhoCM (q ^ k) : ℤ) = (2 : ℤ) ^ k := by
          rw [rhoCM_pow, rhoCM_prime hq, if_pos hq1]; push_cast; rfl
        rw [hrho1]
        induction k with
        | zero => simp [r1_one, hPrimePow]
        | succ k _ =>
          cases k with
          | zero =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            have h1 : r1 q = 2 := by simpa using hr1_1 1
            simp [r1_one, h1, hPrimePow, hq2, hq1]
          | succ m =>
            have hstep : ∀ n : ℕ,
                ∑ j ∈ Finset.range (n + 2), ((n + 1 - j : ℕ) + 1 : ℤ) * hPrimePow q j =
                  (2 : ℤ) ^ (n + 1) := by
              intro n
              induction n with
              | zero =>
                rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
                simp [hPrimePow, hq2, hq1]
              | succ n ihn =>
                have hdiff :
                    (∑ j ∈ Finset.range (n + 3), ((n + 2 - j : ℕ) + 1 : ℤ) * hPrimePow q j) -
                    (∑ j ∈ Finset.range (n + 2), ((n + 1 - j : ℕ) + 1 : ℤ) * hPrimePow q j) =
                    (∑ j ∈ Finset.range (n + 2), hPrimePow q j) + hPrimePow q (n + 2) := by
                  rw [Finset.sum_range_succ (n := n + 2)]
                  have hlast : ((n + 2 - (n + 2) : ℕ) + 1 : ℤ) * hPrimePow q (n + 2) = hPrimePow q (n + 2) := by
                    simp
                  rw [hlast]
                  have hsub : (∑ j ∈ Finset.range (n + 2), ((n + 2 - j : ℕ) + 1 : ℤ) * hPrimePow q j) -
                      (∑ j ∈ Finset.range (n + 2), ((n + 1 - j : ℕ) + 1 : ℤ) * hPrimePow q j) =
                      ∑ j ∈ Finset.range (n + 2), hPrimePow q j := by
                    rw [← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl; intro j hj
                    simp only [Finset.mem_range] at hj
                    have : ((n + 2 - j : ℕ) : ℤ) = ((n + 1 - j : ℕ) : ℤ) + 1 := by omega
                    rw [this]; ring
                  linarith
                have hsum_h : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 2), hPrimePow q j = (2 : ℤ) ^ r := by
                  intro r
                  induction r with
                  | zero =>
                    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
                    simp [hPrimePow, hq2, hq1]
                  | succ r ihr =>
                    rw [Finset.sum_range_succ, ihr]
                    have hval : hPrimePow q (r + 2) = (2 : ℤ) ^ r := by
                      unfold hPrimePow
                      rw [if_neg (by omega), if_neg hq2, if_neg (by omega), if_pos hq1, if_neg (by omega)]
                      simp
                    rw [hval, pow_succ]; ring
                have hlast_h : hPrimePow q (n + 2) = (2 : ℤ) ^ n := by
                  unfold hPrimePow
                  rw [if_neg (by omega), if_neg hq2, if_neg (by omega), if_pos hq1, if_neg (by omega)]
                  simp
                rw [hsum_h n, hlast_h] at hdiff
                have : (2 : ℤ) ^ (n + 2) = (2 : ℤ) ^ (n + 1) + ((2 : ℤ) ^ n + (2 : ℤ) ^ n) := by
                  rw [pow_succ, pow_succ]; ring
                linarith
            have hconv_eq : ∑ j ∈ Finset.range (m + 1 + 1 + 1), r1 (q ^ (m + 1 + 1 - j)) * hPrimePow q j =
                ∑ j ∈ Finset.range (m + 1 + 2), ((m + 1 + 1 - j : ℕ) + 1 : ℤ) * hPrimePow q j := by
              apply Finset.sum_congr rfl; intro j _
              rw [hr1_1]
            rw [hconv_eq, hstep (m + 1)]
      · have hr1_3 : ∀ m : ℕ, r1 (q ^ m) = if m % 2 = 0 then 1 else 0 := by
          intro m
          rw [r1_prime_pow hq]
          have hchi : chi4 q = -1 := by unfold chi4; rw [if_neg (by omega), if_pos hq3]
          rw [hchi]
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hm2 : m = 2 * t := by omega
              rw [hm2, if_pos (by omega), if_neg (by omega)]
              have : (-1 : ℤ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
              omega
            · rw [ht, if_neg (by omega), if_pos (by omega)]
              have hpow : (-1 : ℤ) ^ (2 * t + 1 + 1) = 1 := by
                have h2 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
                rw [h2, pow_mul]; norm_num
              rw [hpow]; norm_num
        cases k with
        | zero => simp [rhoCM_one, r1_one, hPrimePow]
        | succ k =>
          have hrho0 : (rhoCM (q ^ (k + 1)) : ℤ) = 0 := by
            rw [rhoCM_pow, rhoCM_prime hq, if_neg (by omega)]; norm_num
          rw [hrho0]
          cases k with
          | zero =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
            have h1 : r1 q = 0 := by simpa using hr1_3 1
            simp [r1_one, h1, hPrimePow, hq2, hq3]
          | succ m =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
            have hrest : ∑ j ∈ Finset.range m,
                r1 (q ^ (m + 1 + 1 - (j + 1 + 1 + 1))) * hPrimePow q (j + 1 + 1 + 1) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              unfold hPrimePow
              rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega), mul_zero]
            rw [hrest, zero_add]
            have h0 : hPrimePow q 0 = 1 := by simp [hPrimePow]
            have h1 : hPrimePow q 1 = 0 := by
              unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega)]
            have h2 : hPrimePow q 2 = -1 := by
              unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_pos rfl]
            rw [h0, h1, h2, mul_zero, add_zero, hr1_3, hr1_3]
            have hpar : (m + 1 + 1 - (0 + 1 + 1)) % 2 = (m + 1 + 1 - 0) % 2 := by omega
            rw [hpar]
            split_ifs <;> ring

/-- Exact Dirichlet convolution identity: rhoCM n = sum_{d | n} r1 (n / d) * hConv d. -/
theorem rhoCM_eq_r1_conv_hConv {n : ℕ} (hn : 1 ≤ n) :
    (rhoCM n : ℤ) = ∑ d ∈ n.divisors, r1 (n / d) * hConv d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [rhoCM_one, r1_one, hConv_one]
    · set q := n.minFac
      have hq : Nat.Prime q := Nat.minFac_prime (by omega)
      set k := n.factorization q
      have hk_pos : 1 ≤ k := by
        have hqd : q ∣ n := Nat.minFac_dvd n
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩))
      set a := q ^ k
      set b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n q
      have hab : n = a * b := (Nat.mul_div_cancel' ha_dvd).symm
      have hn_ne : n ≠ 0 := by omega
      have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hq hn_ne).pow_left k
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
        rw [hb0, mul_zero] at hab
        exact hn_ne hab
      have hconv_a : (rhoCM a : ℤ) = ∑ d ∈ a.divisors, r1 (a / d) * hConv d := by
        rw [Nat.divisors_prime_pow hq, Finset.sum_map]
        rw [rhoCM_eq_conv_prime_pow hq k]
        apply Finset.sum_congr rfl; intro j hj
        simp only [Finset.mem_range] at hj
        have hdiv : q ^ k / q ^ j = q ^ (k - j) := Nat.pow_div (by omega) hq.pos
        simp only [Function.Embedding.coeFn_mk]
        rw [hdiv, hConv_prime_pow hq j]
      by_cases hb1 : b = 1
      · have hna : n = a := by rw [hab, hb1, mul_one]
        rw [hna]; exact hconv_a
      · have hb_lt : b < n := by
          have ha_gt1 : 1 < a := one_lt_pow₀ hq.one_lt (by omega)
          nlinarith
        have hconv_b : (rhoCM b : ℤ) = ∑ d ∈ b.divisors, r1 (b / d) * hConv d := ih b hb_lt hb_pos
        rw [hab, rhoCM_mul, Nat.cast_mul, hconv_a, hconv_b, hcop.divisors_mul,
          Finset.sum_map, Finset.sum_mul_sum]
        have h1 : ∑ x ∈ (a.divisors ×ˢ b.divisors).attach,
            r1 (a * b / (x.1.1 * x.1.2)) * hConv (x.1.1 * x.1.2) =
            ∑ x ∈ a.divisors ×ˢ b.divisors,
              r1 (a * b / (x.1 * x.2)) * hConv (x.1 * x.2) :=
          Finset.sum_attach (a.divisors ×ˢ b.divisors)
            (fun x => r1 (a * b / (x.1 * x.2)) * hConv (x.1 * x.2))
        change _ = ∑ x ∈ (a.divisors ×ˢ b.divisors).attach,
          r1 (a * b / (x.1.1 * x.1.2)) * hConv (x.1.1 * x.1.2)
        rw [h1, Finset.sum_product]
        apply Finset.sum_congr rfl; intro x1 hx1
        apply Finset.sum_congr rfl; intro x2 hx2
        simp only [Nat.mem_divisors] at hx1 hx2
        have hcop_x : Nat.Coprime x1 x2 := hcop.coprime_dvd_left hx1.1 |>.coprime_dvd_right hx2.1
        have hcop_q : Nat.Coprime (a / x1) (b / x2) :=
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hx1.1) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hx2.1)
        have hdiv_eq : a * b / (x1 * x2) = (a / x1) * (b / x2) := by
          have ha1 : x1 * (a / x1) = a := Nat.mul_div_cancel' hx1.1
          have hb2 : x2 * (b / x2) = b := Nat.mul_div_cancel' hx2.1
          have h3 : (x1 * x2) * ((a / x1) * (b / x2)) = a * b := by
            calc (x1 * x2) * ((a / x1) * (b / x2))
                = (x1 * (a / x1)) * (x2 * (b / x2)) := by ring
              _ = a * b := by rw [ha1, hb2]
          have hx_pos : 0 < x1 * x2 :=
            Nat.mul_pos (Nat.pos_of_dvd_of_pos hx1.1 (pow_pos hq.pos k))
              (Nat.pos_of_dvd_of_pos hx2.1 hb_pos)
          exact Nat.div_eq_of_eq_mul_right hx_pos h3.symm
        rw [hdiv_eq, r1_mul_of_coprime hcop_q, hConv_mul_of_coprime hcop_x]; ring

/-! ### Part 2: Absolute convergence of hConv and asymptotics for rhoCM and compSeq -/

private lemma sum_inv_rpow_three_halves_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) ≤ 2 := by
  have hterm : ∀ n ∈ Finset.Icc 2 M,
      (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) ≤
        2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsn1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
    have hsn1_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
    have hsq_diff : Real.sqrt (n : ℝ) ^ 2 - Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le]
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      linarith
    have hdiff_eq : 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) =
        2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
      have hne1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := hsn1_pos.ne'
      have hne2 : Real.sqrt (n : ℝ) ≠ 0 := hsn_pos.ne'
      have hne3 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      nlinarith [hsq_diff]
    rw [hdiff_eq]
    have hpow_eq : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]
      norm_num
    rw [hpow_eq]
    have hden_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_right hsn1_le hsn_pos.le
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
      have h3 : 0 ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) := by positivity
      calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))
          ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := mul_le_mul h1 h2 (by positivity) hn_pos.le
        _ = 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2))
      ≤ ∑ n ∈ Finset.Icc 2 M, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 2 := by
        by_cases hM2 : M < 2
        · have hemp : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; norm_num
        · have htele : ∀ K : ℕ, 2 ≤ K →
              ∑ n ∈ Finset.Icc 2 K, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
                2 - 2 / Real.sqrt (K : ℝ) := by
            intro K hK
            induction K with
            | zero => omega
            | succ K ih =>
              by_cases hK1 : K = 1
              · subst hK1
                have : Finset.Icc 2 2 = {2} := rfl
                rw [this, Finset.sum_singleton]; norm_num
              · have hK2 : 2 ≤ K := by omega
                have hIcc : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : K + 1 ∉ Finset.Icc 2 K := by simp
                rw [hIcc, Finset.sum_insert hnot, ih hK2]
                simp only [Nat.add_sub_cancel]
                ring
          rw [htele M (by omega)]
          have : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
          linarith

private lemma prime_factor_hConv_sum_le {q : ℕ} (hq : Nat.Prime q) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1), (|(hPrimePow q k : ℝ)| / ((q : ℝ) ^ k) ^ ((3 : ℝ) / 4))) ≤
      if q = 2 then 2 else Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hpow_simp : ∀ k : ℕ, ((q : ℝ) ^ k) ^ ((3 : ℝ) / 4) = (q : ℝ) ^ (((3 : ℝ) / 4) * (k : ℝ)) := by
    intro k
    rw [← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_mul hq_pos.le]; ring_nf
  by_cases hq2 : q = 2
  · subst hq2
    rw [if_pos rfl]
    cases K with
    | zero => simp [hPrimePow]
    | succ K =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range K,
          |(hPrimePow 2 (k + 1 + 1) : ℝ)| / (((2 : ℕ) : ℝ) ^ (k + 1 + 1)) ^ ((3 : ℝ) / 4) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        unfold hPrimePow; simp
      rw [hrest, zero_add]
      have h0 : |(hPrimePow 2 0 : ℝ)| / (((2 : ℕ) : ℝ) ^ 0) ^ ((3 : ℝ) / 4) = 1 := by simp [hPrimePow]
      have h1 : |(hPrimePow 2 (0 + 1) : ℝ)| / (((2 : ℕ) : ℝ) ^ (0 + 1)) ^ ((3 : ℝ) / 4) ≤ 1 := by
        have hv : hPrimePow 2 (0 + 1) = -1 := by simp [hPrimePow]
        rw [hv]; norm_num
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
      linarith
  · rw [if_neg hq2]
    rcases hq.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hq2
    · have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases h4 with hq1 | hq3
      · have hq5 : 5 ≤ q := by
          have := hq.two_le; omega
        have hq34 : (3 : ℝ) ≤ (q : ℝ) ^ ((3 : ℝ) / 4) := by
          have h125 : (3 : ℝ) ^ (4 : ℕ) ≤ (q : ℝ) ^ (3 : ℕ) := by
            have hq5r : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
            have h53 : (5 : ℝ) ^ (3 : ℕ) ≤ (q : ℝ) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) hq5r 3
            linarith [show (3 : ℝ) ^ (4 : ℕ) ≤ (5 : ℝ) ^ (3 : ℕ) by norm_num]
          have hpow4 : ((3 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ ((q : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h125 (by norm_num)
          rw [← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (q : ℝ) 3, ← Real.rpow_mul hq_pos.le] at hpow4
          norm_num at hpow4; exact hpow4
        have hterm_le : ∀ k : ℕ,
            |(hPrimePow q (k + 2) : ℝ)| / ((q : ℝ) ^ (k + 2)) ^ ((3 : ℝ) / 4) ≤
              (1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) * ((2 : ℝ) / 3) ^ k := by
          intro k
          have hv : hPrimePow q (k + 2) = (2 : ℤ) ^ k := by
            unfold hPrimePow
            rw [if_neg (by omega), if_neg hq2, if_neg (by omega), if_pos hq1, if_neg (by omega)]
            simp
          rw [hv, Int.cast_pow, Int.cast_ofNat, abs_of_nonneg (by positivity)]
          have hden : ((q : ℝ) ^ (k + 2)) ^ ((3 : ℝ) / 4) =
              (q : ℝ) ^ ((3 : ℝ) / 2) * ((q : ℝ) ^ ((3 : ℝ) / 4)) ^ k := by
            rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_pos.le,
                ← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_mul hq_pos.le,
                ← Real.rpow_natCast ((q : ℝ) ^ ((3 : ℝ) / 4)) k, ← Real.rpow_mul hq_pos.le]
            norm_num; ring_nf
          rw [hden]
          have hratio : (2 : ℝ) / (q : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq34
          have hpow_r : ((2 : ℝ) / (q : ℝ) ^ ((3 : ℝ) / 4)) ^ k ≤ ((2 : ℝ) / 3) ^ k :=
            pow_le_pow_left₀ (by positivity) hratio k
          calc (2 : ℝ) ^ k / ((q : ℝ) ^ ((3 : ℝ) / 2) * ((q : ℝ) ^ ((3 : ℝ) / 4)) ^ k)
              = (1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) * ((2 : ℝ) / (q : ℝ) ^ ((3 : ℝ) / 4)) ^ k := by
                rw [div_pow]; ring
            _ ≤ (1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) * ((2 : ℝ) / 3) ^ k :=
                mul_le_mul_of_nonneg_left hpow_r (by positivity)
        have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ) / 3) ^ k ≤ 3 := by
          intro m
          rw [geom_sum_eq (by norm_num : (2 : ℝ) / 3 ≠ 1)]
          have hnn : 0 ≤ ((2 : ℝ) / 3) ^ m := by positivity
          have heq : (((2 : ℝ) / 3) ^ m - 1) / ((2 : ℝ) / 3 - 1) = 3 * (1 - ((2 : ℝ) / 3) ^ m) := by ring
          rw [heq]; linarith
        have hsum_le : ∑ k ∈ Finset.range (K + 1),
            |(hPrimePow q k : ℝ)| / ((q : ℝ) ^ k) ^ ((3 : ℝ) / 4) ≤
            1 + 3 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by
          cases K with
          | zero =>
            simp [hPrimePow]; positivity
          | succ K =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ']
            have h0 : |(hPrimePow q 0 : ℝ)| / ((q : ℝ) ^ 0) ^ ((3 : ℝ) / 4) = 1 := by simp [hPrimePow]
            have h1 : |(hPrimePow q (0 + 1) : ℝ)| / ((q : ℝ) ^ (0 + 1)) ^ ((3 : ℝ) / 4) = 0 := by
              unfold hPrimePow
              rw [if_neg (by omega), if_neg hq2, if_neg (by omega), if_pos hq1, if_pos rfl]; simp
            rw [h0, h1, add_zero]
            have htail : ∑ k ∈ Finset.range K,
                |(hPrimePow q (k + 1 + 1) : ℝ)| / ((q : ℝ) ^ (k + 1 + 1)) ^ ((3 : ℝ) / 4) ≤
                3 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by
              calc ∑ k ∈ Finset.range K,
                    |(hPrimePow q (k + 1 + 1) : ℝ)| / ((q : ℝ) ^ (k + 1 + 1)) ^ ((3 : ℝ) / 4)
                  ≤ ∑ k ∈ Finset.range K, (1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) * ((2 : ℝ) / 3) ^ k :=
                    Finset.sum_le_sum (fun k _ => hterm_le k)
                _ = (1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) * ∑ k ∈ Finset.range K, ((2 : ℝ) / 3) ^ k := by
                    rw [← Finset.mul_sum]
                _ ≤ (1 / ((q : ℝ) ^ ((3 : ℝ) / 2))) * 3 :=
                    mul_le_mul_of_nonneg_left (hgeom K) (by positivity)
                _ = 3 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by ring
            linarith
        exact le_trans hsum_le (by linarith [Real.add_one_le_exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2)))])
      · have hsum_le : ∑ k ∈ Finset.range (K + 1),
            |(hPrimePow q k : ℝ)| / ((q : ℝ) ^ k) ^ ((3 : ℝ) / 4) ≤
            1 + 3 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by
          cases K with
          | zero => simp [hPrimePow]; positivity
          | succ K =>
            cases K with
            | zero =>
              rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_zero, zero_add]
              have h0 : |(hPrimePow q 0 : ℝ)| / ((q : ℝ) ^ 0) ^ ((3 : ℝ) / 4) = 1 := by simp [hPrimePow]
              have h1 : |(hPrimePow q (0 + 1) : ℝ)| / ((q : ℝ) ^ (0 + 1)) ^ ((3 : ℝ) / 4) = 0 := by
                unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega)]; simp
              rw [h0, h1, zero_add]
              have : 0 ≤ 3 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by positivity
              linarith
            | succ K =>
              rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
              have hrest : ∑ k ∈ Finset.range K,
                  |(hPrimePow q (k + 1 + 1 + 1) : ℝ)| / ((q : ℝ) ^ (k + 1 + 1 + 1)) ^ ((3 : ℝ) / 4) = 0 := by
                apply Finset.sum_eq_zero; intro k _
                unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega)]; simp
              rw [hrest, zero_add]
              have h0 : |(hPrimePow q 0 : ℝ)| / ((q : ℝ) ^ 0) ^ ((3 : ℝ) / 4) = 1 := by simp [hPrimePow]
              have h1 : |(hPrimePow q (0 + 1) : ℝ)| / ((q : ℝ) ^ (0 + 1)) ^ ((3 : ℝ) / 4) = 0 := by
                unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega)]; simp
              have h2 : |(hPrimePow q (0 + 1 + 1) : ℝ)| / ((q : ℝ) ^ (0 + 1 + 1)) ^ ((3 : ℝ) / 4) =
                  1 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by
                have hv : hPrimePow q (0 + 1 + 1) = -1 := by
                  unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_pos rfl]
                rw [hv]; norm_num
                rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul hq_pos.le]; norm_num
              rw [h0, h1, h2]
              have : 0 ≤ 1 / ((q : ℝ) ^ ((3 : ℝ) / 2)) := by positivity
              ring_nf at *
              linarith
        exact le_trans hsum_le (by linarith [Real.add_one_le_exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2)))])

/-- Set of positive integers whose prime factors lie in P with each exponent <= K. -/
noncomputable def smoothSet (P : Finset ℕ) (K : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (∏ q ∈ P, q ^ K)).filter (fun m =>
    (∀ q ∈ m.primeFactors, q ∈ P) ∧ (∀ q ∈ P, m.factorization q ≤ K))

private lemma smoothSet_spec {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) (K : ℕ) :
    ∀ m, m ∈ smoothSet P K ↔
      (1 ≤ m ∧ (∀ q ∈ m.primeFactors, q ∈ P) ∧ (∀ q ∈ P, m.factorization q ≤ K)) := by
  intro m
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm1, _⟩, hpf, hexp⟩; exact ⟨hm1, hpf, hexp⟩
  · rintro ⟨hm1, hpf, hexp⟩
    refine ⟨⟨hm1, ?_⟩, hpf, hexp⟩
    have hm_prod : m = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h.symm
    have hle1 : (∏ q ∈ m.primeFactors, q ^ (m.factorization q)) ≤
        ∏ q ∈ m.primeFactors, q ^ K := by
      apply Finset.prod_le_prod'
      intro q hq
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hexp q (hpf q hq))
    have hle2 : (∏ q ∈ m.primeFactors, q ^ K) ≤ ∏ q ∈ P, q ^ K := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hpf
      intro q hq _
      exact one_le_pow₀ (hP q hq).one_le
    rw [hm_prod]; exact le_trans hle1 hle2

private lemma smoothSet_empty (K : ℕ) : smoothSet ∅ K = {1} := by
  ext m
  rw [smoothSet_spec (by simp) K, Finset.mem_singleton]
  constructor
  · rintro ⟨hm1, hpf, _⟩
    by_contra hne
    exact Finset.notMem_empty m.minFac
      (hpf m.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd m, by omega⟩))
  · rintro rfl; simp

private lemma smoothSet_insert {q : ℕ} {P : Finset ℕ} (hqP : q ∉ P)
    (hP : ∀ r ∈ insert q P, Nat.Prime r) (K : ℕ) :
    smoothSet (insert q P) K =
      ((Finset.range (K + 1)) ×ˢ smoothSet P K).image (fun km => q ^ km.1 * km.2) := by
  have hq : Nat.Prime q := hP q (Finset.mem_insert_self q P)
  have hP' : ∀ r ∈ P, Nat.Prime r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
  ext m
  rw [smoothSet_spec hP K, Finset.mem_image]
  constructor
  · rintro ⟨hm1, hpf, hexp⟩
    set k := m.factorization q
    set n := m / q ^ k
    have hdvd : q ^ k ∣ m := Nat.ordProj_dvd m q
    have hmn : q ^ k * n = m := Nat.mul_div_cancel' hdvd
    have hk_lt : k < K + 1 := Nat.lt_succ_of_le (hexp q (Finset.mem_insert_self q P))
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
      rw [hn0, mul_zero] at hmn; omega
    have hq_not_dvd_n : ¬ q ∣ n :=
      hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq (by omega : m ≠ 0))
    refine ⟨(k, n), ?_, hmn⟩
    rw [Finset.mem_product, Finset.mem_range, smoothSet_spec hP' K]
    refine ⟨hk_lt, hn_pos, ?_, ?_⟩
    · intro r hr
      have hrm : r ∈ m.primeFactors := by
        rw [← hmn, Nat.primeFactors_mul (pow_ne_zero k hq.ne_zero) (by omega)]
        exact Finset.mem_union_right _ hr
      rcases Finset.mem_insert.mp (hpf r hrm) with rfl | hrP
      · exact absurd (Nat.dvd_of_mem_primeFactors hr) hq_not_dvd_n
      · exact hrP
    · intro r hrP
      have hrne : q ≠ r := fun h => hqP (h ▸ hrP)
      have hfac : m.factorization r = (q ^ k).factorization r + n.factorization r := by
        rw [← hmn, Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (by omega), Finsupp.add_apply]
      rw [hq.factorization_pow, Finsupp.single_eq_of_ne hrne.symm, zero_add] at hfac
      rw [← hfac]; exact hexp r (Finset.mem_insert_of_mem hrP)
  · rintro ⟨⟨k, n⟩, hkn, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, smoothSet_spec hP' K] at hkn
    rcases hkn with ⟨hk, hn1, hnpf, hnexp⟩
    have hpos : 1 ≤ q ^ k * n := Nat.mul_pos (pow_pos hq.pos k) hn1
    have hq_not_dvd_n : ¬ q ∣ n := fun hdvd =>
      hqP (hnpf q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩))
    refine ⟨hpos, ?_, ?_⟩
    · intro r hr
      rw [Nat.primeFactors_mul (pow_ne_zero k hq.ne_zero) (by omega)] at hr
      rcases Finset.mem_union.mp hr with hr1 | hr2
      · have hrq : r = q := by
          by_cases hk0 : k = 0
          · subst hk0; simp at hr1
          · rw [Nat.primeFactors_pow q hk0, hq.primeFactors, Finset.mem_singleton] at hr1; exact hr1
        rw [hrq]; exact Finset.mem_insert_self q P
      · exact Finset.mem_insert_of_mem (hnpf r hr2)
    · intro r hr
      rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (by omega), Finsupp.add_apply,
        hq.factorization_pow]
      rcases Finset.mem_insert.mp hr with rfl | hrP
      · rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_n]; omega
      · have hrne : q ≠ r := fun h => hqP (h ▸ hrP)
        rw [Finsupp.single_eq_of_ne hrne.symm, zero_add]
        exact hnexp r hrP

private lemma euler_prod_eq_sum_smooth {f : ℕ → ℝ} (hf1 : f 1 = 1)
    (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) (K : ℕ) :
    (∏ q ∈ P, ∑ k ∈ Finset.range (K + 1), f (q ^ k)) = ∑ m ∈ smoothSet P K, f m := by
  induction P using Finset.induction_on with
  | empty => simp [smoothSet_empty, hf1]
  | @insert q P hqP ih =>
    have hq : Nat.Prime q := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ r ∈ P, Nat.Prime r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hqP, ih hP', smoothSet_insert hqP hP K]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl; intro km hkm
      simp only [Finset.mem_product, Finset.mem_range] at hkm
      have hn := (smoothSet_spec hP' K km.2).mp hkm.2
      have hq_not_dvd : ¬ q ∣ km.2 := fun hdvd =>
        hqP (hn.2.1 q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩))
      exact hfmul (q ^ km.1) km.2 ((hq.coprime_iff_not_dvd.mpr hq_not_dvd).pow_left km.1)
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
      have hnx := (smoothSet_spec hP' K x.2).mp hx.2
      have hny := (smoothSet_spec hP' K y.2).mp hy.2
      have hqx : ¬ q ∣ x.2 := fun hdvd => hqP (hnx.2.1 q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩))
      have hqy : ¬ q ∣ y.2 := fun hdvd => hqP (hny.2.1 q (Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩))
      have hfx : (q ^ x.1 * x.2).factorization q = x.1 := by
        rw [Nat.factorization_mul (pow_ne_zero x.1 hq.ne_zero) (by omega), Finsupp.add_apply,
          hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqx, add_zero]
      have hfy : (q ^ y.1 * y.2).factorization q = y.1 := by
        rw [Nat.factorization_mul (pow_ne_zero y.1 hq.ne_zero) (by omega), Finsupp.add_apply,
          hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hqy, add_zero]
      dsimp only at hxy
      have hk : x.1 = y.1 := by rw [← hfx, hxy, hfy]
      have hn : x.2 = y.2 := mul_left_cancel₀ (pow_ne_zero x.1 hq.ne_zero) (hk ▸ hxy)
      exact Prod.ext hk hn

/-- Uniform L1 bound on |hConv m| / m^(3/4) for all smooth sets and all M. -/
private lemma sum_abs_hConv_smooth_le {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q) (K : ℕ) :
    ∑ m ∈ smoothSet P K, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) ≤ 1000 := by
  set f : ℕ → ℝ := fun m => |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))
  have hf1 : f 1 = 1 := by simp [f, hConv_one]
  have hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    simp only [f, hConv_mul_of_coprime hcop, Int.cast_mul, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  rw [← euler_prod_eq_sum_smooth hf1 hfmul hP K]
  have hterm : ∀ q ∈ P, ∑ k ∈ Finset.range (K + 1), f (q ^ k) ≤
      if q = 2 then 2 else Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2))) := by
    intro q hqP
    have hq := hP q hqP
    have heq : ∑ k ∈ Finset.range (K + 1), f (q ^ k) =
        ∑ k ∈ Finset.range (K + 1), |(hPrimePow q k : ℝ)| / ((q : ℝ) ^ k) ^ ((3 : ℝ) / 4) := by
      apply Finset.sum_congr rfl; intro k _
      simp only [f, hConv_prime_pow hq k, Nat.cast_pow]
    rw [heq]
    exact prime_factor_hConv_sum_le hq K
  have hprod_le : (∏ q ∈ P, ∑ k ∈ Finset.range (K + 1), f (q ^ k)) ≤
      ∏ q ∈ P, (if q = 2 then (2 : ℝ) else Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2)))) := by
    have hgen : ∀ (S : Finset ℕ) (a b : ℕ → ℝ),
        (∀ x ∈ S, 0 ≤ a x) → (∀ x ∈ S, a x ≤ b x) → ∏ x ∈ S, a x ≤ ∏ x ∈ S, b x := by
      intro S a b ha hab
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have h1 : 0 ≤ a x := ha x (Finset.mem_insert_self x S)
        have h2 : a x ≤ b x := hab x (Finset.mem_insert_self x S)
        have h3 : 0 ≤ ∏ y ∈ S, a y := Finset.prod_nonneg (fun y hy => ha y (Finset.mem_insert_of_mem hy))
        have h4 : ∏ y ∈ S, a y ≤ ∏ y ∈ S, b y :=
          ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
             (fun y hy => hab y (Finset.mem_insert_of_mem hy))
        exact mul_le_mul h2 h4 h3 (le_trans h1 h2)
    exact hgen P _ _ (fun q _ => Finset.sum_nonneg (fun k _ => by positivity)) hterm
  set M := P.sup id
  have hP_sub : P.erase 2 ⊆ Finset.Icc 2 M := by
    intro q hq
    simp only [Finset.mem_erase] at hq
    simp only [Finset.mem_Icc]
    exact ⟨(hP q hq.2).two_le, Finset.le_sup (f := id) hq.2⟩
  have hexp_bound : (∏ q ∈ P.erase 2, Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2)))) ≤ Real.exp 6 := by
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    calc ∑ q ∈ P.erase 2, 3 / ((q : ℝ) ^ ((3 : ℝ) / 2))
        ≤ ∑ n ∈ Finset.Icc 2 M, 3 / ((n : ℝ) ^ ((3 : ℝ) / 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
      _ = 3 * ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
      _ ≤ 3 * 2 := mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le M) (by norm_num)
      _ = 6 := by norm_num
  have h2e6 : 2 * Real.exp 6 ≤ 1000 := by
    have he1 : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
    have he6 : Real.exp 6 ≤ ((272 : ℝ) / 100) ^ 6 := by
      have : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 6
    norm_num at he6; linarith
  by_cases h2 : 2 ∈ P
  · have hsplit : ∏ q ∈ P, (if q = 2 then (2 : ℝ) else Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2)))) =
        2 * ∏ q ∈ P.erase 2, Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2))) := by
      rw [← Finset.mul_prod_erase P _ h2, if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl; intro q hq
      rw [if_neg (Finset.mem_erase.mp hq).1]
    rw [hsplit] at hprod_le
    linarith [mul_le_mul_of_nonneg_left hexp_bound (by norm_num : (0 : ℝ) ≤ 2)]
  · have herase : P.erase 2 = P := Finset.erase_eq_of_notMem h2
    have hsplit : ∏ q ∈ P, (if q = 2 then (2 : ℝ) else Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2)))) =
        ∏ q ∈ P.erase 2, Real.exp (3 / ((q : ℝ) ^ ((3 : ℝ) / 2))) := by
      rw [herase]
      apply Finset.prod_congr rfl; intro q hq
      rw [if_neg (fun h : q = 2 => h2 (h ▸ hq))]
    rw [hsplit] at hprod_le
    have : 0 ≤ Real.exp 6 := (Real.exp_pos 6).le
    linarith

/-- Uniform L1 bound on |hConv m| / m^(3/4) over [1, M] for all M. -/
theorem sum_abs_hConv_div_three_quarters_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) ≤ 1000 := by
  set P := (Finset.Icc 1 M).filter Nat.Prime
  have hP : ∀ q ∈ P, Nat.Prime q := fun q hq => (Finset.mem_filter.mp hq).2
  have hsub : Finset.Icc 1 M ⊆ smoothSet P M := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [smoothSet_spec hP M]
    refine ⟨hm.1, ?_, ?_⟩
    · intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨⟨hqp.one_le, le_trans hqm hm.2⟩, hqp⟩
    · intro q hqP
      have hqp := hP q hqP
      have hpow : q ^ (m.factorization q) ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m q)
      have hlt : m.factorization q < 2 ^ (m.factorization q) := Nat.lt_two_pow_self
      have h2q : 2 ^ (m.factorization q) ≤ q ^ (m.factorization q) := Nat.pow_le_pow_left hqp.two_le _
      omega
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    (sum_abs_hConv_smooth_le hP M)

/-- Partial sum H_part M = sum_{m=1}^M hConv m / m. -/
noncomputable def HPart (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (hConv m : ℝ) / (m : ℝ)

private lemma abs_HPart_sub_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |HPart N - HPart M| ≤ 1000 / ((M : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hdiff : HPart N - HPart M = ∑ m ∈ Finset.Icc (M + 1) N, (hConv m : ℝ) / (m : ℝ) := by
    unfold HPart
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]; ring
  rw [hdiff]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  calc |∑ m ∈ Finset.Icc (M + 1) N, (hConv m : ℝ) / (m : ℝ)|
      ≤ ∑ m ∈ Finset.Icc (M + 1) N, |(hConv m : ℝ) / (m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc (M + 1) N,
          (1 / ((M : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
        apply Finset.sum_le_sum; intro m hm
        simp only [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm_ge : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : M ≤ m)
        have hpow_ge : (M : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hM_pos.le hm_ge (by norm_num)
        have hsplit : (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        rw [abs_div, abs_of_pos hm_pos]
        calc |(hConv m : ℝ)| / (m : ℝ)
            = (1 / ((m : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
              conv_lhs => rw [hsplit]
              ring
          _ ≤ (1 / ((M : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_right
                (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hM_pos _) hpow_ge) (by positivity)
    _ = (1 / ((M : ℝ) ^ ((1 : ℝ) / 4))) *
          ∑ m ∈ Finset.Icc (M + 1) N, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / ((M : ℝ) ^ ((1 : ℝ) / 4))) *
          ∑ m ∈ Finset.Icc 1 N, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
        · intro _ _ _; positivity
    _ ≤ (1 / ((M : ℝ) ^ ((1 : ℝ) / 4))) * 1000 :=
        mul_le_mul_of_nonneg_left (sum_abs_hConv_div_three_quarters_le N) (by positivity)
    _ = 1000 / ((M : ℝ) ^ ((1 : ℝ) / 4)) := by ring

private lemma HPart_cauchy : CauchySeq HPart := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((1000 / ε) ^ (4 : ℕ))
  refine ⟨max K 1, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 : 1 ≤ min m n := le_trans (le_max_right K 1) (le_min hm hn)
  have hmin_ge : K ≤ min m n := le_trans (le_max_left K 1) (le_min hm hn)
  have hbound : |HPart m - HPart n| ≤ 1000 / (((min m n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hm1 : 1 ≤ m := le_trans h1 (min_le_left m n)
    have hn1 : 1 ≤ n := le_trans h1 (min_le_right m n)
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm, min_eq_left hmn]; exact abs_HPart_sub_le hm1 hmn
    · rw [min_eq_right hnm]; exact abs_HPart_sub_le hn1 hnm
  have hmin_pos : (0 : ℝ) < ((min m n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < min m n)
  have hpow_gt : (1000 / ε) < ((min m n : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    set r : ℝ := ((min m n : ℕ) : ℝ)
    have hKr : (K : ℝ) ≤ r := Nat.cast_le.mpr hmin_ge
    have hlt1 : (1000 / ε) ^ (4 : ℕ) < r := lt_of_lt_of_le hK hKr
    have hlt2 := Real.rpow_lt_rpow (by positivity) hlt1 (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (1000 / ε) 4, ← Real.rpow_mul (by positivity)] at hlt2
    norm_num at hlt2; exact hlt2
  have hdiv_lt : 1000 / (((min m n : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) < ε := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hmin_pos _)]
    have h1' := (div_lt_iff₀ hε).mp hpow_gt
    linarith
  exact lt_of_le_of_lt hbound hdiv_lt

/-- The convergent Euler product constant H1Const = sum_{m >= 1} hConv m / m. -/
noncomputable def H1Const : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete HPart_cauchy)

lemma HPart_tendsto_H1Const : Filter.Tendsto HPart Filter.atTop (nhds H1Const) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete HPart_cauchy)

lemma abs_HPart_sub_H1Const_le {M : ℕ} (hM : 1 ≤ M) :
    |HPart M - H1Const| ≤ 1000 / ((M : ℝ) ^ ((1 : ℝ) / 4)) := by
  have htend : Filter.Tendsto (fun N => |HPart N - HPart M|) Filter.atTop (nhds |H1Const - HPart M|) :=
    (HPart_tendsto_H1Const.sub tendsto_const_nhds).abs
  rw [abs_sub_comm]
  apply le_of_tendsto htend
  filter_upwards [Filter.eventually_ge_atTop M] with N hMN
  exact abs_HPart_sub_le hM hMN

private lemma prod_one_sub_ge_one_sub_sum {S : Finset ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ x ∈ S, 0 ≤ a x) (ha1 : ∀ x ∈ S, a x ≤ 1) :
    1 - ∑ x ∈ S, a x ≤ ∏ x ∈ S, (1 - a x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x S)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x S)
    have hih := ih (fun y hy => ha0 y (Finset.mem_insert_of_mem hy))
      (fun y hy => ha1 y (Finset.mem_insert_of_mem hy))
    have hsum0 : 0 ≤ ∑ y ∈ S, a y := Finset.sum_nonneg (fun y hy => ha0 y (Finset.mem_insert_of_mem hy))
    have hprod_le : (1 - a x) * (1 - ∑ y ∈ S, a y) ≤ (1 - a x) * ∏ y ∈ S, (1 - a y) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma sum_inv_sq_from_three_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / 2 := by
  have hterm : ∀ n ∈ Finset.Icc 3 M,
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne', one_mul, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    rw [hsub]; nlinarith
  calc ∑ n ∈ Finset.Icc 3 M, (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc 3 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hterm
    _ ≤ (1 : ℝ) / 2 := by
        by_cases hM3 : M < 3
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        · have htele : ∀ K : ℕ, 3 ≤ K →
              ∑ n ∈ Finset.Icc 3 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                (1 : ℝ) / 2 - 1 / (K : ℝ) := by
            intro K hK
            induction K with
            | zero => omega
            | succ K ih =>
              by_cases hK2 : K = 2
              · subst hK2
                have : Finset.Icc 3 3 = {3} := rfl
                rw [this, Finset.sum_singleton]; norm_num
              · have hIcc : Finset.Icc 3 (K + 1) = insert (K + 1) (Finset.Icc 3 K) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : K + 1 ∉ Finset.Icc 3 K := by simp
                rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
                simp only [Nat.add_sub_cancel]; ring
          rw [htele M (by omega)]
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith

lemma H1Const_bounds : (1 : ℝ) / 4 ≤ H1Const ∧ H1Const ≤ 1000 := by
  constructor
  · have hlower : ∀ N : ℕ, 2 ≤ N → (1 : ℝ) / 4 - 1000 / ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ HPart N := by
      intro N hN
      set P := (Finset.Icc 1 N).filter Nat.Prime
      have hP : ∀ q ∈ P, Nat.Prime q := fun q hq => (Finset.mem_filter.mp hq).2
      set f : ℕ → ℝ := fun m => (hConv m : ℝ) / (m : ℝ)
      have hf1 : f 1 = 1 := by simp [f, hConv_one]
      have hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n := by
        intro m n hcop
        simp only [f, hConv_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul]; ring
      have heuler := euler_prod_eq_sum_smooth hf1 hfmul hP N
      -- Lower bound the Euler product by 1/4
      have hfac_lb : ∀ q ∈ P,
          (if q = 2 then (1 : ℝ) / 2 else 1 - 1 / ((q : ℝ) ^ 2)) ≤
            ∑ k ∈ Finset.range (N + 1), f (q ^ k) := by
        intro q hqP
        have hq := hP q hqP
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
        have hsum_eq : ∑ k ∈ Finset.range (N + 1), f (q ^ k) =
            ∑ k ∈ Finset.range (N + 1), (hPrimePow q k : ℝ) / ((q : ℝ) ^ k) := by
          apply Finset.sum_congr rfl; intro k _
          simp only [f, hConv_prime_pow hq k, Nat.cast_pow]
        rw [hsum_eq]
        by_cases hq2 : q = 2
        · subst hq2
          rw [if_pos rfl]
          obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hrest : ∑ k ∈ Finset.range M, (hPrimePow 2 (k + 1 + 1) : ℝ) / (((2 : ℕ) : ℝ) ^ (k + 1 + 1)) = 0 := by
            apply Finset.sum_eq_zero; intro k _; unfold hPrimePow; simp
          rw [hrest, zero_add]
          have h0 : (hPrimePow 2 0 : ℝ) / (((2 : ℕ) : ℝ) ^ 0) = 1 := by simp [hPrimePow]
          have h1 : (hPrimePow 2 (0 + 1) : ℝ) / (((2 : ℕ) : ℝ) ^ (0 + 1)) = -(1 / 2) := by
            simp [hPrimePow]; ring
          rw [h0, h1]; norm_num
        · rw [if_neg hq2]
          rcases hq.eq_two_or_odd with h2 | hodd
          · exact absurd h2 hq2
          · have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
            rcases h4 with hq1 | hq3
            · -- All terms are >= 0, k = 0 term is 1 >= 1 - 1/q^2
              have hnn : ∀ k ∈ Finset.range (N + 1), 0 ≤ (hPrimePow q k : ℝ) / ((q : ℝ) ^ k) := by
                intro k _
                apply div_nonneg _ (by positivity)
                unfold hPrimePow
                by_cases hk0 : k = 0
                · rw [if_pos hk0]; norm_num
                · rw [if_neg hk0, if_neg hq2, if_neg (by omega), if_pos hq1]
                  by_cases hk1 : k = 1
                  · rw [if_pos hk1]; norm_num
                  · rw [if_neg hk1]; positivity
              have h0_mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
              have h1_le : (1 : ℝ) ≤ ∑ k ∈ Finset.range (N + 1), (hPrimePow q k : ℝ) / ((q : ℝ) ^ k) := by
                have h0 : (hPrimePow q 0 : ℝ) / ((q : ℝ) ^ 0) = 1 := by simp [hPrimePow]
                rw [← h0]
                exact Finset.single_le_sum hnn h0_mem
              have : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 2) := by positivity
              linarith
            · obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
              rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
              have hrest : ∑ k ∈ Finset.range M, (hPrimePow q (k + 1 + 1 + 1) : ℝ) / ((q : ℝ) ^ (k + 1 + 1 + 1)) = 0 := by
                apply Finset.sum_eq_zero; intro k _
                unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega)]; simp
              rw [hrest, zero_add]
              have h0 : (hPrimePow q 0 : ℝ) / ((q : ℝ) ^ 0) = 1 := by simp [hPrimePow]
              have h1 : (hPrimePow q (0 + 1) : ℝ) / ((q : ℝ) ^ (0 + 1)) = 0 := by
                unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_neg (by omega)]; simp
              have h2 : (hPrimePow q (0 + 1 + 1) : ℝ) / ((q : ℝ) ^ (0 + 1 + 1)) = -(1 / ((q : ℝ) ^ 2)) := by
                have hv : hPrimePow q (0 + 1 + 1) = -1 := by
                  unfold hPrimePow; rw [if_neg (by omega), if_neg hq2, if_pos hq3, if_pos rfl]
                rw [hv]; push_cast; ring
              rw [h0, h1, h2]; ring_nf; linarith
      have hprod_lb : (1 : ℝ) / 4 ≤ ∏ q ∈ P, ∑ k ∈ Finset.range (N + 1), f (q ^ k) := by
        have hgen : ∀ (S : Finset ℕ) (a b : ℕ → ℝ),
            (∀ x ∈ S, 0 ≤ a x) → (∀ x ∈ S, a x ≤ b x) → ∏ x ∈ S, a x ≤ ∏ x ∈ S, b x := by
          intro S a b ha hab
          induction S using Finset.induction_on with
          | empty => simp
          | @insert x S hx ih =>
            rw [Finset.prod_insert hx, Finset.prod_insert hx]
            have h1 := ha x (Finset.mem_insert_self x S)
            have h2 := hab x (Finset.mem_insert_self x S)
            have h3 := Finset.prod_nonneg (fun y hy => ha y (Finset.mem_insert_of_mem hy))
            have h4 := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
              (fun y hy => hab y (Finset.mem_insert_of_mem hy))
            exact mul_le_mul h2 h4 h3 (le_trans h1 h2)
        have hlb_nn : ∀ q ∈ P, 0 ≤ if q = 2 then (1 : ℝ) / 2 else 1 - 1 / ((q : ℝ) ^ 2) := by
          intro q hqP
          by_cases h2 : q = 2
          · rw [if_pos h2]; norm_num
          · rw [if_neg h2]
            have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP q hqP).two_le
            have h1 : 1 / ((q : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
            linarith
        have hstep1 := hgen P _ _ hlb_nn hfac_lb
        have h2mem : 2 ∈ P := by simp only [P, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hN⟩, Nat.prime_two⟩
        have hsplit : ∏ q ∈ P, (if q = 2 then (1 : ℝ) / 2 else 1 - 1 / ((q : ℝ) ^ 2)) =
            ((1 : ℝ) / 2) * ∏ q ∈ P.erase 2, (1 - 1 / ((q : ℝ) ^ 2)) := by
          rw [← Finset.mul_prod_erase P _ h2mem, if_pos rfl]
          congr 1
          apply Finset.prod_congr rfl; intro q hq
          rw [if_neg (Finset.mem_erase.mp hq).1]
        have hP3_sub : P.erase 2 ⊆ Finset.Icc 3 N := by
          intro q hq
          simp only [Finset.mem_erase, P, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
          have := hq.2.2.two_le; omega
        have hprod_ge : (1 : ℝ) / 2 ≤ ∏ q ∈ P.erase 2, (1 - 1 / ((q : ℝ) ^ 2)) := by
          have h1 := prod_one_sub_ge_one_sub_sum (S := P.erase 2) (a := fun q => 1 / ((q : ℝ) ^ 2))
            (fun q _ => by positivity) (fun q hq => by
              have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP q (Finset.mem_erase.mp hq).2).two_le
              rw [div_le_one (by positivity)]; nlinarith)
          have hsum_le : ∑ q ∈ P.erase 2, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ (1 : ℝ) / 2 :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP3_sub (fun _ _ _ => by positivity))
              (sum_inv_sq_from_three_le N)
          linarith
        rw [hsplit] at hstep1
        linarith
      -- Compare smoothSet P N with Icc 1 N
      have hsub : Finset.Icc 1 N ⊆ smoothSet P N := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [smoothSet_spec hP N]
        refine ⟨hm.1, ?_, ?_⟩
        · intro q hq
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          have hqp := Nat.prime_of_mem_primeFactors hq
          exact ⟨⟨hqp.one_le, le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)) hm.2⟩, hqp⟩
        · intro q hqP
          have hpow : q ^ (m.factorization q) ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m q)
          have hlt : m.factorization q < 2 ^ (m.factorization q) := Nat.lt_two_pow_self
          have h2q : 2 ^ (m.factorization q) ≤ q ^ (m.factorization q) := Nat.pow_le_pow_left (hP q hqP).two_le _
          omega
      have hdiff : ∑ m ∈ smoothSet P N, f m - HPart N = ∑ m ∈ smoothSet P N \ Finset.Icc 1 N, f m := by
        unfold HPart
        rw [← Finset.sum_sdiff hsub]; ring
      have htail : |∑ m ∈ smoothSet P N \ Finset.Icc 1 N, f m| ≤ 1000 / ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        calc |∑ m ∈ smoothSet P N \ Finset.Icc 1 N, f m|
            ≤ ∑ m ∈ smoothSet P N \ Finset.Icc 1 N, |f m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ smoothSet P N \ Finset.Icc 1 N,
                (1 / ((N : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
              apply Finset.sum_le_sum; intro m hm
              simp only [Finset.mem_sdiff, Finset.mem_Icc] at hm
              have hm1 : 1 ≤ m := ((smoothSet_spec hP N m).mp hm.1).1
              have hm_gt : N < m := by omega
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hpow_ge : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hm_gt.le) (by norm_num)
              have hsplit : (m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4) := by
                rw [← Real.rpow_add hm_pos]; norm_num
              simp only [f, abs_div, abs_of_pos hm_pos]
              calc |(hConv m : ℝ)| / (m : ℝ)
                  = (1 / ((m : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
                    conv_lhs => rw [hsplit]
                    ring
                _ ≤ (1 / ((N : ℝ) ^ ((1 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) :=
                    mul_le_mul_of_nonneg_right
                      (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN_pos _) hpow_ge) (by positivity)
          _ = (1 / ((N : ℝ) ^ ((1 : ℝ) / 4))) *
                ∑ m ∈ smoothSet P N \ Finset.Icc 1 N, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / ((N : ℝ) ^ ((1 : ℝ) / 4))) *
                ∑ m ∈ smoothSet P N, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)
          _ ≤ (1 / ((N : ℝ) ^ ((1 : ℝ) / 4))) * 1000 :=
              mul_le_mul_of_nonneg_left (sum_abs_hConv_smooth_le hP N) (by positivity)
          _ = 1000 / ((N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      rw [heuler] at hprod_lb
      have hle_abs := (abs_le.mp htail).2
      linarith
    -- Pass to the limit N -> infinity
    have htend0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / 4 - 1000 / ((N : ℝ) ^ ((1 : ℝ) / 4)))
        Filter.atTop (nhds ((1 : ℝ) / 4 - 0)) := by
      apply Filter.Tendsto.const_sub
      have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ ((1 : ℝ) / 4))) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1000 : ℝ))).div_atTop h1
    rw [sub_zero] at htend0
    exact le_of_tendsto_of_tendsto htend0 HPart_tendsto_H1Const
      (Filter.eventually_atTop.mpr ⟨2, hlower⟩)
  · apply le_of_tendsto HPart_tendsto_H1Const
    filter_upwards [Filter.eventually_ge_atTop 1] with N _
    calc HPart N ≤ ∑ m ∈ Finset.Icc 1 N, |(hConv m : ℝ) / (m : ℝ)| := Finset.sum_le_sum (fun m _ => le_abs_self _)
      _ ≤ ∑ m ∈ Finset.Icc 1 N, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
          apply Finset.sum_le_sum; intro m hm
          simp only [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          rw [abs_div, abs_of_pos hm_pos]
          have hpow : (m : ℝ) ^ ((3 : ℝ) / 4) ≤ (m : ℝ) := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
            calc (m : ℝ) ^ ((3 : ℝ) / 4) ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
              _ = (m : ℝ) := Real.rpow_one _
          exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hm_pos _) hpow
      _ ≤ 1000 := sum_abs_hConv_div_three_quarters_le N

/-- Leading constant C2Const = L4Const * H1Const for sum_{n <= Y} rhoCM n. -/
noncomputable def C2Const : ℝ := L4Const * H1Const

lemma C2Const_bounds : (1 : ℝ) / 6 ≤ C2Const ∧ C2Const ≤ 1000 := by
  unfold C2Const
  have hL := L4Const_bounds
  have hH := H1Const_bounds
  constructor <;> nlinarith

/-- Partial sum asymptotic for rhoCM: sum_{n <= Y} rhoCM n = C2Const * Y + O(Y^(3/4)). -/
theorem sum_rhoCM_asymptotic {Y : ℕ} (hY : 1 ≤ Y) :
    |(∑ n ∈ Finset.Icc 1 Y, (rhoCM n : ℝ)) - C2Const * (Y : ℝ)| ≤
      6000 * ((Y : ℝ) ^ ((3 : ℝ) / 4)) := by
  -- Rewrite via Dirichlet convolution rhoCM = r1 * hConv
  have hconv_sum : ∑ n ∈ Finset.Icc 1 Y, (rhoCM n : ℝ) =
      ∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 Y, (rhoCM n : ℝ) =
        ∑ n ∈ Finset.Icc 1 Y, ∑ d ∈ n.divisors, (r1 (n / d) : ℝ) * (hConv d : ℝ) := by
      apply Finset.sum_congr rfl; intro n hn
      simp only [Finset.mem_Icc] at hn
      have h := rhoCM_eq_r1_conv_hConv hn.1
      have hcast : ((rhoCM n : ℤ) : ℝ) = (rhoCM n : ℝ) := by norm_cast
      rw [← hcast, h]; push_cast; rfl
    rw [h1, Finset.sum_sigma']
    have h2 : ∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) =
        ∑ x ∈ (Finset.Icc 1 Y).sigma (fun m => Finset.Icc 1 (Y / m)),
          (r1 x.2 : ℝ) * (hConv x.1 : ℝ) := by
      symm
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [h2]
    apply Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
      have hd_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hd_le : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
      have hdiv_le : x.1 / x.2 ≤ Y / x.2 := Nat.div_le_div_right hx.1.2
      exact ⟨⟨hd_pos, le_trans hd_le hx.1.2⟩, ⟨Nat.div_pos hd_le hd_pos, hdiv_le⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have hx1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, heq.2, heq.1]
      cases x₁; cases x₂; simp only at heq hx1; subst hx1; cases heq.1; rfl
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
      have hy1_pos : 0 < y.1 := by linarith [hy.1.1]
      have hmul : y.1 * y.2 ≤ Y := by
        have := (Nat.le_div_iff_mul_le hy1_pos).mp hy.2.2; linarith
      refine ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith [hy.1.1, hy.2.1], hmul⟩, ⟨y.2, rfl⟩, by nlinarith [hy.1.1, hy.2.1]⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 hy1_pos))
    · intro _ _; rfl
  rw [hconv_sum]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  -- Split into main term L4Const * Y * HPart Y + truncation error + r1 error
  have hmain_err : |L4Const * (Y : ℝ) * (HPart Y - H1Const)| ≤ 1000 * ((Y : ℝ) ^ ((3 : ℝ) / 4)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith [L4Const_bounds.1] : 0 < L4Const),
      abs_of_pos hY_pos]
    calc L4Const * (Y : ℝ) * |HPart Y - H1Const|
        ≤ 1 * (Y : ℝ) * (1000 / ((Y : ℝ) ^ ((1 : ℝ) / 4))) := by
          have h1 : L4Const * (Y : ℝ) ≤ 1 * (Y : ℝ) :=
            mul_le_mul_of_nonneg_right L4Const_bounds.2 hY_pos.le
          exact mul_le_mul h1 (abs_HPart_sub_H1Const_le hY) (abs_nonneg _) (by positivity)
      _ = 1000 * ((Y : ℝ) ^ ((3 : ℝ) / 4)) := by
          have hsplit : (Y : ℝ) = (Y : ℝ) ^ ((3 : ℝ) / 4) * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hY_pos]; norm_num
          have hne : (Y : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hY_pos _).ne'
          field_simp; linarith [hsplit]
  have hinner_err : |(∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ)) -
      L4Const * (Y : ℝ) * HPart Y| ≤ 5000 * ((Y : ℝ) ^ ((3 : ℝ) / 4)) := by
    unfold HPart
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Icc 1 Y,
          ((hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) -
            L4Const * (Y : ℝ) * ((hConv m : ℝ) / (m : ℝ)))|
        ≤ ∑ m ∈ Finset.Icc 1 Y,
            |(hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) -
              L4Const * (Y : ℝ) * ((hConv m : ℝ) / (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 Y,
            |(hConv m : ℝ)| * (5 * ((Y : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2)) := by
          apply Finset.sum_le_sum; intro m hm
          simp only [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hq_pos : 1 ≤ Y / m := Nat.div_pos hm.2 hm.1
          have hrew : (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) -
              L4Const * (Y : ℝ) * ((hConv m : ℝ) / (m : ℝ)) =
              (hConv m : ℝ) * ((∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) - L4Const * ((Y / m : ℕ) : ℝ)) +
                L4Const * (((Y / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ))) := by ring
          rw [hrew, abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hr1 := sum_r1_asymptotic hq_pos
          have hsqrt_le : Real.sqrt ((Y / m : ℕ) : ℝ) ≤ ((Y : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow]
            apply Real.sqrt_le_sqrt
            rw [le_div_iff₀ hm_pos]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le Y m)
          have hfrac : |((Y / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ)| ≤ 1 := by
            have h1 : ((Y / m : ℕ) : ℝ) ≤ (Y : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ hm_pos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le Y m)
            have h2 : (Y : ℝ) / (m : ℝ) ≤ ((Y / m : ℕ) : ℝ) + 1 := by
              rw [div_le_iff₀ hm_pos]
              have hlt : Y < m * (Y / m + 1) := by
                have := Nat.lt_div_mul_add (a := Y) (by omega : 0 < m); nlinarith
              have : (Y : ℝ) ≤ (m : ℝ) * (((Y / m : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
              linarith
            rw [abs_le]; constructor <;> linarith
          have hge1 : (1 : ℝ) ≤ ((Y : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2) := by
            apply Real.one_le_rpow _ (by norm_num)
            rw [one_le_div hm_pos]; exact_mod_cast hm.2
          have hL4_abs : |L4Const * (((Y / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ))| ≤ 1 := by
            rw [abs_mul, abs_of_pos (by linarith [L4Const_bounds.1] : 0 < L4Const)]
            calc L4Const * |((Y / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ)|
                ≤ 1 * 1 := mul_le_mul L4Const_bounds.2 hfrac (abs_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
          calc |(∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) - L4Const * ((Y / m : ℕ) : ℝ)) +
                L4Const * (((Y / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ))|
              ≤ |∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ) - L4Const * ((Y / m : ℕ) : ℝ)| +
                |L4Const * (((Y / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ))| := abs_add_le _ _
            _ ≤ 4 * ((Y : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2) + 1 := by linarith
            _ ≤ 5 * ((Y : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2) := by linarith
      _ ≤ ∑ m ∈ Finset.Icc 1 Y,
            (5 * ((Y : ℝ) ^ ((3 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
          apply Finset.sum_le_sum; intro m hm
          simp only [Finset.mem_Icc] at hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hpow_le : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (Y : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm.2) (by norm_num)
          rw [Real.div_rpow hY_pos.le hm_pos.le]
          have hsplit_Y : (Y : ℝ) ^ ((3 : ℝ) / 4) = (Y : ℝ) ^ ((1 : ℝ) / 2) * (Y : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hY_pos]; norm_num
          have hsplit_m : (m : ℝ) ^ ((3 : ℝ) / 4) = (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_add hm_pos]; norm_num
          have hm12_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
          have hm14_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hm_pos _
          have hquot : 1 / ((m : ℝ) ^ ((1 : ℝ) / 2)) ≤
              (Y : ℝ) ^ ((1 : ℝ) / 4) / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
            rw [hsplit_m, div_le_div_iff₀ hm12_pos (by positivity)]
            nlinarith
          calc |(hConv m : ℝ)| * (5 * ((Y : ℝ) ^ ((1 : ℝ) / 2) / (m : ℝ) ^ ((1 : ℝ) / 2)))
              = 5 * |(hConv m : ℝ)| * (Y : ℝ) ^ ((1 : ℝ) / 2) * (1 / ((m : ℝ) ^ ((1 : ℝ) / 2))) := by ring
            _ ≤ 5 * |(hConv m : ℝ)| * (Y : ℝ) ^ ((1 : ℝ) / 2) *
                  ((Y : ℝ) ^ ((1 : ℝ) / 4) / ((m : ℝ) ^ ((3 : ℝ) / 4))) :=
                mul_le_mul_of_nonneg_left hquot (by positivity)
            _ = (5 * ((Y : ℝ) ^ ((3 : ℝ) / 4))) * (|(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4))) := by
                rw [hsplit_Y]; ring
      _ = (5 * ((Y : ℝ) ^ ((3 : ℝ) / 4))) *
            ∑ m ∈ Finset.Icc 1 Y, |(hConv m : ℝ)| / ((m : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [← Finset.mul_sum]
      _ ≤ (5 * ((Y : ℝ) ^ ((3 : ℝ) / 4))) * 1000 :=
          mul_le_mul_of_nonneg_left (sum_abs_hConv_div_three_quarters_le Y) (by positivity)
      _ = 5000 * ((Y : ℝ) ^ ((3 : ℝ) / 4)) := by ring
  unfold C2Const
  have htri : (∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ)) -
      L4Const * H1Const * (Y : ℝ) =
      ((∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ)) -
        L4Const * (Y : ℝ) * HPart Y) +
      L4Const * (Y : ℝ) * (HPart Y - H1Const) := by ring
  rw [htri]
  calc |((∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ)) -
        L4Const * (Y : ℝ) * HPart Y) +
        L4Const * (Y : ℝ) * (HPart Y - H1Const)|
      ≤ |(∑ m ∈ Finset.Icc 1 Y, (hConv m : ℝ) * ∑ k ∈ Finset.Icc 1 (Y / m), (r1 k : ℝ)) -
          L4Const * (Y : ℝ) * HPart Y| +
        |L4Const * (Y : ℝ) * (HPart Y - H1Const)| := abs_add_le _ _
    _ ≤ 6000 * ((Y : ℝ) ^ ((3 : ℝ) / 4)) := by linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
