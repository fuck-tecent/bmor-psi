import Mathlib

-- Source: KcOmegaWeightTail by liuzhou1234321.
section
open Finset Real
open ArithmeticFunction (cardFactors cardFactors_mul cardFactors_eq_sum_factorization cardFactors_pos_iff_one_lt cardFactors_eq_zero_iff_eq_zero_or_one cardFactors_apply_prime)
open Nat (primesLE primesLE_succ floor floor_le floor_lt factorial factorial_succ factorial_pos factorial_le_pow cast_nonneg prime_of_mem_primeFactors dvd_of_mem_primeFactors mem_primeFactors support_factorization prime_of_mem_primesLE le_of_mem_primesLE mem_primesLE le_floor_iff le_of_dvd one_le_iff_ne_zero ordProj_dvd mul_div_cancel' div_le_self)

private lemma ite_true_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]

private lemma ite_false_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := by
  rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]

private lemma sum_pow_half_bound (M : ℕ) :
    ∑ k ∈ range M, ((k : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ k ≤ 22 := by
  suffices h :
      ∑ k ∈ range M, ((k : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ k =
        22 - (2 * (M : ℝ) ^ 2 + 12 * (M : ℝ) + 22) * (1 / 2 : ℝ) ^ M by
    rw [h]
    have hnn : 0 ≤ (2 * (M : ℝ) ^ 2 + 12 * (M : ℝ) + 22) * (1 / 2 : ℝ) ^ M := by positivity
    linarith
  induction M with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_inv_sq_le_one (N : ℕ) :
    ∑ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Icc 2 n, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) =
        1 - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        have hnotmem : m + 1 ∉ Icc 2 m := by
          simp only [mem_Icc]
          omega
        rw [hIcc, sum_insert hnotmem, ih hm1]
        push_cast
        ring
  rcases le_or_gt N 1 with hN | hN
  · have hemp : Icc 2 N = ∅ := by
      ext x
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    norm_num
  · calc
      ∑ k ∈ Icc 2 N, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Icc 2 N, ((1 : ℝ) / ((k : ℝ) - 1) - (1 : ℝ) / (k : ℝ)) := by
          refine sum_le_sum fun k hk => ?_
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
          rw [div_sub_div _ _ (ne_of_gt hk1) (ne_of_gt hk0)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = 1 - (1 : ℝ) / (N : ℝ) := htele N (by omega)
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
          linarith

private lemma sum_inv_mul_sub_two_le_one (N : ℕ) :
    ∑ k ∈ Icc 3 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) ≤ 1 := by
  have htele : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 3 n, ((1 : ℝ) / ((k : ℝ) - 2) - (1 : ℝ) / (k : ℝ)) =
        (3 : ℝ) / 2 - (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m ≤ 1
      · have : m = 1 := by omega
        subst this
        norm_num
      · have hIcc : Icc 3 (m + 1) = insert (m + 1) (Icc 3 m) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        have hnotmem : m + 1 ∉ Icc 3 m := by
          simp only [mem_Icc]
          omega
        rw [hIcc, sum_insert hnotmem, ih (by omega)]
        push_cast
        ring
  rcases le_or_gt N 2 with hN | hN
  · have hemp : Icc 3 N = ∅ := by
      ext x
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    norm_num
  · have hstep :
        ∑ k ∈ Icc 3 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) =
        (1 / 2 : ℝ) * ∑ k ∈ Icc 3 N, ((1 : ℝ) / ((k : ℝ) - 2) - (1 : ℝ) / (k : ℝ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk2 : (k : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hk0, hk2]
      ring
    rw [hstep, htele N (by omega)]
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / ((N : ℝ) - 1) := by
      have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      positivity
    linarith

private lemma exp_sub_one_le_exp_one_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    exp t - 1 ≤ exp 1 * t := by
  have h1 : 1 - t ≤ exp (-t) := by
    have := add_one_le_exp (-t)
    linarith
  have h2 : exp t * (1 - t) ≤ exp t * exp (-t) :=
    mul_le_mul_of_nonneg_left h1 (exp_pos t).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h2
  have h3 : exp t ≤ exp 1 := exp_le_exp.mpr ht1
  have h4 : exp t * t ≤ exp 1 * t := mul_le_mul_of_nonneg_right h3 ht0
  linarith

private lemma geom_sum_from_two_le {q δ : ℝ} (hq0 : 0 ≤ q) (hqδ : q ≤ δ) (hδ1 : δ < 1) (M : ℕ) :
    ∑ a ∈ Icc 2 M, q ^ a ≤ q ^ 2 / (1 - δ) := by
  rcases lt_or_ge M 2 with hM | hM
  · have hemp : Icc 2 M = ∅ := by
      ext x
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    have : 0 < 1 - δ := by linarith
    positivity
  · have hshift :
        ∑ a ∈ Icc 2 M, q ^ a =
          q ^ 2 * ∑ j ∈ range (M - 1), q ^ j := by
      rw [mul_sum]
      refine sum_nbij' (fun a => a - 2) (fun j => j + 2) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_Icc] at ha
        simp only [mem_range]
        omega
      · intro j hj
        simp only [mem_range] at hj
        simp only [mem_Icc]
        omega
      · intro a ha
        simp only [mem_Icc] at ha
        omega
      · intro j _
        omega
      · intro a ha
        simp only [mem_Icc] at ha
        rw [← pow_add, show 2 + (a - 2) = a by omega]
    rw [hshift]
    have hq1 : q < 1 := lt_of_le_of_lt hqδ hδ1
    have hgeom : ∑ j ∈ range (M - 1), q ^ j ≤ 1 / (1 - q) := by
      rw [geom_sum_eq (ne_of_lt hq1)]
      have hsub : 1 - q > 0 := by linarith
      have hpow : 0 ≤ q ^ (M - 1) := pow_nonneg hq0 _
      rw [show (q ^ (M - 1) - 1) / (q - 1) = (1 - q ^ (M - 1)) / (1 - q) by
        have hne : q - 1 ≠ 0 := by linarith
        have hne' : 1 - q ≠ 0 := by linarith
        field_simp [hne, hne']
        ring]
      exact div_le_div_of_nonneg_right (by linarith) hsub.le
    have hinv : 1 / (1 - q) ≤ 1 / (1 - δ) := by
      have h1 : 0 < 1 - δ := by linarith
      have h2 : 1 - δ ≤ 1 - q := by linarith
      exact one_div_le_one_div_of_le h1 h2
    calc
      q ^ 2 * ∑ j ∈ range (M - 1), q ^ j
        ≤ q ^ 2 * (1 / (1 - δ)) :=
          mul_le_mul_of_nonneg_left (le_trans hgeom hinv) (sq_nonneg q)
      _ = q ^ 2 / (1 - δ) := by ring

private lemma factorial_div_le_pow {r' j : ℕ} (hj : j ≤ r') :
    (factorial r' : ℝ) / (factorial (r' - j) : ℝ) ≤ (r' : ℝ) ^ j := by
  have hnat : factorial r' ≤ factorial (r' - j) * r' ^ j := by
    induction j with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ r' := by omega
      have hstep : r' - k = (r' - (k + 1)) + 1 := by omega
      have hfac : factorial (r' - k) = (r' - k) * factorial (r' - (k + 1)) := by
        conv_lhs => rw [hstep]
        rw [factorial_succ, ← hstep]
      calc
        factorial r' ≤ factorial (r' - k) * r' ^ k := ih hk
        _ = factorial (r' - (k + 1)) * (r' - k) * r' ^ k := by rw [hfac]; ring
        _ ≤ factorial (r' - (k + 1)) * r' * r' ^ k := by
            gcongr
            omega
        _ = factorial (r' - (k + 1)) * r' ^ (k + 1) := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < (factorial (r' - j) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hcast : (factorial r' : ℝ) ≤ (factorial (r' - j) : ℝ) * (r' : ℝ) ^ j := by
    exact_mod_cast hnat
  linarith

private lemma one_add_div_pow_le_exp {m C R : ℝ} {r' : ℕ}
    (hm : 0 < m) (hC : 0 ≤ C) (hr' : (r' : ℝ) ≤ R * m) :
    (m + C) ^ r' ≤ exp (C * R) * m ^ r' := by
  have h1 : 1 + C / m ≤ exp (C / m) := by
    have := add_one_le_exp (C / m)
    linarith
  have h2 : (1 + C / m) ^ r' ≤ (exp (C / m)) ^ r' :=
    pow_le_pow_left₀ (by positivity) h1 r'
  rw [← exp_nat_mul] at h2
  have h3 : (r' : ℝ) * (C / m) ≤ C * R := by
    have hmul : (r' : ℝ) * C ≤ (R * m) * C := mul_le_mul_of_nonneg_right hr' hC
    calc
      (r' : ℝ) * (C / m) = ((r' : ℝ) * C) / m := by ring
      _ ≤ ((R * m) * C) / m := div_le_div_of_nonneg_right hmul hm.le
      _ = C * R := by field_simp [ne_of_gt hm]
  have h4 : exp ((r' : ℝ) * (C / m)) ≤ exp (C * R) := exp_le_exp.mpr h3
  have h5 : (1 + C / m) ^ r' ≤ exp (C * R) := le_trans h2 h4
  have h6 : (m + C) ^ r' = (1 + C / m) ^ r' * m ^ r' := by
    rw [← mul_pow]
    congr 1
    field_simp [ne_of_gt hm]
  rw [h6]
  exact mul_le_mul_of_nonneg_right h5 (pow_nonneg hm.le r')

private lemma pow_div_dvd_factorial (p n : ℕ) : p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [factorial_succ, Nat.succ_div]
    split_ifs with hdvd
    · rw [pow_add, pow_one, mul_comm (p ^ (k / p)) p]
      exact mul_dvd_mul hdvd ih
    · rw [add_zero]
      exact dvd_mul_of_dvd_right ih (k + 1)

private lemma prod_primesLE_pow_div_dvd_factorial (n : ℕ) :
    (∏ p ∈ primesLE n, p ^ (n / p)) ∣ n.factorial := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∏ p ∈ S, p ^ (n / p)) ∣ n.factorial := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q T hqT ih =>
      rw [prod_insert hqT]
      have hq_pr : Nat.Prime q := hS q (mem_insert_self q T)
      have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ (n / q)) (∏ p ∈ T, p ^ (n / p)) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hqp : q ≠ p := fun heq => hqT (heq ▸ hp)
        exact ((Nat.coprime_primes hq_pr (hT_pr p hp)).mpr hqp).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (pow_div_dvd_factorial q n) (ih hT_pr)
  exact hgen (primesLE n) (fun _ hp => prime_of_mem_primesLE hp)

private lemma mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesLE n, log (p : ℝ) / (p : ℝ) ≤ log (n : ℝ) + log 4 := by
  have hdvd : (∏ p ∈ primesLE n, p ^ (n / p)) ∣ n.factorial :=
    prod_primesLE_pow_div_dvd_factorial n
  have hle_fac : (∏ p ∈ primesLE n, p ^ (n / p)) ≤ n.factorial :=
    le_of_dvd (factorial_pos n) hdvd
  have hle_pow : (∏ p ∈ primesLE n, p ^ (n / p)) ≤ n ^ n :=
    le_trans hle_fac (factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ primesLE n, p ^ (n / p) : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ primesLE n, p ^ (n / p) :=
      prod_pos fun p hp => pow_pos (prime_of_mem_primesLE hp).pos _
    exact_mod_cast this
  have hlog_le :
      log ((∏ p ∈ primesLE n, p ^ (n / p) : ℕ) : ℝ) ≤
        log ((n ^ n : ℕ) : ℝ) :=
    log_le_log hprod_pos (by exact_mod_cast hle_pow)
  have hlog_lhs :
      log ((∏ p ∈ primesLE n, p ^ (n / p) : ℕ) : ℝ) =
        ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * log (p : ℝ) := by
    rw [Nat.cast_prod, log_prod]
    · refine sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, log_pow]
    · intro p hp
      exact_mod_cast pow_ne_zero (n / p) (prime_of_mem_primesLE hp).pos.ne'
  have hlog_rhs : log ((n ^ n : ℕ) : ℝ) = (n : ℝ) * log (n : ℝ) := by
    rw [Nat.cast_pow, log_pow]
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hdiv_bound :
      (n : ℝ) * (∑ p ∈ primesLE n, log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ primesLE n, log (p : ℝ)) ≤
        ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * log (p : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (prime_of_mem_primesLE hp).pos
    have hlog_nn : 0 ≤ log (p : ℝ) :=
      log_nonneg (by exact_mod_cast (prime_of_mem_primesLE hp).one_le)
    have hlt_nat : n < p * (n / p + 1) := Nat.lt_mul_div_succ n (prime_of_mem_primesLE hp).pos
    have hlt_real : (n : ℝ) ≤ (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by
      have : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
      linarith
    have hdiv_sub : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    calc
      (n : ℝ) * (log (p : ℝ) / (p : ℝ)) - log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_sub hlog_nn
  have htheta : ∑ p ∈ primesLE n, log (p : ℝ) ≤ log 4 * (n : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcombined :
      (n : ℝ) * (∑ p ∈ primesLE n, log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * (log (n : ℝ) + log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcombined hn_pos

private lemma mertens_second_sbp (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ primesLE n, log (p : ℝ) / (p : ℝ)) / log (n : ℝ) +
      ∑ k ∈ Ico 2 n,
        (∑ p ∈ primesLE k, log (p : ℝ) / (p : ℝ)) *
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this
      have h2 : primesLE 2 = {2} := by decide
      have hlog2 : log (2 : ℝ) ≠ 0 := ne_of_gt (log_pos (by norm_num))
      simp [h2]
      field_simp [hlog2]
    · have hIco : Ico 2 (m + 1) = insert m (Ico 2 m) := by
        ext x
        simp only [mem_Ico, mem_insert]
        omega
      have hnotmem : m ∉ Ico 2 m := by
        simp only [mem_Ico]
        omega
      have hlogm : log (m : ℝ) ≠ 0 :=
        ne_of_gt (log_pos (by exact_mod_cast (show 1 < m by omega)))
      have hlogm1 : log ((m + 1 : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (log_pos (by exact_mod_cast (show 1 < m + 1 by omega)))
      rw [hIco, sum_insert hnotmem]
      rw [primesLE_succ]
      split_ifs with hprime
      · rw [sum_insert (Nat.notMem_primesLE m),
            sum_insert (Nat.notMem_primesLE m), ih (by omega)]
        field_simp [hlogm, hlogm1]
        ring
      · rw [ih (by omega)]
        field_simp [hlogm, hlogm1]
        ring

private lemma mertens_second_upper (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ) ≤ log (log (n : ℝ)) + 4 := by
  rw [mertens_second_sbp n hn]
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < log (k : ℝ) := fun k hk =>
    log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogn : 0 < log (n : ℝ) := hlog_pos n hn
  have hterm1 :
      (∑ p ∈ primesLE n, log (p : ℝ) / (p : ℝ)) / log (n : ℝ) ≤
        (log (n : ℝ) + log 4) / log (n : ℝ) :=
    div_le_div_of_nonneg_right (mertens_first_upper n (by omega)) hlogn.le
  have hterm2 :
      (∑ k ∈ Ico 2 n,
        (∑ p ∈ primesLE k, log (p : ℝ) / (p : ℝ)) *
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))) ≤
      ∑ k ∈ Ico 2 n,
        (log (k : ℝ) + log 4) *
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ)) := by
    refine sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hlk : 0 < log (k : ℝ) := hlog_pos k hk2
    have hlk1 : log (k : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0 ≤ (1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le hlk hlk1
      linarith
    exact mul_le_mul_of_nonneg_right (mertens_first_upper k (by omega)) hdiff_nn
  have htele_inv :
      (∑ k ∈ Ico 2 n,
        ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))) =
      (1 : ℝ) / log (2 : ℝ) - (1 : ℝ) / log (n : ℝ) := by
    have h := sum_Ico_sub (f := fun k : ℕ => -(1 : ℝ) / log (k : ℝ)) hn
    have h1 : ∀ k : ℕ,
        (1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ) =
          -(1 : ℝ) / log ((k + 1 : ℕ) : ℝ) - -(1 : ℝ) / log (k : ℝ) := by
      intro k; ring
    simp_rw [h1]
    rw [h]
    ring
  have htele_log :
      (∑ k ∈ Ico 2 n,
        log (k : ℝ) *
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))) ≤
      log (log (n : ℝ)) - log (log (2 : ℝ)) := by
    calc
      ∑ k ∈ Ico 2 n,
          log (k : ℝ) *
            ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Ico 2 n,
            (log (log ((k + 1 : ℕ) : ℝ)) - log (log (k : ℝ))) := by
          refine sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          have hlk : 0 < log (k : ℝ) := hlog_pos k hk2
          have hlk1 : 0 < log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
          have hsub :
              log (log (k : ℝ) / log ((k + 1 : ℕ) : ℝ)) ≤
                log (k : ℝ) / log ((k + 1 : ℕ) : ℝ) - 1 :=
            log_le_sub_one_of_pos (div_pos hlk hlk1)
          rw [log_div (ne_of_gt hlk) (ne_of_gt hlk1)] at hsub
          have heq :
              log (k : ℝ) *
                ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ)) =
              1 - log (k : ℝ) / log ((k + 1 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hlk, ne_of_gt hlk1]
          rw [heq]
          linarith
      _ = log (log (n : ℝ)) - log (log (2 : ℝ)) := by
          exact sum_Ico_sub (f := fun k : ℕ => log (log (k : ℝ))) hn
  have hsplit :
      (∑ k ∈ Ico 2 n,
        (log (k : ℝ) + log 4) *
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))) =
      (∑ k ∈ Ico 2 n,
        log (k : ℝ) *
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))) +
      log 4 *
        (∑ k ∈ Ico 2 n,
          ((1 : ℝ) / log (k : ℝ) - (1 : ℝ) / log ((k + 1 : ℕ) : ℝ))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => by ring
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, log_pow]
    norm_num
  have hlog2_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hloglog2 : -1 < log (log (2 : ℝ)) := by
    have hexp_lt : exp (-1) < log (2 : ℝ) := by
      have h1 : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
      have h2 : exp (-1) < 1 / 2 := by
        rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]
        linarith
      linarith [log_two_gt_d9]
    have := log_lt_log (exp_pos (-1)) hexp_lt
    rwa [log_exp] at this
  have hterm1_eq :
      (log (n : ℝ) + log 4) / log (n : ℝ) +
        log 4 * ((1 : ℝ) / log (2 : ℝ) - (1 : ℝ) / log (n : ℝ)) = 3 := by
    rw [hlog4]
    field_simp [ne_of_gt hlogn, ne_of_gt hlog2_pos]
    ring
  rw [htele_inv] at hsplit
  linarith [hterm1, hterm2, hsplit, htele_log, hterm1_eq, hloglog2]

private lemma primeFactors_tail_sum_le {n : ℕ} {x y : ℝ}
    (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (hy : 2 ≤ y) :
    ∑ p ∈ n.primeFactors.filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      log x / (y * log y) := by
  set S := n.primeFactors.filter (fun p : ℕ => y < (p : ℝ))
  have hy0 : 0 < y := by linarith
  have hlogy : 0 < log y := log_pos (by linarith)
  have hdvd : (∏ p ∈ S, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset S n.primeFactors (fun p => p)
      (filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
  have hprod_le_n : (∏ p ∈ S, (p : ℝ)) ≤ (n : ℝ) := by
    have : (∏ p ∈ S, p) ≤ n := le_of_dvd (by omega) hdvd
    rw [← Nat.cast_prod]
    exact_mod_cast this
  have hpow_le : y ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hy0.le)
      (fun p hp => le_of_lt (mem_filter.mp hp).2)
  have hpow_le_x : y ^ S.card ≤ x := le_trans hpow_le (le_trans hprod_le_n hnx)
  have hcard_log : (S.card : ℝ) * log y ≤ log x := by
    have hlog := log_le_log (pow_pos hy0 S.card) hpow_le_x
    rwa [log_pow] at hlog
  have hcard_le : (S.card : ℝ) ≤ log x / log y := by
    rwa [le_div_iff₀ hlogy]
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) / y := by
    calc
      ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ S, (1 : ℝ) / y := by
        refine sum_le_sum fun p hp => ?_
        have hpy : y < (p : ℝ) := (mem_filter.mp hp).2
        exact one_div_le_one_div_of_le hy0 hpy.le
      _ = (S.card : ℝ) / y := by
        rw [sum_const, nsmul_eq_mul]
        ring
  calc
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) / y := hsum_le
    _ ≤ (log x / log y) / y := div_le_div_of_nonneg_right hcard_le hy0.le
    _ = log x / (y * log y) := by ring

private lemma elem_symm_mul_factorial_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    (factorial k : ℝ) * (∑ A ∈ P.powersetCard k, ∏ p ∈ A, f p) ≤ (∑ p ∈ P, f p) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep :
        ((m + 1 : ℕ) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p) ≤
          (∑ p ∈ P, f p) * (∑ B ∈ P.powersetCard m, ∏ q ∈ B, f q) := by
      have hlhs :
          ((m + 1 : ℕ) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p) =
            ∑ A ∈ P.powersetCard (m + 1), ∑ p ∈ A, f p * ∏ q ∈ A.erase p, f q := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have hcard : A.card = m + 1 := (mem_powersetCard.mp hA).2
        have hinner : ∀ p ∈ A, f p * ∏ q ∈ A.erase p, f q = ∏ q ∈ A, f q := fun p hp =>
          mul_prod_erase A f hp
        rw [sum_congr rfl hinner, sum_const, hcard, nsmul_eq_mul]
      have hbij :
          (∑ A ∈ P.powersetCard (m + 1), ∑ p ∈ A, f p * ∏ q ∈ A.erase p, f q) =
            ∑ p ∈ P, ∑ B ∈ (P.powersetCard m).filter (fun B => p ∉ B), f p * ∏ q ∈ B, f q := by
        rw [sum_sigma', sum_sigma']
        refine sum_nbij' (fun x => ⟨x.2, x.1.erase x.2⟩) (fun y => ⟨insert y.1 y.2, y.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_sigma, mem_powersetCard, mem_filter] at hx ⊢
          rcases hx with ⟨⟨hsub, hcard⟩, hpA⟩
          refine ⟨hsub hpA, ⟨?_, ?_⟩, notMem_erase x.2 x.1⟩
          · exact Finset.Subset.trans (erase_subset _ _) hsub
          · rw [card_erase_of_mem hpA, hcard]; omega
        · intro y hy
          simp only [mem_sigma, mem_powersetCard, mem_filter] at hy ⊢
          rcases hy with ⟨hpP, ⟨hsub, hcard⟩, hpB⟩
          refine ⟨⟨insert_subset_iff.mpr ⟨hpP, hsub⟩, ?_⟩, mem_insert_self y.1 y.2⟩
          rw [card_insert_of_notMem hpB, hcard]
        · intro x hx
          simp only [mem_sigma] at hx
          cases x
          simp [insert_erase hx.2]
        · intro y hy
          simp only [mem_sigma, mem_filter] at hy
          cases y
          simp [erase_insert hy.2.2]
        · intro _ _
          rfl
      rw [hlhs, hbij, sum_mul]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hf p hp)
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro B hB _
      exact prod_nonneg fun q hq => hf q ((mem_powersetCard.mp hB).1 hq)
    have hSnn : 0 ≤ ∑ p ∈ P, f p := sum_nonneg hf
    have hfac : (factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (factorial m : ℝ) := by
      rw [factorial_succ]
      push_cast
      ring
    calc
      (factorial (m + 1) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p)
        = (factorial m : ℝ) * (((m + 1 : ℕ) : ℝ) * (∑ A ∈ P.powersetCard (m + 1), ∏ p ∈ A, f p)) := by
            rw [hfac]; ring
      _ ≤ (factorial m : ℝ) * ((∑ p ∈ P, f p) * (∑ B ∈ P.powersetCard m, ∏ q ∈ B, f q)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ p ∈ P, f p) * ((factorial m : ℝ) * (∑ B ∈ P.powersetCard m, ∏ q ∈ B, f q)) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ m := mul_le_mul_of_nonneg_left ih hSnn
      _ = (∑ p ∈ P, f p) ^ (m + 1) := by rw [pow_succ']

private lemma sum_le_inj {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {g : α → ℝ} {h : β → ℝ} (f : α → β)
    (hmaps : ∀ a ∈ s, g a ≠ 0 → f a ∈ t)
    (hinj : ∀ a1 ∈ s, g a1 ≠ 0 → ∀ a2 ∈ s, g a2 ≠ 0 → f a1 = f a2 → a1 = a2)
    (hnn : ∀ b ∈ t, 0 ≤ h b)
    (hle : ∀ a ∈ s, g a ≠ 0 → g a ≤ h (f a)) :
    ∑ a ∈ s, g a ≤ ∑ b ∈ t, h b := by
  classical
  rw [← sum_filter_ne_zero (s := s)]
  calc
    ∑ a ∈ s.filter (fun a => g a ≠ 0), g a
      ≤ ∑ a ∈ s.filter (fun a => g a ≠ 0), h (f a) :=
        sum_le_sum fun a ha => hle a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    _ = ∑ b ∈ (s.filter (fun a => g a ≠ 0)).image f, h b := by
        rw [sum_image]
        intro a1 ha1 a2 ha2 heq
        exact hinj a1 (mem_filter.mp ha1).1 (mem_filter.mp ha1).2
                   a2 (mem_filter.mp ha2).1 (mem_filter.mp ha2).2 heq
    _ ≤ ∑ b ∈ t, h b := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun b hb _ => hnn b hb)
        intro b hb
        rcases mem_image.mp hb with ⟨a, ha, rfl⟩
        exact hmaps a (mem_filter.mp ha).1 (mem_filter.mp ha).2

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ α = ∏ i ∈ s, (f i) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    have ha : 0 ≤ f a := hf a (mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    rw [mul_rpow ha (prod_nonneg ht), ih ht]

private lemma sum_squarefree_cardFactors_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p)
    (N k : ℕ) :
    (∑ d ∈ (range N).filter (fun d => 1 ≤ d ∧ Squarefree d ∧
        cardFactors d = k ∧ d.primeFactors ⊆ P),
      ∏ p ∈ d.primeFactors, f p) ≤
    (∑ p ∈ P, f p) ^ k / (factorial k : ℝ) := by
  set D := (range N).filter (fun d => 1 ≤ d ∧ Squarefree d ∧
    cardFactors d = k ∧ d.primeFactors ⊆ P)
  have hle_symm :
      (∑ d ∈ D, ∏ p ∈ d.primeFactors, f p) ≤ ∑ A ∈ P.powersetCard k, ∏ p ∈ A, f p := by
    refine sum_le_inj (fun d => d.primeFactors) ?_ ?_ ?_ ?_
    · intro d hd _
      simp only [D, mem_filter] at hd
      rcases hd with ⟨_, hd1, hsq, hcf, hsub⟩
      refine mem_powersetCard.mpr ⟨hsub, ?_⟩
      have hcard : cardFactors d = d.primeFactors.card := by
        rw [cardFactors_eq_sum_factorization, Finsupp.sum,
            support_factorization]
        have hone : ∀ p ∈ d.primeFactors, d.factorization p = 1 := fun p hp => by
          have hp_pr : Nat.Prime p := prime_of_mem_primeFactors hp
          have hge1 : 1 ≤ d.factorization p :=
            one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [support_factorization]))
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt
            have h2dvd : p * p ∣ d := by
              rw [← sq]
              exact dvd_trans (pow_dvd_pow p (by omega)) (ordProj_dvd d p)
            have h1 := Nat.isUnit_iff.mp (hsq p h2dvd)
            have h2 := hp_pr.two_le
            omega
          omega
        rw [sum_congr rfl hone, sum_const, smul_eq_mul, mul_one]
      omega
    · intro d1 hd1 _ d2 hd2 _ heq
      simp only [D, mem_filter] at hd1 hd2
      have h1 := Nat.prod_primeFactors_of_squarefree hd1.2.2.1
      have h2 := Nat.prod_primeFactors_of_squarefree hd2.2.2.1
      rw [← h1, ← h2, heq]
    · intro A hA
      exact prod_nonneg fun p hp => hf p ((mem_powersetCard.mp hA).1 hp)
    · intro _ _ _
      exact le_rfl
  have hfac_pos : (0 : ℝ) < (factorial k : ℝ) := by positivity
  rw [le_div_iff₀ hfac_pos]
  calc
    (∑ d ∈ D, ∏ p ∈ d.primeFactors, f p) * (factorial k : ℝ)
      = (factorial k : ℝ) * (∑ d ∈ D, ∏ p ∈ d.primeFactors, f p) := by ring
    _ ≤ (factorial k : ℝ) * (∑ A ∈ P.powersetCard k, ∏ p ∈ A, f p) :=
        mul_le_mul_of_nonneg_left hle_symm hfac_pos.le
    _ ≤ (∑ p ∈ P, f p) ^ k := elem_symm_mul_factorial_le P f hf k

private lemma sum_squarefull_le_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (h : ℕ → ℕ → ℝ) (hh : ∀ p ∈ P, ∀ a, 0 ≤ h p a) (N M : ℕ) :
    (∑ d ∈ (range N).filter (fun d => 1 ≤ d ∧
        ∀ p ∈ d.primeFactors, p ∈ P ∧ 2 ≤ d.factorization p ∧ d.factorization p ≤ M),
      ∏ p ∈ d.primeFactors, h p (d.factorization p)) ≤
    ∏ p ∈ P, (1 + ∑ a ∈ Icc 2 M, h p a) := by
  induction P using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    set S := (range N).filter (fun d => 1 ≤ d ∧
      ∀ p ∈ d.primeFactors, p ∈ (∅ : Finset ℕ) ∧ 2 ≤ d.factorization p ∧ d.factorization p ≤ M)
    have hsub : S ⊆ {1} := by
      intro d hd
      simp only [S, mem_filter] at hd
      have hemp : d.primeFactors = ∅ := by
        ext p
        simp only [notMem_empty, iff_false]
        intro hp
        exact notMem_empty p (hd.2.2 p hp).1
      have hd1 : d = 1 := by
        have h0 : d ≠ 0 := by omega
        have := Nat.prod_factorization_pow_eq_self h0
        rw [Finsupp.prod, support_factorization, hemp, prod_empty] at this
        exact this.symm
      exact mem_singleton.mpr hd1
    calc
      ∑ d ∈ S, ∏ p ∈ d.primeFactors, h p (d.factorization p)
        ≤ ∑ d ∈ ({1} : Finset ℕ), ∏ p ∈ d.primeFactors, h p (d.factorization p) := by
          refine sum_le_sum_of_subset_of_nonneg hsub ?_
          intro d hd _
          simp only [mem_singleton] at hd
          subst hd
          simp
      _ = 1 := by simp
  | @insert q P hqP ih =>
    have hq_pr : Nat.Prime q := hP q (mem_insert_self q P)
    have hP' : ∀ p ∈ P, Nat.Prime p := fun p hp => hP p (mem_insert_of_mem hp)
    have hh' : ∀ p ∈ P, ∀ a, 0 ≤ h p a := fun p hp => hh p (mem_insert_of_mem hp)
    have hhq : ∀ a, 0 ≤ h q a := hh q (mem_insert_self q P)
    set S_ins := (range N).filter (fun d => 1 ≤ d ∧
      ∀ p ∈ d.primeFactors, p ∈ insert q P ∧ 2 ≤ d.factorization p ∧ d.factorization p ≤ M)
    set S_P := (range N).filter (fun d => 1 ≤ d ∧
      ∀ p ∈ d.primeFactors, p ∈ P ∧ 2 ≤ d.factorization p ∧ d.factorization p ≤ M)
    have hsplit :
        (∑ d ∈ S_ins, ∏ p ∈ d.primeFactors, h p (d.factorization p)) =
          (∑ d ∈ S_ins.filter (fun d => d.factorization q = 0),
            ∏ p ∈ d.primeFactors, h p (d.factorization p)) +
          ∑ a ∈ Icc 2 M,
            ∑ d ∈ S_ins.filter (fun d => d.factorization q = a),
              ∏ p ∈ d.primeFactors, h p (d.factorization p) := by
      have hpart := (sum_filter_add_sum_filter_not S_ins (fun d => d.factorization q = 0)
        (fun d => ∏ p ∈ d.primeFactors, h p (d.factorization p))).symm
      rw [hpart]
      congr 1
      have hfib := (sum_fiberwise_of_maps_to
        (s := S_ins.filter (fun d => d.factorization q ≠ 0))
        (t := Icc 2 M)
        (g := fun d => d.factorization q)
        (f := fun d => ∏ p ∈ d.primeFactors, h p (d.factorization p))
        (fun d hd => by
          simp only [S_ins, mem_filter] at hd
          have hqm : q ∈ d.primeFactors := by
            rw [← support_factorization, Finsupp.mem_support_iff]
            exact hd.2
          have hcond := hd.1.2.2 q hqm
          exact mem_Icc.mpr ⟨hcond.2.1, hcond.2.2⟩)).symm
      rw [hfib]
      refine sum_congr rfl fun a ha => ?_
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [mem_filter, mem_Icc] at ha ⊢
      constructor
      · intro h1; exact ⟨h1.1.1, h1.2⟩
      · intro h1; exact ⟨⟨h1.1, by omega⟩, h1.2⟩
    have hzero_le :
        (∑ d ∈ S_ins.filter (fun d => d.factorization q = 0),
          ∏ p ∈ d.primeFactors, h p (d.factorization p)) ≤
        ∑ d ∈ S_P, ∏ p ∈ d.primeFactors, h p (d.factorization p) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro d hd
        simp only [S_ins, S_P, mem_filter] at hd ⊢
        refine ⟨hd.1.1, hd.1.2.1, fun p hp => ?_⟩
        have hc := hd.1.2.2 p hp
        have hpq : p ≠ q := by
          intro heq
          subst heq
          have hne := Finsupp.mem_support_iff.mp (by rwa [support_factorization])
          exact hne hd.2
        exact ⟨(mem_insert.mp hc.1).resolve_left hpq, hc.2⟩
      · intro d hd _
        simp only [S_P, mem_filter] at hd
        exact prod_nonneg fun p hp => hh' p (hd.2.2 p hp).1 _
    have hpos_le : ∀ a ∈ Icc 2 M,
        (∑ d ∈ S_ins.filter (fun d => d.factorization q = a),
          ∏ p ∈ d.primeFactors, h p (d.factorization p)) ≤
        h q a * ∑ d ∈ S_P, ∏ p ∈ d.primeFactors, h p (d.factorization p) := by
      intro a ha
      rw [mul_sum]
      refine sum_le_inj (fun d => d / q ^ a) ?_ ?_ ?_ ?_
      · intro d hd _
        simp only [S_ins, S_P, mem_filter, mem_range] at hd ⊢
        rcases hd with ⟨⟨hdN, hd1, hcond⟩, hfq⟩
        have hdvd : q ^ a ∣ d := by rw [← hfq]; exact ordProj_dvd d q
        have hd'mul : q ^ a * (d / q ^ a) = d := mul_div_cancel' hdvd
        have hd'0 : d / q ^ a ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd'mul; omega
        have hd'pos : 1 ≤ d / q ^ a := one_le_iff_ne_zero.mpr hd'0
        have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq_pr.ne_zero
        have hfac_eq : ∀ p : ℕ, d.factorization p = (if p = q then a else 0) + (d / q ^ a).factorization p := by
          intro p
          conv_lhs => rw [← hd'mul]
          rw [Nat.factorization_mul hqa0 hd'0, Finsupp.add_apply, Nat.Prime.factorization_pow hq_pr,
              Finsupp.single_apply]
          by_cases hpq : p = q
          · subst hpq; simp
          · simp [Ne.symm hpq, hpq]
        refine ⟨lt_of_le_of_lt (div_le_self d (q ^ a)) hdN, hd'pos, fun p hp => ?_⟩
        have hp_neq : p ≠ q := by
          intro heq
          have hqfac := hfac_eq q
          simp only [↓reduceIte] at hqfac
          have h0 : (d / q ^ a).factorization q = 0 := by omega
          have hne := Finsupp.mem_support_iff.mp (by rwa [support_factorization])
          rw [heq] at hne
          exact hne h0
        have hp_fac : (d / q ^ a).factorization p = d.factorization p := by
          have := hfac_eq p
          simp only [hp_neq, ↓reduceIte, zero_add] at this
          exact this.symm
        have hp_in_d : p ∈ d.primeFactors := by
          rw [← support_factorization, Finsupp.mem_support_iff, ← hp_fac]
          exact Finsupp.mem_support_iff.mp (by rwa [support_factorization])
        have hc := hcond p hp_in_d
        exact ⟨(mem_insert.mp hc.1).resolve_left hp_neq, by rw [hp_fac]; exact hc.2⟩
      · intro d1 hd1 _ d2 hd2 _ heq
        simp only [S_ins, mem_filter] at hd1 hd2
        have h1 : q ^ a * (d1 / q ^ a) = d1 := by
          rw [← hd1.2]; exact mul_div_cancel' (ordProj_dvd d1 q)
        have h2 : q ^ a * (d2 / q ^ a) = d2 := by
          rw [← hd2.2]; exact mul_div_cancel' (ordProj_dvd d2 q)
        rw [← h1, ← h2, heq]
      · intro d hd
        simp only [S_P, mem_filter] at hd
        exact mul_nonneg (hhq a) (prod_nonneg fun p hp => hh' p (hd.2.2 p hp).1 _)
      · intro d hd _
        simp only [S_ins, mem_filter] at hd
        rcases hd with ⟨⟨_, hd1, _⟩, hfq⟩
        have ha2 : 2 ≤ a := (mem_Icc.mp ha).1
        have hdvd : q ^ a ∣ d := by rw [← hfq]; exact ordProj_dvd d q
        have hd'mul : q ^ a * (d / q ^ a) = d := mul_div_cancel' hdvd
        have hd'0 : d / q ^ a ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hd'mul; omega
        have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq_pr.ne_zero
        have hqm : q ∈ d.primeFactors := by
          rw [← support_factorization, Finsupp.mem_support_iff, hfq]
          omega
        have hfac_eq : ∀ p : ℕ, d.factorization p = (if p = q then a else 0) + (d / q ^ a).factorization p := by
          intro p
          conv_lhs => rw [← hd'mul]
          rw [Nat.factorization_mul hqa0 hd'0, Finsupp.add_apply, Nat.Prime.factorization_pow hq_pr,
              Finsupp.single_apply]
          by_cases hpq : p = q
          · subst hpq; simp
          · simp [Ne.symm hpq, hpq]
        have hpf_eq : d.primeFactors.erase q = (d / q ^ a).primeFactors := by
          ext p
          simp only [mem_erase, ← support_factorization, Finsupp.mem_support_iff]
          by_cases hpq : p = q
          · have hqfac := hfac_eq q
            simp only [↓reduceIte] at hqfac
            have h0 : (d / q ^ a).factorization q = 0 := by omega
            rw [hpq]
            simp [h0]
          · have := hfac_eq p
            simp only [hpq, ↓reduceIte, zero_add] at this
            simp [hpq, this]
        rw [← mul_prod_erase d.primeFactors (fun p => h p (d.factorization p)) hqm,
            hfq, hpf_eq]
        apply le_of_eq
        congr 1
        refine prod_congr rfl fun p hp => ?_
        have hpq : p ≠ q := by
          rw [← hpf_eq] at hp
          exact (mem_erase.mp hp).1
        have := hfac_eq p
        simp only [hpq, ↓reduceIte, zero_add] at this
        rw [this]
    have hsum_Icc_le :
        (∑ a ∈ Icc 2 M,
          ∑ d ∈ S_ins.filter (fun d => d.factorization q = a),
            ∏ p ∈ d.primeFactors, h p (d.factorization p)) ≤
        (∑ a ∈ Icc 2 M, h q a) *
          (∑ d ∈ S_P, ∏ p ∈ d.primeFactors, h p (d.factorization p)) := by
      rw [sum_mul]
      exact sum_le_sum hpos_le
    have hfactor_nn : 0 ≤ 1 + ∑ a ∈ Icc 2 M, h q a := by
      have : 0 ≤ ∑ a ∈ Icc 2 M, h q a := sum_nonneg fun a _ => hhq a
      linarith
    rw [prod_insert hqP]
    calc
      ∑ d ∈ S_ins, ∏ p ∈ d.primeFactors, h p (d.factorization p)
        ≤ (∑ d ∈ S_P, ∏ p ∈ d.primeFactors, h p (d.factorization p)) +
          (∑ a ∈ Icc 2 M, h q a) *
            (∑ d ∈ S_P, ∏ p ∈ d.primeFactors, h p (d.factorization p)) := by linarith [hsplit, hzero_le, hsum_Icc_le]
      _ = (1 + ∑ a ∈ Icc 2 M, h q a) *
          (∑ d ∈ S_P, ∏ p ∈ d.primeFactors, h p (d.factorization p)) := by ring
      _ ≤ (1 + ∑ a ∈ Icc 2 M, h q a) *
          ∏ p ∈ P, (1 + ∑ a ∈ Icc 2 M, h p a) :=
          mul_le_mul_of_nonneg_left (ih hP' hh') hfactor_nn

private lemma sum_general_cardFactors_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (g : ℕ → ℝ) (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg2 : ∀ p ∈ P, g p ≤ 2)
    {R Mval α δ : ℝ} (hR : 0 < R) (hMpos : 0 < Mval) (hδ1 : δ < 1)
    (hpα : ∀ p ∈ P, (p : ℝ) ^ α ≤ exp 1)
    (hqδ : ∀ p ∈ P, R * (p : ℝ) ^ α / (p : ℝ) ≤ δ)
    (hS_le : ∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ) ≤ Mval)
    (N r' : ℕ) (hr' : (r' : ℝ) ≤ R * Mval) :
    (∑ d ∈ (range N).filter (fun d => 1 ≤ d ∧ cardFactors d = r' ∧
        d.primeFactors ⊆ P),
      (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ α / (d : ℝ)) ≤
    exp (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * (Mval ^ r' / (factorial r' : ℝ)) := by
  set D := (range N).filter (fun d => 1 ≤ d ∧ cardFactors d = r' ∧
    d.primeFactors ⊆ P)
  set D2 := (range N).filter (fun d2 => 1 ≤ d2 ∧
    ∀ p ∈ d2.primeFactors, p ∈ P ∧ 2 ≤ d2.factorization p ∧ d2.factorization p ≤ r')
  let sqfPart : ℕ → ℕ := fun d =>
    ∏ p ∈ d.primeFactors.filter (fun p => d.factorization p = 1), p
  let powPart : ℕ → ℕ := fun d =>
    ∏ p ∈ d.primeFactors.filter (fun p => 2 ≤ d.factorization p), p ^ (d.factorization p)
  have hmul_parts : ∀ d : ℕ, 1 ≤ d → sqfPart d * powPart d = d := by
    intro d hd1
    have hd0 : d ≠ 0 := by omega
    have hprod := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod, support_factorization] at hprod
    conv_rhs => rw [← hprod]
    dsimp only [sqfPart, powPart]
    have hpart := prod_filter_mul_prod_filter_not d.primeFactors
      (fun p => d.factorization p = 1) (fun p => p ^ (d.factorization p))
    rw [← hpart]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2, pow_one]
    · refine prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨hp, hge2⟩; exact ⟨hp, by omega⟩
      · rintro ⟨hp, hne1⟩
        have hpos : 1 ≤ d.factorization p :=
          one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [support_factorization]))
        exact ⟨hp, by omega⟩
  have hsqf_pf : ∀ d : ℕ, (sqfPart d).primeFactors =
      d.primeFactors.filter (fun p => d.factorization p = 1) := by
    intro d
    dsimp only [sqfPart]
    exact Nat.primeFactors_prod fun p hp => prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hfinsupp_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (p : ℕ),
      (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := by
    intro s f p
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [sum_insert hat, sum_insert hat, Finsupp.add_apply, ih]
  have hpow_fac : ∀ d p : ℕ, (powPart d).factorization p =
      if p ∈ d.primeFactors ∧ 2 ≤ d.factorization p then d.factorization p else 0 := by
    intro d p
    dsimp only [powPart]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _
      (prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero), hfinsupp_sum]
    have hterm : ∀ q ∈ d.primeFactors.filter (fun q => 2 ≤ d.factorization q),
        (q ^ d.factorization q).factorization p = if q = p then d.factorization q else 0 := by
      intro q hq
      have hq_pr := prime_of_mem_primeFactors (mem_filter.mp hq).1
      rw [Nat.Prime.factorization_pow hq_pr, Finsupp.single_apply]
    rw [sum_congr rfl hterm, sum_ite_eq']
    simp only [mem_filter]
  have hpow_pf : ∀ d : ℕ, (powPart d).primeFactors =
      d.primeFactors.filter (fun p => 2 ≤ d.factorization p) := by
    intro d
    ext p
    rw [← support_factorization, Finsupp.mem_support_iff, hpow_fac, mem_filter]
    split_ifs with h1
    · exact ⟨fun _ => h1, fun _ => by omega⟩
    · exact ⟨fun h0 => absurd rfl h0, fun h2 => absurd h2 h1⟩
  have hsqf_sqfree : ∀ d : ℕ, Squarefree (sqfPart d) := by
    intro d
    dsimp only [sqfPart]
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (prime_of_mem_primeFactors (mem_filter.mp hp).1).squarefree)
    dsimp only [Function.onFun]
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hpq
  have hF_split : ∀ d ∈ D,
      (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ α / (d : ℝ) =
      (∏ p ∈ (sqfPart d).primeFactors, g p * (p : ℝ) ^ α / (p : ℝ)) *
      (∏ p ∈ (powPart d).primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ ((powPart d).factorization p)) := by
    intro d hd
    simp only [D, mem_filter] at hd
    rcases hd with ⟨_, hd1, _, _⟩
    have hd0 : d ≠ 0 := by omega
    have hprod_d : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
      have h := Nat.prod_factorization_pow_eq_self hd0
      rw [Finsupp.prod, support_factorization] at h
      conv_lhs => rw [← h]
      push_cast
      rfl
    have hrpow_d : (d : ℝ) ^ α / (d : ℝ) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) ^ α / (p : ℝ)) ^ (d.factorization p) := by
      rw [hprod_d, finset_prod_rpow _ _ _ (fun p hp => by
        have := (prime_of_mem_primeFactors hp).pos
        positivity), ← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (prime_of_mem_primeFactors hp).pos
      rw [← rpow_natCast (p : ℝ), ← rpow_mul hp_pos.le, mul_comm,
          rpow_mul hp_pos.le, rpow_natCast, rpow_natCast, div_pow]
    rw [mul_div_assoc, hrpow_d, ← prod_mul_distrib]
    have hdisj : Disjoint (sqfPart d).primeFactors (powPart d).primeFactors := by
      rw [hsqf_pf, hpow_pf, disjoint_filter]
      intro p _ h1 h2; omega
    have hunion : d.primeFactors = (sqfPart d).primeFactors ∪ (powPart d).primeFactors := by
      rw [hsqf_pf, hpow_pf]
      ext p
      simp only [mem_union, mem_filter]
      constructor
      · intro hp
        have hpos : 1 ≤ d.factorization p :=
          one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [support_factorization]))
        by_cases h1 : d.factorization p = 1
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hunion, prod_union hdisj]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      rw [hsqf_pf] at hp
      rw [(mem_filter.mp hp).2, pow_one]
      ring
    · refine prod_congr rfl fun p hp => ?_
      rw [hpow_pf] at hp
      have hpf := mem_filter.mp hp
      rw [hpow_fac, ite_true_eq hpf]
  have hfib_le :
      (∑ d ∈ D, (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ α / (d : ℝ)) ≤
      ∑ d2 ∈ D2.filter (fun d2 => cardFactors d2 ≤ r'),
        (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
        ((∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - cardFactors d2) /
          (factorial (r' - cardFactors d2) : ℝ)) := by
    have hmaps : ∀ d ∈ D, powPart d ∈ D2.filter (fun d2 => cardFactors d2 ≤ r') := by
      intro d hd
      simp only [D, D2, mem_filter, mem_range] at hd ⊢
      rcases hd with ⟨hdN, hd1, hcf, hsub⟩
      have hmul := hmul_parts d hd1
      have hsq1 : 1 ≤ sqfPart d := by
        by_contra hlt; have h0 : sqfPart d = 0 := by omega
        rw [h0, zero_mul] at hmul; omega
      have hpow1 : 1 ≤ powPart d := by
        by_contra hlt; have h0 : powPart d = 0 := by omega
        rw [h0, mul_zero] at hmul; omega
      have hcf_add : cardFactors (sqfPart d) +
          cardFactors (powPart d) = r' := by
        rw [← cardFactors_mul (by omega) (by omega), hmul, hcf]
      have hpow_cf_le : cardFactors (powPart d) ≤ r' :=
        Nat.le_of_add_left_le hcf_add.le
      have hpow_le_d : powPart d ≤ d := by
        conv_rhs => rw [← hmul]
        exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq1)
      refine ⟨⟨lt_of_le_of_lt hpow_le_d hdN, hpow1, fun p hp => ?_⟩, hpow_cf_le⟩
      rw [hpow_pf] at hp
      have hpf := mem_filter.mp hp
      have hfeq : (powPart d).factorization p = d.factorization p := by
        rw [hpow_fac, ite_true_eq hpf]
      have hfle : d.factorization p ≤ r' := by
        rw [← hcf, cardFactors_eq_sum_factorization, Finsupp.sum,
            support_factorization]
        exact single_le_sum (fun _ _ => Nat.zero_le _) hpf.1
      exact ⟨hsub hpf.1, by rw [hfeq]; exact hpf.2, by rw [hfeq]; exact hfle⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun d2 hd2 => ?_
    have hterm_eq :
        (∑ d ∈ D.filter (fun d => powPart d = d2),
          (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ α / (d : ℝ)) =
        (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
          ∑ d ∈ D.filter (fun d => powPart d = d2),
            ∏ p ∈ (sqfPart d).primeFactors, g p * (p : ℝ) ^ α / (p : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdD : d ∈ D := (mem_filter.mp hd).1
      have hpd2 : powPart d = d2 := (mem_filter.mp hd).2
      rw [hF_split d hdD, hpd2, mul_comm]
    rw [hterm_eq]
    have hd2_nn : 0 ≤ ∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p) := by
      simp only [D2, mem_filter] at hd2
      refine prod_nonneg fun p hp => ?_
      have hpP : p ∈ P := (hd2.1.2.2 p hp).1
      exact mul_nonneg (hg0 p hpP) (pow_nonneg (by positivity) _)
    refine mul_le_mul_of_nonneg_left ?_ hd2_nn
    have hsqf_inj :
        (∑ d ∈ D.filter (fun d => powPart d = d2),
          ∏ p ∈ (sqfPart d).primeFactors, g p * (p : ℝ) ^ α / (p : ℝ)) ≤
        ∑ d1 ∈ (range N).filter (fun d1 => 1 ≤ d1 ∧ Squarefree d1 ∧
            cardFactors d1 = r' - cardFactors d2 ∧
            d1.primeFactors ⊆ P),
          ∏ p ∈ d1.primeFactors, g p * (p : ℝ) ^ α / (p : ℝ) := by
      refine sum_le_inj sqfPart ?_ ?_ ?_ ?_
      · intro d hd _
        simp only [D, mem_filter, mem_range] at hd ⊢
        rcases hd with ⟨⟨hdN, hd1, hcf, hsub⟩, hpd2⟩
        have hmul := hmul_parts d hd1
        have hsq1 : 1 ≤ sqfPart d := by
          by_contra hlt; have h0 : sqfPart d = 0 := by omega
          rw [h0, zero_mul] at hmul; omega
        have hpow1 : 1 ≤ powPart d := by
          by_contra hlt; have h0 : powPart d = 0 := by omega
          rw [h0, mul_zero] at hmul; omega
        have hsq_le : sqfPart d ≤ d := by
          conv_rhs => rw [← hmul]
          exact Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hpow1)
        have hcf_add : cardFactors (sqfPart d) +
            cardFactors (powPart d) = r' := by
          rw [← cardFactors_mul (by omega) (by omega), hmul, hcf]
        have hcf_sub : cardFactors (sqfPart d) =
            r' - cardFactors d2 :=
          Nat.eq_sub_of_add_eq (by rwa [hpd2] at hcf_add)
        refine ⟨lt_of_le_of_lt hsq_le hdN, hsq1, hsqf_sqfree d, hcf_sub, ?_⟩
        rw [hsqf_pf]
        exact Finset.Subset.trans (filter_subset _ _) hsub
      · intro a ha _ b hb _ heq
        simp only [D, mem_filter] at ha hb
        rw [← hmul_parts a ha.1.2.1, ← hmul_parts b hb.1.2.1, heq, ha.2, hb.2]
      · intro d1 hd1
        simp only [mem_filter] at hd1
        exact prod_nonneg fun p hp =>
          div_nonneg (mul_nonneg (hg0 p (hd1.2.2.2.2 hp)) (by positivity)) (cast_nonneg p)
      · intro _ _ _
        exact le_rfl
    exact le_trans hsqf_inj (sum_squarefree_cardFactors_le P
      (fun p => g p * (p : ℝ) ^ α / (p : ℝ))
      (fun p hp => div_nonneg (mul_nonneg (hg0 p hp) (by positivity)) (cast_nonneg p))
      N (r' - cardFactors d2))
  have hS_nn : 0 ≤ ∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ) :=
    sum_nonneg fun p hp => div_nonneg (mul_nonneg (hg0 p hp) (by positivity)) (cast_nonneg p)
  have hstep2 :
      (∑ d2 ∈ D2.filter (fun d2 => cardFactors d2 ≤ r'),
        (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
        ((∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - cardFactors d2) /
          (factorial (r' - cardFactors d2) : ℝ))) ≤
      (∑ d2 ∈ D2,
        ∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
      (Mval ^ r' / (factorial r' : ℝ)) := by
    rw [sum_mul]
    calc
      (∑ d2 ∈ D2.filter (fun d2 => cardFactors d2 ≤ r'),
        (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
        ((∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - cardFactors d2) /
          (factorial (r' - cardFactors d2) : ℝ)))
        ≤ ∑ d2 ∈ D2.filter (fun d2 => cardFactors d2 ≤ r'),
          (∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
            (Mval ^ r' / (factorial r' : ℝ)) := by
          refine sum_le_sum fun d2 hd2 => ?_
          set j := cardFactors d2
          have hj : j ≤ r' := (mem_filter.mp hd2).2
          have hd2_mem : d2 ∈ D2 := (mem_filter.mp hd2).1
          have hd2_nn : 0 ≤ ∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p) := by
            simp only [D2, mem_filter] at hd2_mem
            exact prod_nonneg fun p hp => mul_nonneg (hg0 p (hd2_mem.2.2 p hp).1) (pow_nonneg (by positivity) _)
          have hM_bound :
              (∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - j) / (factorial (r' - j) : ℝ) ≤
                R ^ j * (Mval ^ r' / (factorial r' : ℝ)) := by
            have h1 : (∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - j) ≤ Mval ^ (r' - j) :=
              pow_le_pow_left₀ hS_nn hS_le _
            have h2 : Mval ^ (r' - j) / (factorial (r' - j) : ℝ) =
                ((factorial r' : ℝ) / (factorial (r' - j) : ℝ) / Mval ^ j) *
                  (Mval ^ r' / (factorial r' : ℝ)) := by
              have hfac1 : (factorial r' : ℝ) ≠ 0 := by positivity
              have hfac2 : (factorial (r' - j) : ℝ) ≠ 0 := by positivity
              have hMj : Mval ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hMpos)
              have hpow : Mval ^ r' = Mval ^ (r' - j) * Mval ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hj]
              rw [hpow]
              field_simp [hfac1, hfac2, hMj]
            have h3 : (factorial r' : ℝ) / (factorial (r' - j) : ℝ) / Mval ^ j ≤ R ^ j := by
              calc
                (factorial r' : ℝ) / (factorial (r' - j) : ℝ) / Mval ^ j
                  ≤ (r' : ℝ) ^ j / Mval ^ j :=
                    div_le_div_of_nonneg_right (factorial_div_le_pow hj) (pow_nonneg hMpos.le j)
                _ = ((r' : ℝ) / Mval) ^ j := (div_pow _ _ _).symm
                _ ≤ R ^ j := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hMpos).mpr hr') j
            calc
              (∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - j) / (factorial (r' - j) : ℝ)
                ≤ Mval ^ (r' - j) / (factorial (r' - j) : ℝ) :=
                  div_le_div_of_nonneg_right h1 (by positivity)
              _ = ((factorial r' : ℝ) / (factorial (r' - j) : ℝ) / Mval ^ j) *
                    (Mval ^ r' / (factorial r' : ℝ)) := h2
              _ ≤ R ^ j * (Mval ^ r' / (factorial r' : ℝ)) :=
                  mul_le_mul_of_nonneg_right h3 (by positivity)
          have hRj :
              (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) * R ^ j =
                ∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p) := by
            have hj_eq : j = ∑ p ∈ d2.primeFactors, d2.factorization p := by
              dsimp only [j]
              rw [cardFactors_eq_sum_factorization, Finsupp.sum,
                  support_factorization]
            rw [hj_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
            refine prod_congr rfl fun p _ => ?_
            rw [mul_div_assoc, mul_pow]
            ring
          calc
            (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
                ((∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ (r' - j) / (factorial (r' - j) : ℝ))
              ≤ (∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
                  (R ^ j * (Mval ^ r' / (factorial r' : ℝ))) :=
                mul_le_mul_of_nonneg_left hM_bound hd2_nn
            _ = ((∏ p ∈ d2.primeFactors, g p * ((p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) * R ^ j) *
                  (Mval ^ r' / (factorial r' : ℝ)) := by ring
            _ = (∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
                  (Mval ^ r' / (factorial r' : ℝ)) := by rw [hRj]
      _ ≤ ∑ d2 ∈ D2,
          (∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
            (Mval ^ r' / (factorial r' : ℝ)) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
          intro d2 hd2 _
          simp only [D2, mem_filter] at hd2
          refine mul_nonneg ?_ (by positivity)
          exact prod_nonneg fun p hp =>
            mul_nonneg (hg0 p (hd2.2.2 p hp).1) (pow_nonneg (by positivity) _)
  have hsf_prod :
      (∑ d2 ∈ D2,
        ∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) ≤
      exp (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) := by
    have h1 := sum_squarefull_le_prod P hP
      (fun p a => g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ a)
      (fun p hp a => mul_nonneg (hg0 p hp) (pow_nonneg (by positivity) a)) N r'
    have h2 :
        (∏ p ∈ P, (1 + ∑ a ∈ Icc 2 r', g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ a)) ≤
        ∏ p ∈ P, exp ((2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
      refine prod_le_prod₀ ?_ ?_
      · intro p hp
        have : 0 ≤ ∑ a ∈ Icc 2 r', g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ a :=
          sum_nonneg fun a _ => mul_nonneg (hg0 p hp) (pow_nonneg (by positivity) a)
        linarith
      · intro p hp
        have hsum_le :
            ∑ a ∈ Icc 2 r', g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ a ≤
              (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [← mul_sum]
          have hq0 : 0 ≤ R * (p : ℝ) ^ α / (p : ℝ) := by positivity
          have hgeom := geom_sum_from_two_le hq0 (hqδ p hp) hδ1 r'
          have hq2 : (R * (p : ℝ) ^ α / (p : ℝ)) ^ 2 ≤
              ((exp 1) ^ 2 * R ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).pos
            have hle : R * (p : ℝ) ^ α / (p : ℝ) ≤ R * exp 1 / (p : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpα p hp) hR.le) hp_pos.le
            have hsq := pow_le_pow_left₀ hq0 hle 2
            calc
              (R * (p : ℝ) ^ α / (p : ℝ)) ^ 2 ≤ (R * exp 1 / (p : ℝ)) ^ 2 := hsq
              _ = ((exp 1) ^ 2 * R ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
          have h1δ : 0 < 1 - δ := by linarith
          calc
            g p * ∑ a ∈ Icc 2 r', (R * (p : ℝ) ^ α / (p : ℝ)) ^ a
              ≤ 2 * ((R * (p : ℝ) ^ α / (p : ℝ)) ^ 2 / (1 - δ)) := by
                have hg_geom := mul_le_mul_of_nonneg_left hgeom (hg0 p hp)
                have h2_geom := mul_le_mul_of_nonneg_right (hg2 p hp) (by positivity : 0 ≤ (R * (p : ℝ) ^ α / (p : ℝ)) ^ 2 / (1 - δ))
                linarith
            _ ≤ 2 * ((((exp 1) ^ 2 * R ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2)) / (1 - δ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq2 h1δ.le) (by norm_num)
            _ = (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by ring
        calc
          1 + ∑ a ∈ Icc 2 r', g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ a
            ≤ 1 + (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by linarith
          _ ≤ exp ((2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ((1 : ℝ) / (p : ℝ) ^ 2)) := by
              have := add_one_le_exp ((2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ((1 : ℝ) / (p : ℝ) ^ 2))
              linarith
    rw [← exp_sum, ← mul_sum] at h2
    have hP_sum : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      set Pmax := P.sup id
      have hsub : P ⊆ Icc 2 Pmax := by
        intro p hp
        exact mem_Icc.mpr ⟨(hP p hp).two_le, le_sup (f := id) hp⟩
      calc
        ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ k ∈ Icc 2 Pmax, (1 : ℝ) / (k : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 := sum_inv_sq_le_one Pmax
    have hCnn : 0 ≤ 2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ) := by
      have : 0 < 1 - δ := by linarith
      positivity
    have h3 : exp ((2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤
        exp (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) := by
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hP_sum hCnn
      linarith
    exact le_trans (le_trans h1 h2) h3
  calc
    ∑ d ∈ D, (∏ p ∈ d.primeFactors, g p) * (d : ℝ) ^ α / (d : ℝ)
      ≤ (∑ d2 ∈ D2, ∏ p ∈ d2.primeFactors, g p * (R * (p : ℝ) ^ α / (p : ℝ)) ^ (d2.factorization p)) *
          (Mval ^ r' / (factorial r' : ℝ)) := le_trans hfib_le hstep2
    _ ≤ exp (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ)) *
          (Mval ^ r' / (factorial r' : ℝ)) :=
        mul_le_mul_of_nonneg_right hsf_prod (by positivity)

private lemma nat_le_pow_cardFactors {d : ℕ} {B : ℝ} (hd1 : 1 ≤ d)
    (hpB : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ B) :
    (d : ℝ) ≤ B ^ (cardFactors d) := by
  have hd0 : d ≠ 0 := by omega
  have hprod := Nat.prod_factorization_pow_eq_self hd0
  rw [Finsupp.prod, support_factorization] at hprod
  have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
    conv_lhs => rw [← hprod]
    push_cast
    rfl
  rw [hcast, cardFactors_eq_sum_factorization, Finsupp.sum,
      support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun p _ => by positivity)
    (fun p hp => pow_le_pow_left₀ (cast_nonneg p) (hpB p hp) _)

private lemma Yl_one_le_Mx_add_Yl_u0
    {x X1 u0 : ℝ} {r l : ℕ} {w : ℕ → ℝ} {S : ℕ → Prop}
    (hx : 3 ≤ x) (hX1_hi : X1 ≤ 3 * x) (hu0 : 2 ≤ u0)
    (hw : ∀ d : ℕ, 0 ≤ w d)
    {dec1 : ∀ d : ℕ, Decidable (1 ≤ d ∧ S d ∧ cardFactors d = r ∧
      (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ 1 ≤ log X1 / log (X1 / (d : ℝ)))}
    {decM : ∀ d : ℕ, Decidable (1 ≤ d ∧ S d ∧ cardFactors d = r ∧
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x))}
    {decU : ∀ d : ℕ, Decidable (1 ≤ d ∧ S d ∧ cardFactors d = r ∧
      (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ log X1 / log (X1 / (d : ℝ)))} :
    let v : ℕ → ℝ := fun d => log X1 / log (X1 / (d : ℝ))
    (∑ d ∈ range (floor X1 + 1),
      @ite _ _ (dec1 d) (w d * (v d) ^ l / (d : ℝ)) 0) ≤
    u0 ^ l * (∑ d ∈ range (floor (x ^ (r : ℝ)) + 1),
      @ite _ _ (decM d) (w d / (d : ℝ)) 0) +
    (∑ d ∈ range (floor X1 + 1),
      @ite _ _ (decU d) (w d * (v d) ^ l / (d : ℝ)) 0) := by
  classical
  intro v
  let Q : ℕ → Prop → Prop := fun d P =>
    1 ≤ d ∧ S d ∧ cardFactors d = r ∧ (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ P
  have hx0 : 0 ≤ x := by linarith
  have hsplit :
      (∑ d ∈ range (floor X1 + 1), @ite _ _ (dec1 d) (w d * (v d) ^ l / (d : ℝ)) 0) ≤
      (∑ d ∈ range (floor X1 + 1), if Q d (1 ≤ v d ∧ v d < u0) then u0 ^ l * (w d / (d : ℝ)) else 0) +
      (∑ d ∈ range (floor X1 + 1), @ite _ _ (decU d) (w d * (v d) ^ l / (d : ℝ)) 0) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    by_cases hbase : 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1
    · by_cases hv1 : 1 ≤ v d
      · by_cases hvu : u0 ≤ v d
        · have hc1 : Q d (1 ≤ v d) := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hv1⟩
          have hcU : Q d (u0 ≤ v d) := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hvu⟩
          have hnc : ¬ Q d (1 ≤ v d ∧ v d < u0) := fun h => not_lt.mpr hvu h.2.2.2.2.2
          rw [ite_true_eq hc1, ite_false_eq hnc, ite_true_eq hcU, zero_add]
        · have hlt : v d < u0 := not_le.mp hvu
          have hc1 : Q d (1 ≤ v d) := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hv1⟩
          have hcM : Q d (1 ≤ v d ∧ v d < u0) := ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2, hv1, hlt⟩
          have hnU : ¬ Q d (u0 ≤ v d) := fun h => hvu h.2.2.2.2
          rw [ite_true_eq hc1, ite_true_eq hcM, ite_false_eq hnU, add_zero]
          have hpow : (v d) ^ l ≤ u0 ^ l := pow_le_pow_left₀ (by linarith) hlt.le l
          have hwd : 0 ≤ w d / (d : ℝ) := div_nonneg (hw d) (cast_nonneg d)
          calc
            w d * (v d) ^ l / (d : ℝ) = (v d) ^ l * (w d / (d : ℝ)) := by ring
            _ ≤ u0 ^ l * (w d / (d : ℝ)) := mul_le_mul_of_nonneg_right hpow hwd
      · have hn1 : ¬ Q d (1 ≤ v d) := fun h => hv1 h.2.2.2.2
        have hnM : ¬ Q d (1 ≤ v d ∧ v d < u0) := fun h => hv1 h.2.2.2.2.1
        have hnU : ¬ Q d (u0 ≤ v d) := fun h => hv1 (by linarith [h.2.2.2.2])
        rw [ite_false_eq hn1, ite_false_eq hnM, ite_false_eq hnU, add_zero]
    · have hn1 : ¬ Q d (1 ≤ v d) := fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hnM : ¬ Q d (1 ≤ v d ∧ v d < u0) := fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hnU : ¬ Q d (u0 ≤ v d) := fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      rw [ite_false_eq hn1, ite_false_eq hnM, ite_false_eq hnU, add_zero]
  have hfirst_le :
      (∑ d ∈ range (floor X1 + 1), if Q d (1 ≤ v d ∧ v d < u0) then u0 ^ l * (w d / (d : ℝ)) else 0) ≤
      u0 ^ l * (∑ d ∈ range (floor (x ^ (r : ℝ)) + 1), @ite _ _ (decM d) (w d / (d : ℝ)) 0) := by
    rw [mul_sum]
    set A := (range (floor X1 + 1)).filter (fun d => Q d (1 ≤ v d ∧ v d < u0))
    set B := (range (floor (x ^ (r : ℝ)) + 1)).filter (fun d =>
      1 ≤ d ∧ S d ∧ cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x))
    have hA_eq :
        (∑ d ∈ range (floor X1 + 1), if Q d (1 ≤ v d ∧ v d < u0) then u0 ^ l * (w d / (d : ℝ)) else 0) =
        ∑ d ∈ A, u0 ^ l * (w d / (d : ℝ)) := by
      rw [← sum_filter]
    have hB_eq :
        (∑ d ∈ range (floor (x ^ (r : ℝ)) + 1),
          u0 ^ l * (@ite _ _ (decM d) (w d / (d : ℝ)) 0)) =
        ∑ d ∈ B, u0 ^ l * (w d / (d : ℝ)) := by
      have hcongr : ∀ d ∈ range (floor (x ^ (r : ℝ)) + 1),
          u0 ^ l * (@ite _ _ (decM d) (w d / (d : ℝ)) 0) =
          if 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
          then u0 ^ l * (w d / (d : ℝ)) else 0 := by
        intro d _
        by_cases h : 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ x)
        · have h1 : @ite _ _ (decM d) (w d / (d : ℝ)) 0 = w d / (d : ℝ) := ite_true_eq h
          rw [h1, ite_true_eq h]
        · have h1 : @ite _ _ (decM d) (w d / (d : ℝ)) 0 = 0 := ite_false_eq h
          rw [h1, ite_false_eq h, mul_zero]
      rw [sum_congr rfl hcongr, ← sum_filter]
    rw [hA_eq, hB_eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro d hd
      simp only [A, B, mem_filter, mem_range] at hd ⊢
      rcases hd with ⟨_, hd1, hSd, hcf, hdP, _, _⟩
      have hp_le_x : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ x := by
        intro p hp
        have hp_dvd : p ∣ d := dvd_of_mem_primeFactors hp
        have hp_le_d : (p : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_dvd (by omega) hp_dvd
        have hp_le_sup : (p : ℝ) ≤ ((d.primeFactors.sup id : ℕ) : ℝ) := by
          exact_mod_cast le_sup (f := id) hp
        have hp_sq : (p : ℝ) ^ 2 ≤ x ^ 2 := by
          calc
            (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) := sq _
            _ ≤ (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) :=
              mul_le_mul hp_le_d hp_le_sup (cast_nonneg p) (cast_nonneg d)
            _ ≤ X1 := hdP
            _ ≤ 3 * x := hX1_hi
            _ ≤ x ^ 2 := by nlinarith
        exact le_of_sq_le_sq hp_sq hx0
      have hd_le_xr : (d : ℝ) ≤ x ^ (r : ℝ) := by
        rw [rpow_natCast, ← hcf]
        exact nat_le_pow_cardFactors hd1 hp_le_x
      have hd_le_fl : d ≤ floor (x ^ (r : ℝ)) :=
        (le_floor_iff (Real.rpow_nonneg hx0 _)).mpr hd_le_xr
      exact ⟨Nat.lt_succ_of_le hd_le_fl, hd1, hSd, hcf, hp_le_x⟩
    · intro d _ _
      exact mul_nonneg (pow_nonneg (by linarith) l) (div_nonneg (hw d) (cast_nonneg d))
  linarith

private lemma v_bounds_of_cond {X1 u : ℝ} {d r : ℕ}
    (hX1 : 1 < X1) (hu : 0 < u) (hd1 : 1 ≤ d) (hr1 : 1 ≤ r)
    (hcf : cardFactors d = r)
    (hdP : (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1)
    (hvu : u ≤ log X1 / log (X1 / (d : ℝ))) :
    log X1 / log (X1 / (d : ℝ)) ≤ (r : ℝ) + 1 ∧
    X1 ^ (1 - 1 / u) ≤ (d : ℝ) ∧
    (∀ p ∈ d.primeFactors, (p : ℝ) ≤ X1 ^ (1 / u)) := by
  have hL1_pos : 0 < log X1 := log_pos hX1
  have hd_gt1 : 1 < d := cardFactors_pos_iff_one_lt.mp (by omega)
  have hpf_ne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd_gt1
  obtain ⟨p0, hp0⟩ := hpf_ne
  have hp0_ge2 : 2 ≤ p0 := (prime_of_mem_primeFactors hp0).two_le
  have hsup_ge2 : (2 : ℝ) ≤ ((d.primeFactors.sup id : ℕ) : ℝ) := by
    exact_mod_cast le_trans hp0_ge2 (le_sup (f := id) hp0)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hX1_div_d_ge2 : 2 ≤ X1 / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc
      2 * (d : ℝ) = (d : ℝ) * 2 := by ring
      _ ≤ (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsup_ge2 hd_pos.le
      _ ≤ X1 := hdP
  have hlog_div_pos : 0 < log (X1 / (d : ℝ)) := log_pos (by linarith)
  have hlog_div_le : log (X1 / (d : ℝ)) ≤ log X1 / u := by
    rw [le_div_iff₀ hu]
    have := (le_div_iff₀ hlog_div_pos).mp hvu
    linarith
  have hX1_div_le_pow : X1 / (d : ℝ) ≤ X1 ^ (1 / u) := by
    rw [rpow_def_of_pos (by linarith : 0 < X1)]
    have hexp := exp_le_exp.mpr hlog_div_le
    rw [exp_log (by linarith : 0 < X1 / (d : ℝ))] at hexp
    convert hexp using 2
    ring
  have hd_ge_pow : X1 ^ (1 - 1 / u) ≤ (d : ℝ) := by
    have hmul : X1 ≤ (d : ℝ) * X1 ^ (1 / u) := by
      have := (div_le_iff₀ hd_pos).mp hX1_div_le_pow
      linarith
    have hsplit : X1 = X1 ^ (1 - 1 / u) * X1 ^ (1 / u) := by
      rw [← rpow_add (by linarith : 0 < X1), sub_add_cancel, rpow_one]
    conv_lhs at hmul => rw [hsplit]
    exact le_of_mul_le_mul_right hmul (rpow_pos_of_pos (by linarith) _)
  have hp_le_div : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ X1 / (d : ℝ) := by
    intro p hp
    rw [le_div_iff₀ hd_pos]
    have hp_le_sup : (p : ℝ) ≤ ((d.primeFactors.sup id : ℕ) : ℝ) := by
      exact_mod_cast le_sup (f := id) hp
    calc
      (p : ℝ) * (d : ℝ) = (d : ℝ) * (p : ℝ) := by ring
      _ ≤ (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hp_le_sup hd_pos.le
      _ ≤ X1 := hdP
  have hp_le_pow : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ X1 ^ (1 / u) := fun p hp =>
    le_trans (hp_le_div p hp) hX1_div_le_pow
  have hd_le_div_pow : (d : ℝ) ≤ (X1 / (d : ℝ)) ^ r := by
    rw [← hcf]
    exact nat_le_pow_cardFactors hd1 hp_le_div
  have hv_le : log X1 / log (X1 / (d : ℝ)) ≤ (r : ℝ) + 1 := by
    have hlog_d_le : log (d : ℝ) ≤ (r : ℝ) * log (X1 / (d : ℝ)) := by
      have h := log_le_log hd_pos hd_le_div_pow
      rwa [log_pow] at h
    have hlog_sub : log (X1 / (d : ℝ)) = log X1 - log (d : ℝ) :=
      log_div (by linarith) (ne_of_gt hd_pos)
    rw [div_le_iff₀ hlog_div_pos]
    linarith
  exact ⟨hv_le, hd_ge_pow, hp_le_pow⟩

private lemma prime_sum_rankin_le {x y α L L2 sb m : ℝ} {nb : ℕ}
    (hnb1 : 1 ≤ nb) (hnbx : (nb : ℝ) ≤ x)
    (hL : L = log x) (hL2 : L2 = log L)
    (hsb : sb = ∑ p ∈ nb.primeFactors.filter (fun p => 2 < p), (1 : ℝ) / (p : ℝ))
    (hm : m = L2 - sb)
    (hL_ge : 10 ≤ L) (hL2_ge : 1 ≤ L2) (hLy : L ≤ y) (hlogy_le : log y ≤ L)
    (hα : α = 1 / log y)
    (P : Finset ℕ) (hP_sub : P ⊆ (primesLE (floor y)).filter (fun p => ¬ p ∣ nb)) :
    (∑ p ∈ P, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) * (p : ℝ) ^ α / (p : ℝ)) ≤
      m + 26 := by
  set Q := (primesLE (floor y)).filter (fun p => ¬ p ∣ nb)
  set g : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
  have hy_ge10 : 10 ≤ y := le_trans hL_ge hLy
  have hy_pos : 0 < y := by linarith
  have hexp1_lt3 : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have hlogy_ge1 : 1 ≤ log y := by
    have h1 : exp 1 ≤ y := by linarith
    have := log_le_log (exp_pos 1) h1
    rwa [log_exp] at this
  have hlogy_pos : 0 < log y := by linarith
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hy_fl_ge2 : 2 ≤ floor y := (le_floor_iff hy_pos.le).mpr (by push_cast; linarith)
  have hg_nn : ∀ p ∈ Q, 0 ≤ g p := by
    intro p hp
    dsimp only [g]
    split_ifs with h2
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
      positivity
    · norm_num
  have hP_le_Q :
      (∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ≤ ∑ p ∈ Q, g p * (p : ℝ) ^ α / (p : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg hP_sub ?_
    intro p hp _
    exact div_nonneg (mul_nonneg (hg_nn p hp) (by positivity)) (cast_nonneg p)
  set Q_odd := Q.filter (fun p => 2 < p)
  set Q_even := Q.filter (fun p => ¬ 2 < p)
  have hQ_split :
      (∑ p ∈ Q, g p * (p : ℝ) ^ α / (p : ℝ)) =
        (∑ p ∈ Q_odd, g p * (p : ℝ) ^ α / (p : ℝ)) +
        (∑ p ∈ Q_even, g p * (p : ℝ) ^ α / (p : ℝ)) :=
    (sum_filter_add_sum_filter_not Q (fun p => 2 < p)
      (fun p => g p * (p : ℝ) ^ α / (p : ℝ))).symm
  have hQ_even_le : ∑ p ∈ Q_even, g p * (p : ℝ) ^ α / (p : ℝ) ≤ 2 := by
    have hsub2 : Q_even ⊆ {2} := by
      intro p hp
      simp only [Q_even, Q, mem_filter] at hp
      have hp2 : 2 ≤ p := (prime_of_mem_primesLE hp.1.1).two_le
      exact mem_singleton.mpr (by omega)
    calc
      ∑ p ∈ Q_even, g p * (p : ℝ) ^ α / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ), g p * (p : ℝ) ^ α / (p : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg hsub2 ?_
          intro p hp _
          simp only [mem_singleton] at hp
          subst hp
          dsimp only [g]
          norm_num
          positivity
      _ = (2 : ℝ) ^ α / 2 := by simp [g]
      _ ≤ 2 := by
          have h2y : (2 : ℝ) ^ α ≤ y ^ α :=
            rpow_le_rpow (by norm_num) (by linarith) hα_pos.le
          have hyα : y ^ α = exp 1 := by
            rw [rpow_def_of_pos hy_pos, hα, mul_one_div_cancel (ne_of_gt hlogy_pos)]
          linarith
  have hQ_odd_decomp :
      (∑ p ∈ Q_odd, g p * (p : ℝ) ^ α / (p : ℝ)) =
        (∑ p ∈ Q_odd, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ Q_odd, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) +
        (∑ p ∈ Q_odd, (((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((p : ℝ) ^ α - 1) / (p : ℝ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp2 : 2 < p := (mem_filter.mp hp).2
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2ne : (p : ℝ) - 2 ≠ 0 := by linarith
    dsimp only [g]
    simp only [hp2, ↓reduceIte]
    field_simp [hp0, hp2ne]
    ring
  have hpart_a : ∑ p ∈ Q_odd, (1 : ℝ) / (p : ℝ) ≤ m + 5 := by
    set R_all := (primesLE (floor y)).filter (fun p => 2 < p)
    set R_div := R_all.filter (fun p => p ∣ nb)
    set R_ndiv := R_all.filter (fun p => ¬ p ∣ nb)
    have hQ_odd_eq : Q_odd = R_ndiv := by
      ext p
      simp only [Q_odd, Q, R_ndiv, R_all, mem_filter]
      tauto
    have hR_split :
        (∑ p ∈ R_div, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ R_ndiv, (1 : ℝ) / (p : ℝ)) =
          ∑ p ∈ R_all, (1 : ℝ) / (p : ℝ) :=
      sum_filter_add_sum_filter_not R_all (fun p => p ∣ nb) (fun p => (1 : ℝ) / (p : ℝ))
    have hR_all_le : ∑ p ∈ R_all, (1 : ℝ) / (p : ℝ) ≤ L2 + 4 := by
      have h1 : ∑ p ∈ R_all, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ primesLE (floor y), (1 : ℝ) / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      have h2 := mertens_second_upper (floor y) hy_fl_ge2
      have hfl_pos : (0 : ℝ) < (floor y : ℝ) := by exact_mod_cast (show 0 < floor y by omega)
      have hfl_gt1 : (1 : ℝ) < (floor y : ℝ) := by exact_mod_cast (show 1 < floor y by omega)
      have hlog_fl_pos : 0 < log (floor y : ℝ) := log_pos hfl_gt1
      have hlog_fl_le : log (floor y : ℝ) ≤ log y :=
        log_le_log hfl_pos (floor_le hy_pos.le)
      have hloglog : log (log (floor y : ℝ)) ≤ L2 := by
        rw [hL2]
        exact log_le_log hlog_fl_pos (le_trans hlog_fl_le hlogy_le)
      linarith
    have hsb_diff : sb - ∑ p ∈ R_div, (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have hsub_div : R_div ⊆ nb.primeFactors.filter (fun p => 2 < p) := by
        intro p hp
        simp only [R_div, R_all, mem_filter] at hp
        refine mem_filter.mpr ⟨?_, hp.1.2⟩
        exact mem_primeFactors.mpr ⟨prime_of_mem_primesLE hp.1.1, hp.2, by omega⟩
      have hsdiff :
          sb - ∑ p ∈ R_div, (1 : ℝ) / (p : ℝ) =
            ∑ p ∈ (nb.primeFactors.filter (fun p => 2 < p)) \ R_div, (1 : ℝ) / (p : ℝ) := by
        rw [hsb, ← sum_sdiff hsub_div]
        ring
      rw [hsdiff]
      have hsub_tail : (nb.primeFactors.filter (fun p => 2 < p)) \ R_div ⊆
          nb.primeFactors.filter (fun p : ℕ => L < (p : ℝ)) := by
        intro p hp
        simp only [mem_sdiff, R_div, R_all, mem_filter, mem_primesLE] at hp ⊢
        refine ⟨hp.1.1, ?_⟩
        have hp_pr : Nat.Prime p := prime_of_mem_primeFactors hp.1.1
        have hp_dvd : p ∣ nb := dvd_of_mem_primeFactors hp.1.1
        have hgt_fl : floor y < p := by
          by_contra hle
          have hle' : p ≤ floor y := not_lt.mp hle
          exact hp.2 ⟨⟨⟨hle', hp_pr⟩, hp.1.2⟩, hp_dvd⟩
        have hpy : y < (p : ℝ) := (floor_lt hy_pos.le).mp hgt_fl
        linarith
      have htail1 :
          (∑ p ∈ (nb.primeFactors.filter (fun p => 2 < p)) \ R_div, (1 : ℝ) / (p : ℝ)) ≤
            ∑ p ∈ nb.primeFactors.filter (fun p : ℕ => L < (p : ℝ)), (1 : ℝ) / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub_tail (fun _ _ _ => by positivity)
      have htail2 := primeFactors_tail_sum_le hnb1 hnbx (show 2 ≤ L by linarith)
      rw [← hL, ← hL2] at htail2
      have hdiv_le1 : L / (L * L2) ≤ 1 := by
        have hLpos : 0 < L := by linarith
        have hL2pos : 0 < L2 := by linarith
        rw [div_le_iff₀ (mul_pos hLpos hL2pos)]
        nlinarith
      linarith
    rw [hQ_odd_eq, hm]
    linarith
  have hpart_b : ∑ p ∈ Q_odd, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 1 := by
    have hsub : Q_odd ⊆ Icc 3 (floor y) := by
      intro p hp
      simp only [Q_odd, Q, mem_filter] at hp
      exact mem_Icc.mpr ⟨by omega, le_of_mem_primesLE hp.1.1⟩
    calc
      ∑ p ∈ Q_odd, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
        ≤ ∑ k ∈ Icc 3 (floor y), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) := by
          refine sum_le_sum_of_subset_of_nonneg hsub ?_
          intro k hk _
          have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          have : (0 : ℝ) < (k : ℝ) - 2 := by linarith
          positivity
      _ ≤ 1 := sum_inv_mul_sub_two_le_one (floor y)
  have hpart_c :
      ∑ p ∈ Q_odd, (((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((p : ℝ) ^ α - 1) / (p : ℝ) ≤ 18 := by
    have hterm_le : ∀ p ∈ Q_odd,
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((p : ℝ) ^ α - 1) / (p : ℝ) ≤
          (2 * exp 1 * α) * (log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      simp only [Q_odd, Q, mem_filter] at hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp_le_y : (p : ℝ) ≤ y := le_trans (by exact_mod_cast le_of_mem_primesLE hp.1.1) (floor_le hy_pos.le)
      have hrho_le2 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hlogp_nn : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
      have hαlogp_le1 : α * log (p : ℝ) ≤ 1 := by
        rw [hα]
        have := log_le_log hp_pos hp_le_y
        rw [one_div_mul_eq_div, div_le_one hlogy_pos]
        exact this
      have hpα_sub : (p : ℝ) ^ α - 1 ≤ exp 1 * (α * log (p : ℝ)) := by
        rw [rpow_def_of_pos hp_pos, mul_comm (log (p : ℝ)) α]
        exact exp_sub_one_le_exp_one_mul (mul_nonneg hα_pos.le hlogp_nn) hαlogp_le1
      have hpα_nn : 0 ≤ (p : ℝ) ^ α - 1 := by
        rw [rpow_def_of_pos hp_pos]
        have := one_le_exp (mul_nonneg hlogp_nn hα_pos.le)
        linarith
      have hrho_nn : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        have : 0 < (p : ℝ) - 2 := by linarith
        have : 0 ≤ (p : ℝ) - 1 := by linarith
        positivity
      have hnum : (((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((p : ℝ) ^ α - 1) ≤
          2 * (exp 1 * (α * log (p : ℝ))) :=
        mul_le_mul hrho_le2 hpα_sub hpα_nn (by norm_num)
      calc
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((p : ℝ) ^ α - 1) / (p : ℝ)
          ≤ (2 * (exp 1 * (α * log (p : ℝ)))) / (p : ℝ) :=
            div_le_div_of_nonneg_right hnum hp_pos.le
        _ = (2 * exp 1 * α) * (log (p : ℝ) / (p : ℝ)) := by ring
    have hsub_primes : Q_odd ⊆ primesLE (floor y) := by
      intro p hp
      simp only [Q_odd, Q, mem_filter] at hp
      exact hp.1.1
    have hlog4_le2 : log 4 ≤ 2 := by
      have h1 : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
      have h4 : (4 : ℝ) ≤ exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
        nlinarith
      have := log_le_log (by norm_num) h4
      rwa [log_exp] at this
    calc
      ∑ p ∈ Q_odd, (((p : ℝ) - 1) / ((p : ℝ) - 2)) * ((p : ℝ) ^ α - 1) / (p : ℝ)
        ≤ ∑ p ∈ Q_odd, (2 * exp 1 * α) * (log (p : ℝ) / (p : ℝ)) :=
          sum_le_sum hterm_le
      _ = (2 * exp 1 * α) * ∑ p ∈ Q_odd, log (p : ℝ) / (p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ (2 * exp 1 * α) * ∑ p ∈ primesLE (floor y), log (p : ℝ) / (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_le_sum_of_subset_of_nonneg hsub_primes ?_
          intro p hp _
          exact div_nonneg (log_nonneg (by exact_mod_cast (prime_of_mem_primesLE hp).one_le))
            (cast_nonneg p)
      _ ≤ (2 * exp 1 * α) * (log (floor y : ℝ) + log 4) :=
          mul_le_mul_of_nonneg_left (mertens_first_upper (floor y) (by omega)) (by positivity)
      _ ≤ (2 * exp 1 * α) * (log y + 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hfl_pos : (0 : ℝ) < (floor y : ℝ) := by exact_mod_cast (show 0 < floor y by omega)
          have := log_le_log hfl_pos (floor_le hy_pos.le)
          linarith
      _ = 2 * exp 1 * (1 + 2 / log y) := by
          rw [hα]
          field_simp [ne_of_gt hlogy_pos]
      _ ≤ 2 * 3 * (1 + 2 / 1) := by
          have hdiv : 2 / log y ≤ 2 / 1 := by
            rw [div_le_div_iff₀ hlogy_pos (by norm_num)]
            linarith
          have : 0 ≤ 1 + 2 / log y := by positivity
          nlinarith [exp_pos 1]
      _ = 18 := by norm_num
  linarith [hP_le_Q, hQ_split, hQ_even_le, hQ_odd_decomp, hpart_a, hpart_b, hpart_c]

private lemma shell_to_Yl
    {X1 u0 B T : ℝ} {r l : ℕ} {w : ℕ → ℝ} {S : ℕ → Prop}
    (hX1 : 1 < X1) (hu0 : 2 ≤ u0) (hl : l = 1 ∨ l = 2)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hw : ∀ d, 0 ≤ w d)
    {dec : ∀ d : ℕ, Decidable (1 ≤ d ∧ S d ∧ cardFactors d = r ∧
      (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ log X1 / log (X1 / (d : ℝ)))}
    (hshell : 1 ≤ r → ∀ u : ℝ, 2 ≤ u → u ≤ (r : ℝ) + 1 →
      (∑ d ∈ (range (floor X1 + 1)).filter (fun d =>
          1 ≤ d ∧ cardFactors d = r ∧
          (∀ p ∈ d.primeFactors, (p : ℝ) ≤ X1 ^ (1 / u))),
        w d * (d : ℝ) ^ (u / log X1) / (d : ℝ)) ≤ B * T) :
    let v : ℕ → ℝ := fun d => log X1 / log (X1 / (d : ℝ))
    (∑ d ∈ range (floor X1 + 1),
      @ite _ _ (dec d) (w d * (v d) ^ l / (d : ℝ)) 0) ≤
    (22 * exp 1 * B) * u0 ^ l * exp (-u0) * T := by
  classical
  intro v
  have hX1_pos : 0 < X1 := by linarith
  have hL1_pos : 0 < log X1 := log_pos hX1
  have hsum_congr :
      (∑ d ∈ range (floor X1 + 1),
        @ite _ _ (dec d) (w d * (v d) ^ l / (d : ℝ)) 0) =
      ∑ d ∈ range (floor X1 + 1),
        if 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
            (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ v d
        then w d * (v d) ^ l / (d : ℝ) else 0 := by
    refine sum_congr rfl fun d _ => ?_
    by_cases h : 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ v d
    · have h1 : @ite _ _ (dec d) (w d * (v d) ^ l / (d : ℝ)) 0 = w d * (v d) ^ l / (d : ℝ) := ite_true_eq h
      exact h1.trans (ite_true_eq h).symm
    · have h1 : @ite _ _ (dec d) (w d * (v d) ^ l / (d : ℝ)) 0 = 0 := ite_false_eq h
      exact h1.trans (ite_false_eq h).symm
  rw [hsum_congr]
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · have hzero :
        (∑ d ∈ range (floor X1 + 1),
          if 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ v d
          then w d * (v d) ^ l / (d : ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro d _
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨hd1, _, hcf, _, hvu⟩
        have hd_eq1 : d = 1 := by
          have := cardFactors_eq_zero_iff_eq_zero_or_one.mp
            (by omega : cardFactors d = 0)
          omega
        have hv1 : v d = 1 := by
          dsimp only [v]
          rw [hd_eq1]
          simp only [Nat.cast_one, div_one]
          exact div_self (ne_of_gt hL1_pos)
        linarith
      · rfl
    rw [hzero]
    have : 0 ≤ u0 ^ l := pow_nonneg (by linarith) l
    positivity
  · set A_all := (range (floor X1 + 1)).filter (fun d =>
      1 ≤ d ∧ S d ∧ cardFactors d = r ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ v d)
    have hYl_eq :
        (∑ d ∈ range (floor X1 + 1),
          if 1 ≤ d ∧ S d ∧ cardFactors d = r ∧
              (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ u0 ≤ v d
          then w d * (v d) ^ l / (d : ℝ) else 0) =
        ∑ d ∈ A_all, w d * (v d) ^ l / (d : ℝ) := (sum_filter _ _).symm
    rw [hYl_eq]
    have hmaps : ∀ d ∈ A_all, floor (v d - u0) ∈ range (r + 1) := by
      intro d hd
      simp only [A_all, mem_filter] at hd
      rcases hd with ⟨_, hd1, _, hcf, hdP, hvu⟩
      have hvb := (v_bounds_of_cond hX1 (by linarith) hd1 hr1 hcf hdP hvu).1
      have hlt : v d - u0 < (r + 1 : ℕ) := by push_cast; linarith
      exact mem_range.mpr ((floor_lt (by linarith)).mpr hlt)
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfib_bound : ∀ k ∈ range (r + 1),
        (∑ d ∈ A_all.filter (fun d => floor (v d - u0) = k),
          w d * (v d) ^ l / (d : ℝ)) ≤
        (exp 1 * B * u0 ^ l * exp (-u0) * T) *
          (((k : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ k) := by
      intro k _
      set Fk := A_all.filter (fun d => floor (v d - u0) = k)
      by_cases hne : Fk.Nonempty
      · obtain ⟨d_wit, hd_wit⟩ := hne
        simp only [Fk, A_all, mem_filter] at hd_wit
        set uk : ℝ := u0 + (k : ℝ)
        have huk_ge2 : 2 ≤ uk := by dsimp only [uk]; linarith [cast_nonneg (α := ℝ) k]
        have huk_le : uk ≤ (r : ℝ) + 1 := by
          have hle1 : (k : ℝ) ≤ v d_wit - u0 := by
            rw [← hd_wit.2]
            exact floor_le (by linarith [hd_wit.1.2.2.2.2.2])
          have hvb := (v_bounds_of_cond hX1 (by linarith) hd_wit.1.2.1 hr1
            hd_wit.1.2.2.2.1 hd_wit.1.2.2.2.2.1 hd_wit.1.2.2.2.2.2).1
          dsimp only [uk]
          linarith
        have huk_pos : 0 < uk := by linarith
        set αk : ℝ := uk / log X1
        have hαk_pos : 0 < αk := div_pos huk_pos hL1_pos
        have hterm_le : ∀ d ∈ Fk,
            w d * (v d) ^ l / (d : ℝ) ≤
              ((uk + 1) ^ l * exp 1 * exp (-uk)) * (w d * (d : ℝ) ^ αk / (d : ℝ)) := by
          intro d hd
          simp only [Fk, A_all, mem_filter] at hd
          rcases hd with ⟨⟨_, hd1, _, hcf, hdP, hvu0⟩, hflk⟩
          have hvk_ge : uk ≤ v d := by
            have hle : (k : ℝ) ≤ v d - u0 := by
              rw [← hflk]
              exact floor_le (by linarith)
            dsimp only [uk]; linarith
          have hvk_lt : v d < uk + 1 := by
            have hlt : v d - u0 < (k : ℝ) + 1 := by
              rw [← hflk]
              exact Nat.lt_floor_add_one (v d - u0)
            dsimp only [uk]; linarith
          have hpow_v : (v d) ^ l ≤ (uk + 1) ^ l :=
            pow_le_pow_left₀ (by linarith) hvk_lt.le l
          have hd_ge := (v_bounds_of_cond hX1 huk_pos hd1 hr1 hcf hdP hvk_ge).2.1
          have hd_rpow : exp (uk - 1) ≤ (d : ℝ) ^ αk := by
            have h1 : (X1 ^ (1 - 1 / uk)) ^ αk ≤ (d : ℝ) ^ αk :=
              rpow_le_rpow (Real.rpow_nonneg hX1_pos.le _) hd_ge hαk_pos.le
            have h2 : (X1 ^ (1 - 1 / uk)) ^ αk = exp (uk - 1) := by
              rw [← rpow_mul hX1_pos.le, rpow_def_of_pos hX1_pos]
              congr 1
              dsimp only [αk]
              field_simp [ne_of_gt hL1_pos, ne_of_gt huk_pos]
            rwa [h2] at h1
          have h1_le : 1 ≤ exp 1 * exp (-uk) * (d : ℝ) ^ αk := by
            have hexp_eq : exp 1 * exp (-uk) = (exp (uk - 1))⁻¹ := by
              rw [← exp_neg, ← exp_add]
              congr 1; ring
            rw [hexp_eq]
            have := mul_le_mul_of_nonneg_left hd_rpow (inv_nonneg.mpr (exp_pos (uk - 1)).le)
            rwa [inv_mul_cancel₀ (ne_of_gt (exp_pos (uk - 1)))] at this
          have hwd_nn : 0 ≤ w d / (d : ℝ) := div_nonneg (hw d) (cast_nonneg d)
          have hstep1 : (v d) ^ l ≤ (uk + 1) ^ l * (exp 1 * exp (-uk) * (d : ℝ) ^ αk) := by
            calc
              (v d) ^ l ≤ (uk + 1) ^ l := hpow_v
              _ = (uk + 1) ^ l * 1 := (mul_one _).symm
              _ ≤ (uk + 1) ^ l * (exp 1 * exp (-uk) * (d : ℝ) ^ αk) :=
                  mul_le_mul_of_nonneg_left h1_le (pow_nonneg (by linarith) l)
          calc
            w d * (v d) ^ l / (d : ℝ) = (v d) ^ l * (w d / (d : ℝ)) := by ring
            _ ≤ ((uk + 1) ^ l * (exp 1 * exp (-uk) * (d : ℝ) ^ αk)) * (w d / (d : ℝ)) :=
                mul_le_mul_of_nonneg_right hstep1 hwd_nn
            _ = ((uk + 1) ^ l * exp 1 * exp (-uk)) * (w d * (d : ℝ) ^ αk / (d : ℝ)) := by ring
        have hFk_sub : Fk ⊆ (range (floor X1 + 1)).filter (fun d =>
            1 ≤ d ∧ cardFactors d = r ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ X1 ^ (1 / uk))) := by
          intro d hd
          simp only [Fk, A_all, mem_filter] at hd ⊢
          rcases hd with ⟨⟨hrng, hd1, _, hcf, hdP, hvu0⟩, hflk⟩
          have hvk_ge : uk ≤ v d := by
            have hle : (k : ℝ) ≤ v d - u0 := by rw [← hflk]; exact floor_le (by linarith)
            dsimp only [uk]; linarith
          exact ⟨hrng, hd1, hcf, (v_bounds_of_cond hX1 huk_pos hd1 hr1 hcf hdP hvk_ge).2.2⟩
        have hsum_Fk :
            (∑ d ∈ Fk, w d * (v d) ^ l / (d : ℝ)) ≤
              ((uk + 1) ^ l * exp 1 * exp (-uk)) * (B * T) := by
          calc
            ∑ d ∈ Fk, w d * (v d) ^ l / (d : ℝ)
              ≤ ∑ d ∈ Fk, ((uk + 1) ^ l * exp 1 * exp (-uk)) * (w d * (d : ℝ) ^ αk / (d : ℝ)) :=
                sum_le_sum hterm_le
            _ = ((uk + 1) ^ l * exp 1 * exp (-uk)) * ∑ d ∈ Fk, w d * (d : ℝ) ^ αk / (d : ℝ) :=
                (mul_sum _ _ _).symm
            _ ≤ ((uk + 1) ^ l * exp 1 * exp (-uk)) *
                  (∑ d ∈ (range (floor X1 + 1)).filter (fun d =>
                    1 ≤ d ∧ cardFactors d = r ∧
                    (∀ p ∈ d.primeFactors, (p : ℝ) ≤ X1 ^ (1 / uk))),
                  w d * (d : ℝ) ^ αk / (d : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact sum_le_sum_of_subset_of_nonneg hFk_sub
                  (fun d _ _ => div_nonneg (mul_nonneg (hw d) (by positivity)) (cast_nonneg d))
            _ ≤ ((uk + 1) ^ l * exp 1 * exp (-uk)) * (B * T) :=
                mul_le_mul_of_nonneg_left (hshell hr1 uk huk_ge2 huk_le) (by positivity)
        have huk_pow : (uk + 1) ^ l ≤ u0 ^ l * ((k : ℝ) + 2) ^ 2 := by
          have hlin : uk + 1 ≤ u0 * ((k : ℝ) + 2) := by
            dsimp only [uk]
            nlinarith [cast_nonneg (α := ℝ) k]
          rcases hl with rfl | rfl
          · have : u0 * ((k : ℝ) + 2) ≤ u0 * ((k : ℝ) + 2) ^ 2 := by
              nlinarith [cast_nonneg (α := ℝ) k]
            simpa [pow_one] using le_trans hlin this
          · have hsq := pow_le_pow_left₀ (by linarith) hlin 2
            calc
              (uk + 1) ^ 2 ≤ (u0 * ((k : ℝ) + 2)) ^ 2 := hsq
              _ = u0 ^ 2 * ((k : ℝ) + 2) ^ 2 := by ring
        have hexp_uk : exp (-uk) ≤ exp (-u0) * (1 / 2 : ℝ) ^ k := by
          have h1 : exp (-uk) = exp (-u0) * (exp (-1)) ^ k := by
            rw [← exp_nat_mul, ← exp_add]
            congr 1; dsimp only [uk]; ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          have he_inv : exp (-1) ≤ 1 / 2 := by
            rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
            linarith [exp_one_gt_d9]
          exact pow_le_pow_left₀ (exp_pos _).le he_inv k
        have hcomb :
            (uk + 1) ^ l * exp 1 * exp (-uk) ≤
              (u0 ^ l * ((k : ℝ) + 2) ^ 2) * exp 1 * (exp (-u0) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_right huk_pow (exp_pos 1).le) hexp_uk
            (exp_pos _).le (by positivity)
        calc
          ∑ d ∈ Fk, w d * (v d) ^ l / (d : ℝ)
            ≤ ((uk + 1) ^ l * exp 1 * exp (-uk)) * (B * T) := hsum_Fk
          _ ≤ ((u0 ^ l * ((k : ℝ) + 2) ^ 2) * exp 1 * (exp (-u0) * (1 / 2 : ℝ) ^ k)) *
                (B * T) :=
              mul_le_mul_of_nonneg_right hcomb (mul_nonneg hB hT)
          _ = (exp 1 * B * u0 ^ l * exp (-u0) * T) *
                (((k : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ k) := by ring
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
        have : 0 ≤ u0 ^ l := pow_nonneg (by linarith) l
        positivity
    calc
      ∑ k ∈ range (r + 1),
          ∑ d ∈ A_all.filter (fun d => floor (v d - u0) = k), w d * (v d) ^ l / (d : ℝ)
        ≤ ∑ k ∈ range (r + 1),
            (exp 1 * B * u0 ^ l * exp (-u0) * T) *
              (((k : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ k) := sum_le_sum hfib_bound
      _ = (exp 1 * B * u0 ^ l * exp (-u0) * T) *
            ∑ k ∈ range (r + 1), ((k : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ k :=
          (mul_sum _ _ _).symm
      _ ≤ (exp 1 * B * u0 ^ l * exp (-u0) * T) * 22 :=
          mul_le_mul_of_nonneg_left (sum_pow_half_bound (r + 1)) (by
            have : 0 ≤ u0 ^ l := pow_nonneg (by linarith) l
            positivity)
      _ = (22 * exp 1 * B) * u0 ^ l * exp (-u0) * T := by ring

private lemma rpow_y_props
    {R qR θ δ C_α ε_R L L2 X1 L1 u : ℝ}
    (hR : 0 < R) (hqR : 0 < qR) (hθ_def : θ = R / qR) (hθ_pos : 0 < θ)
    (hδ_def : δ = max (1 / 2) ((1 + θ) / 2))
    (hCα_def : C_α = max 1 (log (max 1 (2 * exp 1 * R))))
    (hε_def : ε_R = log ((1 + θ) / (2 * θ))) (hε_pos : 0 < ε_R)
    (hL_ge100 : 100 ≤ L) (hL_a : (32 * (R + 2)) ^ 2 ≤ L)
    (hL_b : (8 * (R + 2) * C_α / ε_R) ^ 2 ≤ L)
    (hL2_def : L2 = log L) (hL2_le_rpow : L2 ≤ 4 * L ^ (1 / 4 : ℝ))
    (hX1 : 1 < X1) (hL1_def : L1 = log X1) (hL1_ge : L / 2 ≤ L1) (hL1_le : L1 ≤ 2 * L)
    (hu2 : 2 ≤ u) (hu_bound : u ≤ (R + 2) * L2) :
    let y := X1 ^ (1 / u)
    let α := u / L1
    L ≤ y ∧ log y ≤ L ∧ α = 1 / log y ∧
    (∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ y → (p : ℝ) ^ α ≤ exp 1) ∧
    (∀ p : ℕ, qR ≤ (p : ℝ) → (p : ℝ) ≤ y → R * (p : ℝ) ^ α / (p : ℝ) ≤ δ) := by
  intro y α
  have hL_pos : 0 < L := by linarith
  have hL2_pos : 0 < L2 := by
    rw [hL2_def]
    exact log_pos (by linarith)
  have hX1_pos : 0 < X1 := by linarith
  have hL1_pos : 0 < L1 := by linarith
  have hu_pos : 0 < u := by linarith
  have hlogy_eq : log y = L1 / u := by
    dsimp only [y]
    rw [log_rpow hX1_pos, ← hL1_def]
    ring
  have hsqL : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← rpow_add hL_pos]; norm_num
  have hLhalf_sq : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
    rw [sq, hsqL]
  have hLhalf_ge : 32 * (R + 2) ≤ L ^ (1 / 2 : ℝ) :=
    le_of_sq_le_sq (by rw [hLhalf_sq]; exact hL_a) (Real.rpow_nonneg hL_pos.le _)
  have hL2_sq : L2 ^ 2 ≤ 16 * L ^ (1 / 2 : ℝ) := by
    have h1 : L2 ^ 2 ≤ (4 * L ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hL2_pos.le hL2_le_rpow 2
    have h2 : (L ^ (1 / 4 : ℝ)) ^ 2 = L ^ (1 / 2 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hL_pos.le]; norm_num
    calc
      L2 ^ 2 ≤ (4 * L ^ (1 / 4 : ℝ)) ^ 2 := h1
      _ = 16 * (L ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * L ^ (1 / 2 : ℝ) := by rw [h2]
  have hL2_le_logy : L2 ≤ log y := by
    rw [hlogy_eq, le_div_iff₀ hu_pos]
    have hprod : 2 * (R + 2) * L2 ^ 2 ≤ L := by
      calc
        2 * (R + 2) * L2 ^ 2 ≤ 2 * (R + 2) * (16 * L ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL2_sq (by positivity)
        _ = (32 * (R + 2)) * L ^ (1 / 2 : ℝ) := by ring
        _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hLhalf_ge (Real.rpow_nonneg hL_pos.le _)
        _ = L := hsqL
    have h1 : L2 * u ≤ (R + 2) * L2 ^ 2 := by nlinarith
    linarith
  have hLy : L ≤ y := by
    have h1 := exp_le_exp.mpr hL2_le_logy
    rw [hL2_def, exp_log hL_pos, exp_log (rpow_pos_of_pos hX1_pos _)] at h1
    exact h1
  have hlogy_le : log y ≤ L := by
    rw [hlogy_eq, div_le_iff₀ hu_pos]
    have hmul : 2 * L ≤ L * u := by
      rw [mul_comm L u]
      exact mul_le_mul_of_nonneg_right hu2 hL_pos.le
    exact le_trans hL1_le hmul
  have hα_eq : α = 1 / log y := by
    rw [hlogy_eq]
    dsimp only [α]
    field_simp [ne_of_gt hL1_pos, ne_of_gt hu_pos]
  have hpα : ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ y → (p : ℝ) ^ α ≤ exp 1 := by
    intro p hp1 hpy
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hy_pos : 0 < y := rpow_pos_of_pos hX1_pos _
    have h1 : (p : ℝ) ^ α ≤ y ^ α := rpow_le_rpow hp_pos.le hpy (by dsimp only [α]; positivity)
    have h2 : y ^ α = exp 1 := by
      rw [rpow_def_of_pos hy_pos, hα_eq, mul_one_div_cancel (by linarith)]
    linarith
  have hqδ : ∀ p : ℕ, qR ≤ (p : ℝ) → (p : ℝ) ≤ y → R * (p : ℝ) ^ α / (p : ℝ) ≤ δ := by
    intro p hp_lo hp_hi
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hqR hp_lo
    have hp1 : 1 ≤ p := by
      by_contra hlt
      have hp0 : p = 0 := by omega
      rw [hp0, Nat.cast_zero] at hp_pos
      linarith
    by_cases hbig : 2 * exp 1 * R ≤ (p : ℝ)
    · have h1 := hpα p hp1 hp_hi
      have h2 : R * (p : ℝ) ^ α / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hp_pos]
        nlinarith [mul_le_mul_of_nonneg_left h1 hR.le]
      rw [hδ_def]
      exact le_trans h2 (le_max_left _ _)
    · have hlt_big : (p : ℝ) < 2 * exp 1 * R := not_le.mp hbig
      have hCα_ge1 : 1 ≤ C_α := by rw [hCα_def]; exact le_max_left _ _
      have hlogp_le : log (p : ℝ) ≤ C_α := by
        rw [hCα_def]
        exact le_trans (log_le_log hp_pos (le_trans hlt_big.le (le_max_right _ _))) (le_max_right _ _)
      have hLhalf_ge_b : 8 * (R + 2) * C_α / ε_R ≤ L ^ (1 / 2 : ℝ) :=
        le_of_sq_le_sq (by rw [hLhalf_sq]; exact hL_b) (Real.rpow_nonneg hL_pos.le _)
      have hαC : α * C_α ≤ ε_R := by
        have h14_le_12 : L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hL2_le_half : L2 ≤ 4 * L ^ (1 / 2 : ℝ) := by linarith
        have hα_le : α ≤ 8 * (R + 2) / L ^ (1 / 2 : ℝ) := by
          dsimp only [α]
          rw [div_le_div_iff₀ hL1_pos (rpow_pos_of_pos hL_pos _)]
          calc
            u * L ^ (1 / 2 : ℝ) ≤ ((R + 2) * L2) * L ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hu_bound (Real.rpow_nonneg hL_pos.le _)
            _ ≤ ((R + 2) * (4 * L ^ (1 / 2 : ℝ))) * L ^ (1 / 2 : ℝ) := by
              have := mul_le_mul_of_nonneg_left hL2_le_half (by positivity : 0 ≤ R + 2)
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL_pos.le _)
            _ = 4 * (R + 2) * (L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
            _ = 4 * (R + 2) * L := by rw [hsqL]
            _ ≤ 8 * (R + 2) * L1 := by
              have h2L1 : L ≤ 2 * L1 := by linarith
              have := mul_le_mul_of_nonneg_left h2L1 (show 0 ≤ 4 * (R + 2) by positivity)
              linarith
        calc
          α * C_α ≤ (8 * (R + 2) / L ^ (1 / 2 : ℝ)) * C_α :=
            mul_le_mul_of_nonneg_right hα_le (by linarith)
          _ = (8 * (R + 2) * C_α) / L ^ (1 / 2 : ℝ) := by ring
          _ ≤ ε_R := by
            rw [div_le_iff₀ (rpow_pos_of_pos hL_pos _)]
            have := (div_le_iff₀ hε_pos).mp hLhalf_ge_b
            linarith
      have hpα_le : (p : ℝ) ^ α ≤ (1 + θ) / (2 * θ) := by
        rw [rpow_def_of_pos hp_pos]
        have hmul : log (p : ℝ) * α ≤ ε_R := by
          have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
          have := mul_le_mul_of_nonneg_left hlogp_le hα_nn
          linarith
        have hexp := exp_le_exp.mpr hmul
        rw [hε_def, exp_log (by positivity : 0 < (1 + θ) / (2 * θ))] at hexp
        exact hexp
      have hRdiv : R / (p : ℝ) ≤ θ := by
        rw [hθ_def]
        exact div_le_div_of_nonneg_left hR.le hqR hp_lo
      have hbound : R * (p : ℝ) ^ α / (p : ℝ) ≤ (1 + θ) / 2 := by
        calc
          R * (p : ℝ) ^ α / (p : ℝ) = (R / (p : ℝ)) * (p : ℝ) ^ α := by ring
          _ ≤ θ * ((1 + θ) / (2 * θ)) := mul_le_mul hRdiv hpα_le (by positivity) hθ_pos.le
          _ = (1 + θ) / 2 := by field_simp [ne_of_gt hθ_pos]
      rw [hδ_def]
      exact le_trans hbound (le_max_right _ _)
  exact ⟨hLy, hlogy_le, hα_eq, hpα, hqδ⟩

private lemma reduce_shell_to_d0
    {b : ℤ} {nb N r' r : ℕ} {y α : ℝ} {Q : ℕ → Prop} [DecidablePred Q]
    (hy : 2 ≤ y) (h2α : (2 : ℝ) ^ α / 2 ≤ 2)
    (hr : r = r' + if Even b then 0 else 1)
    (hQ_dvd : ∀ d k : ℕ, Q d → k ∣ d → Q k) :
    let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let w : ℕ → ℝ := fun d => if Q d ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) then rho d else 0
    let P : Finset ℕ := (primesLE (floor y)).filter (fun p => ¬ p ∣ nb)
    (∑ d ∈ (range N).filter (fun d =>
        1 ≤ d ∧ cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ y)),
      w d * (d : ℝ) ^ α / (d : ℝ)) ≤
    2 * ∑ d0 ∈ (range N).filter (fun d0 =>
        1 ≤ d0 ∧ Q d0 ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P),
      rho d0 * (d0 : ℝ) ^ α / (d0 : ℝ) := by
  intro rho w P
  have hy_pos : 0 < y := by linarith
  have hrho_nn : ∀ d : ℕ, 0 ≤ rho d := fun d => by
    dsimp only [rho]
    refine prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (mem_filter.mp hp).2
      exact_mod_cast (show 3 ≤ p by omega)
    have : 0 < (p : ℝ) - 2 := by linarith
    have : 0 ≤ (p : ℝ) - 1 := by linarith
    positivity
  have hrho_mul_two : ∀ d0 : ℕ, 1 ≤ d0 → rho (2 * d0) = rho d0 := fun d0 hd0 => by
    dsimp only [rho]
    refine prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
      have hp_ndvd2 : ¬ p ∣ 2 := fun h2 => by
        have := le_of_dvd (by norm_num) h2; omega
      exact ⟨⟨hp, (hp.dvd_mul.mp hdvd).resolve_left hp_ndvd2, by omega⟩, hp2⟩
    · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by omega⟩, hp2⟩
  by_cases hbe : Even b
  · have hr_eq : r = r' := by rw [hr]; simp [hbe]
    have h1 :
        (∑ d ∈ (range N).filter (fun d =>
            1 ≤ d ∧ cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ y)),
          w d * (d : ℝ) ^ α / (d : ℝ)) ≤
        ∑ d0 ∈ (range N).filter (fun d0 =>
            1 ≤ d0 ∧ Q d0 ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P),
          rho d0 * (d0 : ℝ) ^ α / (d0 : ℝ) := by
      refine sum_le_inj id ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
      · intro d hd hne
        simp only [mem_filter] at hd ⊢
        have hw_ne : w d ≠ 0 := fun h0 => hne (by simp [h0])
        have hcond : Q d ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) := by
          by_contra hnc; apply hw_ne; dsimp only [w]; simp [hnc]
        dsimp only [id]
        refine ⟨hd.1, hd.2.1, hcond.1, hd.2.2.1.trans hr_eq, ?_⟩
        intro p hp
        simp only [P, mem_filter, mem_primesLE]
        have hp_pr : Nat.Prime p := prime_of_mem_primeFactors hp
        have hp_le : p ≤ floor y := (le_floor_iff hy_pos.le).mpr (hd.2.2.2 p hp)
        have hp_ndvd : ¬ p ∣ nb := fun hdvd =>
          hp_pr.not_dvd_one (hcond.2.1 ▸ Nat.dvd_gcd (dvd_of_mem_primeFactors hp) hdvd)
        exact ⟨⟨hp_le, hp_pr⟩, hp_ndvd⟩
      · intro d0 _
        exact div_nonneg (mul_nonneg (hrho_nn d0) (by positivity)) (cast_nonneg d0)
      · intro d _ hne
        have hw_ne : w d ≠ 0 := fun h0 => hne (by simp [h0])
        have hcond : Q d ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) := by
          by_contra hnc; apply hw_ne; dsimp only [w]; simp [hnc]
        dsimp only [id, w]
        rw [ite_true_eq hcond]
    have hnn : 0 ≤ ∑ d0 ∈ (range N).filter (fun d0 =>
        1 ≤ d0 ∧ Q d0 ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P),
        rho d0 * (d0 : ℝ) ^ α / (d0 : ℝ) :=
      sum_nonneg fun d0 _ => div_nonneg (mul_nonneg (hrho_nn d0) (by positivity)) (cast_nonneg d0)
    linarith
  · have hr_eq : r = r' + 1 := by rw [hr]; simp [hbe]
    rw [mul_sum]
    refine sum_le_inj (fun d => d / 2) ?_ ?_ ?_ ?_
    · intro d hd hne
      simp only [mem_filter, mem_range] at hd ⊢
      have hw_ne : w d ≠ 0 := fun h0 => hne (by simp [h0])
      have hcond : Q d ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) := by
        by_contra hnc; apply hw_ne; dsimp only [w]; simp [hnc]
      have h2dvd : 2 ∣ d := by
        have hev_d : Even (d : ℤ) := (Int.even_mul.mp hcond.2.2).resolve_left hbe
        obtain ⟨k, hk⟩ := hev_d
        exact ⟨Int.natAbs k, by omega⟩
      have hd_eq : 2 * (d / 2) = d := mul_div_cancel' h2dvd
      have hd0_pos : 1 ≤ d / 2 := by omega
      have hQ0 : Q (d / 2) := hQ_dvd d (d / 2) hcond.1 (Nat.div_dvd_of_dvd h2dvd)
      have hcf0 : cardFactors (d / 2) = r' := by
        have hcf := hd.2.2.1
        rw [← hd_eq, cardFactors_mul (by norm_num) (by omega),
            cardFactors_apply_prime Nat.prime_two] at hcf
        omega
      refine ⟨lt_of_le_of_lt (div_le_self d 2) hd.1, hd0_pos, hQ0, hcf0, ?_⟩
      intro p hp
      have hp_in_d : p ∈ d.primeFactors :=
        Nat.primeFactors_mono (Nat.div_dvd_of_dvd h2dvd) (by omega) hp
      simp only [P, mem_filter, mem_primesLE]
      have hp_pr : Nat.Prime p := prime_of_mem_primeFactors hp
      have hp_le : p ≤ floor y := (le_floor_iff hy_pos.le).mpr (hd.2.2.2 p hp_in_d)
      have hp_ndvd : ¬ p ∣ nb := fun hdvd =>
        hp_pr.not_dvd_one (hcond.2.1 ▸ Nat.dvd_gcd (dvd_of_mem_primeFactors hp_in_d) hdvd)
      exact ⟨⟨hp_le, hp_pr⟩, hp_ndvd⟩
    · intro d1 _ hne1 d2 _ hne2 heq
      have h1 : 2 ∣ d1 := by
        have hw1 : w d1 ≠ 0 := fun h0 => hne1 (by simp [h0])
        have hcond : Q d1 ∧ Nat.Coprime d1 nb ∧ Even (b * (d1 : ℤ)) := by
          by_contra hnc; apply hw1; dsimp only [w]; simp [hnc]
        obtain ⟨k, hk⟩ := (Int.even_mul.mp hcond.2.2).resolve_left hbe
        exact ⟨Int.natAbs k, by omega⟩
      have h2 : 2 ∣ d2 := by
        have hw2 : w d2 ≠ 0 := fun h0 => hne2 (by simp [h0])
        have hcond : Q d2 ∧ Nat.Coprime d2 nb ∧ Even (b * (d2 : ℤ)) := by
          by_contra hnc; apply hw2; dsimp only [w]; simp [hnc]
        obtain ⟨k, hk⟩ := (Int.even_mul.mp hcond.2.2).resolve_left hbe
        exact ⟨Int.natAbs k, by omega⟩
      rw [← mul_div_cancel' h1, ← mul_div_cancel' h2, heq]
    · intro d0 _
      exact mul_nonneg (by norm_num)
        (div_nonneg (mul_nonneg (hrho_nn d0) (by positivity)) (cast_nonneg d0))
    · intro d hd hne
      have hw_ne : w d ≠ 0 := fun h0 => hne (by simp [h0])
      have hcond : Q d ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) := by
        by_contra hnc; apply hw_ne; dsimp only [w]; simp [hnc]
      have h2dvd : 2 ∣ d := by
        obtain ⟨k, hk⟩ := (Int.even_mul.mp hcond.2.2).resolve_left hbe
        exact ⟨Int.natAbs k, by omega⟩
      have hd1 : 1 ≤ d := (mem_filter.mp hd).2.1
      have hd_eq : 2 * (d / 2) = d := mul_div_cancel' h2dvd
      have hd0_pos : 1 ≤ d / 2 := by omega
      have hw_eq : w d = rho (d / 2) := by
        dsimp only [w]
        rw [ite_true_eq hcond]
        conv_lhs => rw [← hd_eq]
        exact hrho_mul_two (d / 2) hd0_pos
      rw [hw_eq]
      have hcast : (d : ℝ) = (2 : ℝ) * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hd_eq.symm
      rw [hcast, mul_rpow (by norm_num) (cast_nonneg _)]
      calc
        rho (d / 2) * ((2 : ℝ) ^ α * ((d / 2 : ℕ) : ℝ) ^ α) / ((2 : ℝ) * ((d / 2 : ℕ) : ℝ))
          = ((2 : ℝ) ^ α / 2) * (rho (d / 2) * ((d / 2 : ℕ) : ℝ) ^ α / ((d / 2 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * (rho (d / 2) * ((d / 2 : ℕ) : ℝ) ^ α / ((d / 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h2α
              (div_nonneg (mul_nonneg (hrho_nn (d / 2)) (by positivity)) (cast_nonneg _))

theorem Conjectures.Goldbach.KcOmegaWeightTail : (by
  classical
  exact
    ∀ R : ℝ, 0 < R → ∃ K4 : ℝ, 1 ≤ K4 ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      let L : ℝ := Real.log x
      let L2 : ℝ := Real.log L
      ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
        let varpi : ℕ := if Even b then 0 else 1
        let sb : ℝ := ∑ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), 1/(p:ℝ)
        let m : ℝ := L2 - sb
        let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
        let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
        let rfl : ℕ → ℝ := fun d => (if Squarefree d then 1 else 0) * rfun d
        ∀ r' : ℕ, (r':ℝ) ≤ R * m →
        let r : ℕ := r' + varpi
        let T : ℝ := m^r' / (Nat.factorial r' : ℝ)
        ∀ X1 u0 : ℝ, x^(1/2:ℝ) ≤ X1 → X1 ≤ 3 * x → 2 ≤ u0 → u0 ≤ L^(1/2:ℝ) →
          let L1 : ℝ := Real.log X1
          let v : ℕ → ℝ := fun d => L1 / Real.log (X1 / (d:ℝ))
          let Yl : (ℕ → ℝ) → (ℕ → Prop) → ℕ → ℝ → ℝ := fun w S l uu => ∑ d ∈ Finset.range (Nat.floor X1 + 1), if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (d:ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧ uu ≤ v d then w d * (v d)^l / (d:ℝ) else 0
          let Mx : (ℕ → ℝ) → (ℕ → Prop) → ℝ := fun w S => ∑ d ∈ Finset.range (Nat.floor (x^(r:ℝ)) + 1), if 1 ≤ d ∧ S d ∧ ArithmeticFunction.cardFactors d = r ∧ (∀ p ∈ d.primeFactors, (p:ℝ) ≤ x) then w d / (d:ℝ) else 0
          ∀ S : ℕ → Prop, ∀ l : ℕ, (l = 1 ∨ l = 2) →
            ((Yl rfl S l u0 ≤ K4 * u0^l * Real.exp (-u0) * T) ∧
             (Yl rfl S l 1 ≤ u0^l * Mx rfl S + K4 * u0^l * Real.exp (-u0) * T)) ∧
            ((∀ p : ℕ, Nat.Prime p → (p:ℝ) ≤ R → (p:ℤ) ∣ b) →
             (Yl rfun S l u0 ≤ K4 * u0^l * Real.exp (-u0) * T) ∧
             (Yl rfun S l 1 ≤ u0^l * Mx rfun S + K4 * u0^l * Real.exp (-u0) * T))) := by
  classical
  intro R hR
  set qR : ℝ := ((floor R + 1 : ℕ) : ℝ)
  have hR_lt_qR : R < qR := by dsimp only [qR]; push_cast; exact Nat.lt_floor_add_one R
  have hqR_pos : 0 < qR := lt_trans hR hR_lt_qR
  set θ : ℝ := R / qR
  have hθ_pos : 0 < θ := div_pos hR hqR_pos
  have hθ_lt1 : θ < 1 := (div_lt_one hqR_pos).mpr hR_lt_qR
  set δ : ℝ := max (1 / 2) ((1 + θ) / 2)
  have hδ_lt1 : δ < 1 := max_lt (by norm_num) (by linarith)
  have h1δ_pos : 0 < 1 - δ := by linarith
  set C_sf : ℝ := exp (2 * (exp 1) ^ 2 * R ^ 2 / (1 - δ))
  have hC_sf_ge1 : 1 ≤ C_sf := one_le_exp (by positivity)
  set C_m : ℝ := exp (26 * R)
  have hC_m_ge1 : 1 ≤ C_m := one_le_exp (by positivity)
  set K4 : ℝ := 44 * exp 1 * C_m * C_sf
  have hK4_ge1 : 1 ≤ K4 := by
    have he1 : 1 ≤ exp 1 := one_le_exp (by norm_num)
    have h1 : 1 ≤ C_m * C_sf := one_le_mul_of_one_le_of_one_le hC_m_ge1 hC_sf_ge1
    have h2 : 1 ≤ exp 1 * (C_m * C_sf) := one_le_mul_of_one_le_of_one_le he1 h1
    dsimp only [K4]; linarith
  let C_α : ℝ := max 1 (log (max 1 (2 * exp 1 * R)))
  let ε_R : ℝ := log ((1 + θ) / (2 * θ))
  have hε_R_pos : 0 < ε_R := log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  let L0 : ℝ := max (exp 100) (max ((32 * (R + 2)) ^ 2) ((8 * (R + 2) * C_α / ε_R) ^ 2))
  let x0 : ℝ := exp L0
  refine ⟨K4, hK4_ge1, x0, ?_⟩
  intro x hx L L2 b hb hbx varpi sb m rho rfun rflat r' hr' r T X1 u0 hX1_lo hX1_hi hu0_lo _ L1 v Yl Mx S l hl
  have hL0_exp : exp 100 ≤ L0 := le_max_left _ _
  have hL0_a : (32 * (R + 2)) ^ 2 ≤ L0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL0_b : (8 * (R + 2) * C_α / ε_R) ^ 2 ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx0_pos : 0 < x0 := exp_pos L0
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx
  have hL_ge_L0 : L0 ≤ L := by
    have := log_le_log hx0_pos hx
    rwa [log_exp] at this
  have hL_ge_exp100 : exp 100 ≤ L := le_trans hL0_exp hL_ge_L0
  have hL_ge100 : 100 ≤ L := by linarith [add_one_le_exp (100 : ℝ)]
  have hL_pos : 0 < L := by linarith
  have hx_ge3 : 3 ≤ x := by
    have h1 := exp_le_exp.mpr hL_ge100
    rw [exp_log hx_pos] at h1
    linarith [add_one_le_exp (100 : ℝ)]
  have hL2_ge100 : 100 ≤ L2 := by
    have := log_le_log (exp_pos 100) hL_ge_exp100
    rwa [log_exp] at this
  have hL2_pos : 0 < L2 := by linarith
  have hL2_le_rpow : L2 ≤ 4 * L ^ (1 / 4 : ℝ) := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
    rw [log_rpow hL_pos] at h1
    dsimp only [L2]; linarith
  have hL3_le : log L2 ≤ L2 / 4 := by
    have h1 := log_le_sub_one_of_pos (rpow_pos_of_pos hL2_pos (1 / 2 : ℝ))
    rw [log_rpow hL2_pos] at h1
    have hsq : (L2 ^ (1 / 2 : ℝ)) ^ 2 = L2 := by
      rw [← rpow_natCast, ← rpow_mul hL2_pos.le]; norm_num
    have hsq2 : (2 * L2 ^ (1 / 2 : ℝ)) ^ 2 ≤ (L2 / 4) ^ 2 := by
      have h64 : 64 * L2 ≤ L2 * L2 := mul_le_mul_of_nonneg_right (by linarith) hL2_pos.le
      have : (2 * L2 ^ (1 / 2 : ℝ)) ^ 2 = 4 * L2 := by linear_combination 4 * hsq
      linarith
    have hle : 2 * L2 ^ (1 / 2 : ℝ) ≤ L2 / 4 := le_of_sq_le_sq hsq2 (by positivity)
    linarith
  set nb : ℕ := Int.natAbs b
  have hnb1 : 1 ≤ nb := one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)
  have hsb_nn : 0 ≤ sb := sum_nonneg fun _ _ => by positivity
  have hsb_le : sb ≤ L2 / 2 := by
    set S_lo := nb.primeFactors.filter (fun p => 2 < p ∧ p ≤ floor L)
    set S_hi := nb.primeFactors.filter (fun p => 2 < p ∧ ¬ p ≤ floor L)
    have hsplit : sb = (∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)) := by
      dsimp only [sb]
      rw [← sum_filter_add_sum_filter_not (nb.primeFactors.filter (fun p => 2 < p))
        (fun p => p ≤ floor L)]
      congr 1 <;> refine sum_congr ?_ (fun _ _ => rfl) <;>
        (ext p; simp only [S_lo, S_hi, mem_filter]; tauto)
    have hlo_le : ∑ p ∈ S_lo, (1 : ℝ) / (p : ℝ) ≤ log L2 + 4 := by
      have hsub : S_lo ⊆ primesLE (floor L) := fun p hp => by
        simp only [S_lo, mem_filter] at hp
        exact mem_primesLE.mpr ⟨hp.2.2, prime_of_mem_primeFactors hp.1⟩
      have hfl2 : 2 ≤ floor L := (le_floor_iff hL_pos.le).mpr (by push_cast; linarith)
      have h1 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub
        (fun _ _ _ => by positivity)
      have h2 := mertens_second_upper (floor L) hfl2
      have hfl_pos : (0 : ℝ) < (floor L : ℝ) := by exact_mod_cast (show 0 < floor L by omega)
      have hfl_gt1 : (1 : ℝ) < (floor L : ℝ) := by exact_mod_cast (show 1 < floor L by omega)
      have hloglog : log (log (floor L : ℝ)) ≤ log L2 :=
        log_le_log (log_pos hfl_gt1) (log_le_log hfl_pos (floor_le hL_pos.le))
      linarith
    have hhi_le : ∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have hsub : S_hi ⊆ nb.primeFactors.filter (fun p : ℕ => L < (p : ℝ)) := fun p hp => by
        simp only [S_hi, mem_filter] at hp ⊢
        exact ⟨hp.1, (floor_lt hL_pos.le).mp (by omega)⟩
      have h1 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub
        (fun _ _ _ => by positivity)
      have h2 := primeFactors_tail_sum_le hnb1 hbx (show 2 ≤ L by linarith)
      have hdiv : log x / (L * log L) ≤ 1 := by
        change L / (L * L2) ≤ 1
        rw [div_le_iff₀ (mul_pos hL_pos hL2_pos)]
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L2 by linarith) hL_pos.le
        linarith
      linarith
    linarith
  have hm_ge : L2 / 2 ≤ m := by dsimp only [m]; linarith
  have hm_le : m ≤ L2 := by dsimp only [m]; linarith
  have hm_pos : 0 < m := by linarith
  have hT_nn : 0 ≤ T := div_nonneg (pow_nonneg hm_pos.le r') (by positivity)
  have hX1_gt1 : 1 < X1 := lt_of_lt_of_le (one_lt_rpow (by linarith) (by norm_num)) hX1_lo
  have hX1_pos : 0 < X1 := by linarith
  have hL1_ge : L / 2 ≤ L1 := by
    have h1 := log_le_log (rpow_pos_of_pos hx_pos _) hX1_lo
    rw [log_rpow hx_pos] at h1; dsimp only [L1, L]; linarith
  have hL1_le : L1 ≤ 2 * L := by
    have hx3 : 3 * x ≤ x ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hx_ge3 hx_pos.le
    have h2 := log_le_log hX1_pos (le_trans hX1_hi hx3)
    rw [log_pow] at h2; push_cast at h2; dsimp only [L1, L]; linarith
  have hrho_nn : ∀ d : ℕ, 0 ≤ rho d := fun d => prod_nonneg fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (mem_filter.mp hp).2; exact_mod_cast (show 3 ≤ p by omega)
    have : 0 < (p : ℝ) - 2 := by linarith
    have : 0 ≤ (p : ℝ) - 1 := by linarith
    positivity
  have hrfun_nn : ∀ d : ℕ, 0 ≤ rfun d := fun d => by
    dsimp only [rfun]; split_ifs; exacts [hrho_nn d, le_rfl]
  have hrflat_nn : ∀ d : ℕ, 0 ≤ rflat d := fun d =>
    mul_nonneg (by split_ifs <;> norm_num) (hrfun_nn d)
  have hrho_eq_prod : ∀ d : ℕ, rho d =
      ∏ p ∈ d.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := fun d => by
    dsimp only [rho]
    exact prod_filter (fun p : ℕ => 2 < p) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
  have hr_u_bound : ∀ u : ℝ, u ≤ (r : ℝ) + 1 → u ≤ (R + 2) * L2 := fun u hu => by
    have hvarpi : (varpi : ℝ) ≤ 1 := by dsimp only [varpi]; split_ifs <;> norm_num
    have hr_le : (r : ℝ) ≤ R * L2 + 1 := by
      dsimp only [r]; push_cast
      have := le_trans hr' (mul_le_mul_of_nonneg_left hm_le hR.le); linarith
    linarith
  have hK4_eq : K4 = 22 * exp 1 * (2 * C_m * C_sf) := by dsimp only [K4]; ring
  have hcase_rflat : Yl rflat S l u0 ≤ K4 * u0 ^ l * exp (-u0) * T := by
    rw [hK4_eq]
    refine shell_to_Yl hX1_gt1 hu0_lo hl (by positivity) hT_nn hrflat_nn ?_
    intro _ u hu2 hu_le
    let y := X1 ^ (1 / u)
    let α := u / L1
    obtain ⟨hLy, hlogy_le, hα_eq, hpα, _⟩ := rpow_y_props hR hqR_pos rfl hθ_pos rfl rfl rfl hε_R_pos
      hL_ge100 (le_trans hL0_a hL_ge_L0) (le_trans hL0_b hL_ge_L0) rfl hL2_le_rpow
      hX1_gt1 rfl hL1_ge hL1_le hu2 (hr_u_bound u hu_le)
    have h2α : (2 : ℝ) ^ α / 2 ≤ 2 := by
      have := hpα 2 (by norm_num) (by linarith)
      linarith [exp_one_lt_d9]
    have hred := reduce_shell_to_d0 (b := b) (nb := nb) (N := floor X1 + 1)
      (r' := r') (r := r) (y := y) (α := α) (Q := Squarefree) (by linarith) h2α rfl
      (fun _ _ h hdvd => h.squarefree_of_dvd hdvd)
    have hrflat_eq : ∀ d, rflat d = if Squarefree d ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) then rho d else 0 := by
      intro d; dsimp only [rflat, rfun]
      by_cases h1 : Squarefree d <;> by_cases h2 : Nat.Coprime d nb ∧ Even (b * (d : ℤ))
      · rw [ite_true_eq h1, ite_true_eq h2, ite_true_eq ⟨h1, h2⟩, one_mul]
      · rw [ite_true_eq h1, ite_false_eq h2, ite_false_eq (fun h => h2 h.2), mul_zero]
      · rw [ite_false_eq h1, ite_true_eq h2, ite_false_eq (fun h => h1 h.1), zero_mul]
      · rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq (fun h => h1 h.1), zero_mul]
    simp_rw [hrflat_eq]
    let P := (primesLE (floor y)).filter (fun p => ¬ p ∣ nb)
    let g : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
    have hg0 : ∀ p ∈ P, 0 ≤ g p := fun p _ => by
      dsimp only [g]; split_ifs with h2
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        have : 0 < (p : ℝ) - 2 := by linarith
        have : 0 ≤ (p : ℝ) - 1 := by linarith
        positivity
      · norm_num
    have hP_sum := prime_sum_rankin_le hnb1 hbx rfl rfl rfl rfl (by linarith) (by linarith)
      hLy hlogy_le hα_eq P (Finset.Subset.refl P)
    have hsqf_bound :
        (∑ d0 ∈ (range (floor X1 + 1)).filter (fun d0 =>
            1 ≤ d0 ∧ Squarefree d0 ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P),
          rho d0 * (d0 : ℝ) ^ α / (d0 : ℝ)) ≤ C_m * T := by
      have hterm : ∀ d0 ∈ (range (floor X1 + 1)).filter (fun d0 =>
          1 ≤ d0 ∧ Squarefree d0 ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P),
          rho d0 * (d0 : ℝ) ^ α / (d0 : ℝ) = ∏ p ∈ d0.primeFactors, g p * (p : ℝ) ^ α / (p : ℝ) := by
        intro d0 hd0
        have hd0_prod : (d0 : ℝ) = ∏ p ∈ d0.primeFactors, (p : ℝ) := by
          have := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd0).2.2.1
          conv_lhs => rw [← this]
          push_cast
          rfl
        rw [hrho_eq_prod d0, hd0_prod,
            finset_prod_rpow _ _ _ (fun p _ => cast_nonneg p),
            ← prod_mul_distrib, ← prod_div_distrib]
      rw [sum_congr rfl hterm]
      have h1 := sum_squarefree_cardFactors_le P (fun p => g p * (p : ℝ) ^ α / (p : ℝ))
        (fun p hp => div_nonneg (mul_nonneg (hg0 p hp) (by positivity)) (cast_nonneg p))
        (floor X1 + 1) r'
      have hS_nn : 0 ≤ ∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ) :=
        sum_nonneg fun p hp => div_nonneg (mul_nonneg (hg0 p hp) (by positivity)) (cast_nonneg p)
      have h2 := pow_le_pow_left₀ hS_nn hP_sum r'
      have h3 : (m + 26) ^ r' ≤ C_m * m ^ r' := one_add_div_pow_le_exp hm_pos (by norm_num) hr'
      calc
        _ ≤ (∑ p ∈ P, g p * (p : ℝ) ^ α / (p : ℝ)) ^ r' / (factorial r' : ℝ) := h1
        _ ≤ (m + 26) ^ r' / (factorial r' : ℝ) := div_le_div_of_nonneg_right h2 (by positivity)
        _ ≤ (C_m * m ^ r') / (factorial r' : ℝ) := div_le_div_of_nonneg_right h3 (by positivity)
        _ = C_m * T := by dsimp only [T]; ring
    calc
      _ ≤ 2 * (C_m * T) := le_trans hred (mul_le_mul_of_nonneg_left hsqf_bound (by norm_num))
      _ ≤ (2 * C_m * C_sf) * T := by
        have hcm_le : 2 * C_m ≤ 2 * C_m * C_sf := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hC_sf_ge1 (show 0 ≤ 2 * C_m by positivity)
        have := mul_le_mul_of_nonneg_right hcm_le hT_nn
        linarith
  have hcase_rfun : (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b) →
      Yl rfun S l u0 ≤ K4 * u0 ^ l * exp (-u0) * T := by
    intro hdiv_b
    rw [hK4_eq]
    refine shell_to_Yl hX1_gt1 hu0_lo hl (by positivity) hT_nn hrfun_nn ?_
    intro _ u hu2 hu_le
    let y := X1 ^ (1 / u)
    let α := u / L1
    obtain ⟨hLy, hlogy_le, hα_eq, hpα, hqδ⟩ := rpow_y_props hR hqR_pos rfl hθ_pos rfl rfl rfl hε_R_pos
      hL_ge100 (le_trans hL0_a hL_ge_L0) (le_trans hL0_b hL_ge_L0) rfl hL2_le_rpow
      hX1_gt1 rfl hL1_ge hL1_le hu2 (hr_u_bound u hu_le)
    have hy_pos : 0 < y := rpow_pos_of_pos hX1_pos _
    have h2α : (2 : ℝ) ^ α / 2 ≤ 2 := by
      have := hpα 2 (by norm_num) (by linarith)
      linarith [exp_one_lt_d9]
    have hred := reduce_shell_to_d0 (b := b) (nb := nb) (N := floor X1 + 1)
      (r' := r') (r := r) (y := y) (α := α) (Q := fun _ => True) (by linarith) h2α rfl
      (fun _ _ _ _ => trivial)
    have hrfun_eq : ∀ d, rfun d = if True ∧ Nat.Coprime d nb ∧ Even (b * (d : ℤ)) then rho d else 0 := by
      intro d; dsimp only [rfun]
      by_cases h2 : Nat.Coprime d nb ∧ Even (b * (d : ℤ))
      · rw [ite_true_eq h2, ite_true_eq ⟨trivial, h2⟩]
      · rw [ite_false_eq h2, ite_false_eq (fun h => h2 h.2)]
    simp_rw [hrfun_eq]
    let P := (primesLE (floor y)).filter (fun p => ¬ p ∣ nb)
    let g : ℕ → ℝ := fun p => if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
    have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => prime_of_mem_primesLE (mem_filter.mp hp).1
    have hg0 : ∀ p ∈ P, 0 ≤ g p := fun p _ => by
      dsimp only [g]; split_ifs with h2
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        have : 0 < (p : ℝ) - 2 := by linarith
        have : 0 ≤ (p : ℝ) - 1 := by linarith
        positivity
      · norm_num
    have hg2 : ∀ p ∈ P, g p ≤ 2 := fun p _ => by
      dsimp only [g]; split_ifs with h2
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
        rw [div_le_iff₀ (by linarith)]; linarith
      · norm_num
    have hP_qR : ∀ p ∈ P, qR ≤ (p : ℝ) := fun p hp => by
      have hp_pr := hP_pr p hp
      have hp_ndvd : ¬ p ∣ nb := (mem_filter.mp hp).2
      have hp_gt_R : R < (p : ℝ) := by
        by_contra hle
        exact hp_ndvd (Int.natCast_dvd.mp (hdiv_b p hp_pr (not_lt.mp hle)))
      have hfl : floor R + 1 ≤ p := Nat.succ_le_of_lt ((floor_lt hR.le).mpr hp_gt_R)
      dsimp only [qR]; exact_mod_cast hfl
    have hP_le_y : ∀ p ∈ P, (p : ℝ) ≤ y := fun p hp =>
      le_trans (by exact_mod_cast le_of_mem_primesLE (mem_filter.mp hp).1) (floor_le hy_pos.le)
    have hP_sum := prime_sum_rankin_le hnb1 hbx rfl rfl rfl rfl (by linarith) (by linarith)
      hLy hlogy_le hα_eq P (Finset.Subset.refl P)
    have hgen_bound :
        (∑ d0 ∈ (range (floor X1 + 1)).filter (fun d0 =>
            1 ≤ d0 ∧ True ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P),
          rho d0 * (d0 : ℝ) ^ α / (d0 : ℝ)) ≤ C_m * C_sf * T := by
      have hfilt : (range (floor X1 + 1)).filter (fun d0 =>
            1 ≤ d0 ∧ True ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P) =
          (range (floor X1 + 1)).filter (fun d0 =>
            1 ≤ d0 ∧ cardFactors d0 = r' ∧ d0.primeFactors ⊆ P) := by
        ext d0; simp only [mem_filter, true_and]
      rw [hfilt]
      simp_rw [hrho_eq_prod]
      have h1 := sum_general_cardFactors_le P hP_pr g hg0 hg2 hR (by linarith : 0 < m + 26) hδ_lt1
        (fun p hp => hpα p (hP_pr p hp).one_le (hP_le_y p hp))
        (fun p hp => hqδ p (hP_qR p hp) (hP_le_y p hp))
        hP_sum (floor X1 + 1) r' (le_trans hr' (mul_le_mul_of_nonneg_left (by linarith) hR.le))
      have h2 : (m + 26) ^ r' ≤ C_m * m ^ r' := one_add_div_pow_le_exp hm_pos (by norm_num) hr'
      calc
        _ ≤ C_sf * ((m + 26) ^ r' / (factorial r' : ℝ)) := h1
        _ ≤ C_sf * ((C_m * m ^ r') / (factorial r' : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) (by linarith)
        _ = C_m * C_sf * T := by dsimp only [T]; ring
    calc
      _ ≤ 2 * (C_m * C_sf * T) := le_trans hred (mul_le_mul_of_nonneg_left hgen_bound (by norm_num))
      _ = (2 * C_m * C_sf) * T := by ring
  refine ⟨⟨hcase_rflat, ?_⟩, fun hdiv_b => ⟨hcase_rfun hdiv_b, ?_⟩⟩
  · have h1 : Yl rflat S l 1 ≤ u0 ^ l * Mx rflat S + Yl rflat S l u0 :=
      Yl_one_le_Mx_add_Yl_u0 hx_ge3 hX1_hi hu0_lo hrflat_nn
    linarith
  · have h1 : Yl rfun S l 1 ≤ u0 ^ l * Mx rfun S + Yl rfun S l u0 :=
      Yl_one_le_Mx_add_Yl_u0 hx_ge3 hX1_hi hu0_lo hrfun_nn
    linarith [hcase_rfun hdiv_b]

end
