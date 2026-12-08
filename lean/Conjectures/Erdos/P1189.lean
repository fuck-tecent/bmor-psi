import Mathlib

namespace ErdosP1189Aux

open Finset
open scoped Classical

private def IsCov (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, Int.ModEq m z (a m)

private def IsIrr (M : Finset ℕ) : Prop :=
  IsCov M ∧ ∀ N : Finset ℕ, N ⊆ M → N ≠ M → ¬ IsCov N

private noncomputable def ICount (k : ℕ) : ℕ :=
  {M : Finset ℕ | IsIrr M ∧ M.card = k}.ncard

private noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime i

private lemma pr_prime (i : ℕ) : (pr i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma pr_strictMono : StrictMono pr :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma count_pr (i : ℕ) : Nat.count Nat.Prime (pr i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i

private lemma pr_pos (i : ℕ) : 0 < pr i := (pr_prime i).pos

private lemma pr_one_lt (i : ℕ) : 1 < pr i := (pr_prime i).one_lt

private lemma pr_zero : pr 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma pr_one : pr 1 = 3 := Nat.nth_prime_one_eq_three

private lemma pr_two : pr 2 = 5 := Nat.nth_prime_two_eq_five

private lemma pr_three : pr 3 = 7 := by
  have h1 : 5 < pr 3 := by rw [← pr_two]; exact pr_strictMono (by omega)
  have h2 : pr 3 ≤ 7 := by
    have hcnt : 3 < Nat.count Nat.Prime 8 := by decide
    have hlt : pr 3 < 8 := by
      by_contra hge
      push Not at hge
      have hc := Nat.count_monotone Nat.Prime hge
      rw [count_pr] at hc
      omega
    omega
  have hp := pr_prime 3
  interval_cases h : pr 3
  · exact absurd hp (by decide)
  · rfl

private lemma pr_ge_add_two (i : ℕ) : i + 2 ≤ pr i := by
  induction i with
  | zero => rw [pr_zero]
  | succ n ih =>
    have hlt : pr n < pr (n + 1) := pr_strictMono (Nat.lt_succ_self n)
    omega

private lemma pr_succ_le_two_mul (i : ℕ) : pr (i + 1) ≤ 2 * pr i := by
  obtain ⟨q, hq_prime, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (pr i) (pr_pos i).ne'
  have hcnt : i + 2 ≤ Nat.count Nat.Prime (q + 1) := by
    have hc1 : ((Finset.range (pr i)).filter Nat.Prime).card = i := by
      rw [← Nat.count_eq_card_filter_range, count_pr]
    have hsub1 : insert (pr i) ((Finset.range (pr i)).filter Nat.Prime) ⊆
        (Finset.range q).filter Nat.Prime := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt, pr_prime i⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hx' ⊢
        exact ⟨lt_trans hx'.1 hgt, hx'.2⟩
    have hnot1 : pr i ∉ (Finset.range (pr i)).filter Nat.Prime := by simp
    have hcard1 : i + 1 ≤ ((Finset.range q).filter Nat.Prime).card := by
      have := Finset.card_le_card hsub1
      rw [Finset.card_insert_of_notMem hnot1, hc1] at this
      exact this
    have hsub2 : insert q ((Finset.range q).filter Nat.Prime) ⊆
        (Finset.range (q + 1)).filter Nat.Prime := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with hxq | hx'
      · subst x
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self q), hq_prime⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hx' ⊢
        exact ⟨lt_trans hx'.1 (Nat.lt_succ_self q), hx'.2⟩
    have hnot2 : q ∉ (Finset.range q).filter Nat.Prime := by simp
    have hcard2 := Finset.card_le_card hsub2
    rw [Finset.card_insert_of_notMem hnot2] at hcard2
    have hcnt_eq : ((Finset.range (q + 1)).filter Nat.Prime).card = Nat.count Nat.Prime (q + 1) := by
      rw [Nat.count_eq_card_filter_range]
    omega
  have hlt : pr (i + 1) < q + 1 := by
    by_contra hge
    push Not at hge
    have hc := Nat.count_monotone Nat.Prime hge
    rw [count_pr] at hc
    omega
  omega

private lemma pr_le_two_pow (i : ℕ) (hi : 3 ≤ i) : pr i ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => rw [pr_three]; norm_num
  | succ n hn ih =>
    have h := pr_succ_le_two_mul n
    calc pr (n + 1) ≤ 2 * pr n := h
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

private lemma pr_sub_one_le_two_pow (i : ℕ) (hi : 1 ≤ i) : pr i - 1 ≤ 2 ^ i := by
  by_cases h3 : 3 ≤ i
  · exact Nat.le_trans (Nat.sub_le _ _) (pr_le_two_pow i h3)
  · interval_cases i
    · rw [pr_one]; norm_num
    · rw [pr_two]; norm_num

/-! ### Part 1: Elementary Chebyshev upper bound on the n-th prime -/

private lemma four_pow_le_choose (m : ℕ) : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hpow : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [hpow, ← hsum]
  calc ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j
      ≤ ∑ _j ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        apply Finset.sum_le_sum
        intro j _
        simpa using Nat.choose_le_middle j (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

private lemma factorization_factorial_eq (p N b : ℕ) (hp : p.Prime) (hlt : N < p ^ b) :
    N.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, N / p ^ i := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ih' := ih (by omega)
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
        Finsupp.add_apply, ih']
    have hstep : ∀ i ∈ Finset.Ico 1 b, (n + 1) / p ^ i = n / p ^ i + if p ^ i ∣ n + 1 then 1 else 0 := by
      intro i _
      have hpi : 0 < p ^ i := pow_pos hp.pos i
      by_cases hd : p ^ i ∣ n + 1
      · simp only [hd, ↓reduceIte]
        obtain ⟨k, hk⟩ := hd
        have hk1 : 1 ≤ k := by
          cases k with
          | zero => simp at hk
          | succ _ => omega
        have hn : n = p ^ i * (k - 1) + (p ^ i - 1) := by
          have : p ^ i * (k - 1) + p ^ i = p ^ i * k := by
            rw [← mul_add_one, Nat.sub_add_cancel hk1]
          omega
        have h1 : (n + 1) / p ^ i = k := by rw [hk, Nat.mul_div_cancel_left k hpi]
        have h2 : n / p ^ i = k - 1 := by
          rw [hn, Nat.mul_add_div hpi, Nat.div_eq_of_lt (by omega), add_zero]
        omega
      · simp only [hd, ↓reduceIte]
        set q := n / p ^ i
        set rem := Nat.mod n (p ^ i)
        have hdm : p ^ i * q + rem = n := Nat.div_add_mod n (p ^ i)
        have hrem_lt : rem < p ^ i := Nat.mod_lt n hpi
        have hrem_lt2 : rem + 1 < p ^ i := by
          by_contra hge
          have heq : rem + 1 = p ^ i := by omega
          apply hd
          exact ⟨q + 1, by linarith⟩
        have hn1 : n + 1 = (rem + 1) + p ^ i * q := by linarith
        rw [hn1, Nat.add_mul_div_left _ _ hpi, Nat.div_eq_of_lt hrem_lt2, zero_add, add_zero]
    have hsum_eq : ∑ i ∈ Finset.Ico 1 b, (n + 1) / p ^ i =
        (∑ i ∈ Finset.Ico 1 b, n / p ^ i) +
          ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ n + 1)).card := by
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
    have hv_lt : (n + 1).factorization p < b := by
      by_contra hge
      push Not at hge
      have hdvd : p ^ b ∣ n + 1 :=
        dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd (n + 1) p)
      have := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
    have hflt : (Finset.Ico 1 b).filter (fun i => p ^ i ∣ n + 1) =
        Finset.Icc 1 ((n + 1).factorization p) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      rw [hp.pow_dvd_iff_le_factorization (show n + 1 ≠ 0 by omega)]
      omega
    rw [hsum_eq, hflt, Nat.card_Icc, Nat.add_sub_cancel, add_comm]

private lemma factorization_choose_le_log (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    ((2 * m).choose m).factorization p ≤ Nat.log p (2 * m) := by
  set b := Nat.log p (2 * m) + 1 with hb_def
  have hlt2m : 2 * m < p ^ b := Nat.lt_pow_succ_log_self hp.one_lt (2 * m)
  have hltm : m < p ^ b := by omega
  have hfac : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    simpa [mul_assoc] using h
  have hc_pos : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm_pos : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hv_eq : ((2 * m).choose m).factorization p + 2 * m.factorial.factorization p =
      (2 * m).factorial.factorization p := by
    have h1 := congrArg (fun x : ℕ => x.factorization p) hfac
    rw [Nat.factorization_mul hc_pos (mul_ne_zero hm_pos hm_pos),
        Nat.factorization_mul hm_pos hm_pos] at h1
    simp only [Finsupp.add_apply] at h1
    omega
  have hL2m := factorization_factorial_eq p (2 * m) b hp hlt2m
  have hLm := factorization_factorial_eq p m b hp hltm
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, 2 * m / p ^ i ≤
      2 * (∑ i ∈ Finset.Ico 1 b, m / p ^ i) + (b - 1) := by
    rw [Finset.mul_sum]
    have h1 : b - 1 = ∑ _i ∈ Finset.Ico 1 b, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hlt_rem : 2 * m < (2 * (m / p ^ i) + 2) * p ^ i := by
      have := Nat.lt_mul_div_succ m (pow_pos hp.pos i)
      nlinarith
    have hdiv_lt : 2 * m / p ^ i < 2 * (m / p ^ i) + 2 :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp.pos i)).mpr hlt_rem
    omega
  rw [hL2m, hLm] at hv_eq
  omega

private lemma choose_le_pow_count (m : ℕ) (hm : 1 ≤ m) :
    (2 * m).choose m ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
  set n := (2 * m).choose m with hn_def
  have hn_pos : n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn_pos
  have hsub : n.primeFactors ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp.1⟩
    have hdvd_fac : p ∣ (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      exact dvd_trans hp.2.1 ⟨m.factorial * (2 * m - m).factorial, by rw [← mul_assoc]; exact h.symm⟩
    have hle := (hp.1.dvd_factorial).mp hdvd_fac
    omega
  have hle_each : ∀ p ∈ n.primeFactors, p ^ (n.factorization p) ≤ 2 * m := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    have hlog := factorization_choose_le_log p m hp.1 hm
    calc p ^ n.factorization p ≤ p ^ Nat.log p (2 * m) := Nat.pow_le_pow_right hp.1.pos hlog
      _ ≤ 2 * m := Nat.pow_log_le_self p (by omega)
  calc n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := hprod.symm
    _ ≤ ∏ _p ∈ n.primeFactors, (2 * m) := Finset.prod_le_prod hle_each
    _ = (2 * m) ^ n.primeFactors.card := by simp
    _ ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card :=
      Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
    _ = (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
      rw [Nat.count_eq_card_filter_range]

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

private lemma count_prime_ge_chebyshev (m : ℕ) (hm : 20 ≤ m) :
    (m : ℝ) / 3 ≤ (Nat.count Nat.Prime (2 * m + 1) : ℝ) * Real.log (2 * m : ℝ) := by
  have hnat : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) :=
    (four_pow_le_choose m).trans (Nat.mul_le_mul_left _ (choose_le_pow_count m (by omega)))
  have hreal : ((4 : ℝ) ^ m) ≤ ((2 * m + 1 : ℝ)) * ((2 * m : ℝ)) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
    exact_mod_cast hnat
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h2m1pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  have h2mpos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hlog := Real.log_le_log h4pos hreal
  rw [Real.log_pow, Real.log_mul h2m1pos.ne' (pow_pos h2mpos _).ne', Real.log_pow] at hlog
  have hlog4 : (1.38 : ℝ) ≤ Real.log 4 := by
    have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have hsqrt : Real.log (2 * m + 1 : ℝ) ≤ (m : ℝ) := by
    have h1 := log_le_two_sqrt h2m1pos
    have h2 : (2 * Real.sqrt (2 * m + 1 : ℝ)) ^ 2 ≤ ((m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2m1pos.le]
      have hmR : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h3 : 2 * Real.sqrt (2 * m + 1 : ℝ) ≤ (m : ℝ) := by nlinarith [Real.sqrt_nonneg (2 * m + 1 : ℝ)]
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  nlinarith

private lemma pr_le_explicit (n : ℕ) (hn : 10 ≤ n) :
    pr n ≤ 40 * n * (Nat.log 2 n + 1) := by
  set m := 20 * n * (Nat.log 2 n + 1) with hm_def
  have hm20 : 20 ≤ m := by
    have : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    nlinarith
  have hcheb := count_prime_ge_chebyshev m hm20
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2n_le : Nat.log 2 n + 1 ≤ n := by
    have h1 : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    omega
  have h2m_le : (2 * m : ℝ) ≤ 40 * (n : ℝ) ^ 2 := by
    have hnat : 2 * m ≤ 40 * n * n := by
      rw [hm_def]
      calc 2 * (20 * n * (Nat.log 2 n + 1)) = 40 * n * (Nat.log 2 n + 1) := by ring
        _ ≤ 40 * n * n := Nat.mul_le_mul_left _ hlog2n_le
    have : (2 * m : ℝ) ≤ (40 * n * n : ℕ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hlog2m : Real.log (2 * m : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have h1 : Real.log (2 * m : ℝ) ≤ Real.log (40 * (n : ℝ) ^ 2) :=
      Real.log_le_log h2m_pos h2m_le
    have h2 : Real.log (40 * (n : ℝ) ^ 2) = Real.log 40 + 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hlog40 : Real.log (40 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hsq : (40 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h := Real.log_le_log (by norm_num) hsq
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    linarith
  have hlogn_lt : Real.log (n : ℝ) ≤ 0.7 * (Nat.log 2 n + 1 : ℝ) := by
    have hnat : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hR : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hnat
    have hL := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow] at hL
    push_cast at hL
    have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by
      have := Real.log_two_lt_d9; linarith
    have hpos : (0 : ℝ) < (Nat.log 2 n + 1 : ℝ) := by positivity
    nlinarith
  have hm_ge : 4 * (n : ℝ) * Real.log (n : ℝ) < (m : ℝ) / 3 := by
    have hmR : (m : ℝ) = 20 * (n : ℝ) * (Nat.log 2 n + 1 : ℝ) := by
      rw [hm_def]; push_cast; ring
    rw [hmR]
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    nlinarith
  have hlog2m_pos : 0 < Real.log (2 * m : ℝ) := by
    apply Real.log_pos
    have : (40 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (show 40 ≤ 2 * m by omega)
    linarith
  have hcnt_gt : (n : ℝ) < (Nat.count Nat.Prime (2 * m + 1) : ℝ) := by
    have h1 : (n : ℝ) * Real.log (2 * m : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog2m (by positivity : (0 : ℝ) ≤ (n : ℝ))
      linarith
    nlinarith
  have hcnt_nat : n < Nat.count Nat.Prime (2 * m + 1) := by exact_mod_cast hcnt_gt
  have hlt : pr n < 2 * m + 1 := by
    by_contra hge
    push Not at hge
    have hc := Nat.count_monotone Nat.Prime hge
    rw [count_pr] at hc
    omega
  have heq2m : 2 * m = 40 * n * (Nat.log 2 n + 1) := by rw [hm_def]; ring
  omega

private lemma pr_le_real_log (n : ℕ) (hn : 10 ≤ n) :
    (pr n : ℝ) ≤ 80 * (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : (pr n : ℝ) ≤ 40 * (n : ℝ) * (Nat.log 2 n + 1 : ℝ) := by
    have := pr_le_explicit n hn
    exact_mod_cast this
  have hlog2_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hnat : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hR : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hnat
    have hL := Real.log_le_log (by positivity) hR
    rw [Real.log_pow] at hL
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ h2pos]
    exact hL
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogn_gt : (2 : ℝ) < Real.log (n : ℝ) := by
    have h8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
    have h := Real.log_le_log (by norm_num) h8
    have h8eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    linarith
  have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 1.5 * Real.log (n : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsum : (Nat.log 2 n + 1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hn_nn : (0 : ℝ) ≤ 40 * (n : ℝ) := by positivity
  nlinarith

private lemma pr_le_two_pow_half (n : ℕ) (hn : 32 ≤ n) : pr n ≤ 2 ^ (n / 2) := by
  have h1 : pr n ≤ 40 * n * n := by
    have ha := pr_le_explicit n (by omega)
    have hb : Nat.log 2 n + 1 ≤ n := by
      have := Nat.log_lt_self 2 (by omega : n ≠ 0); omega
    calc pr n ≤ 40 * n * (Nat.log 2 n + 1) := ha
      _ ≤ 40 * n * n := Nat.mul_le_mul_left _ hb
  have h2 : ∀ t : ℕ, 32 ≤ t → 40 * t * t ≤ 2 ^ (t / 2) := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases h34 : t < 34
      · interval_cases t <;> norm_num
      · have hprev := ih (t - 2) (by omega) (by omega)
        have hdiv : t / 2 = (t - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        have hstep : 40 * t * t ≤ 2 * (40 * (t - 2) * (t - 2)) := by
          have : (t - 2) + 2 = t := by omega
          nlinarith
        omega
  exact h1.trans (h2 n hn)

/-! ### Part 2: Finiteness of irreducible covering sets of size k -/

private lemma card_filter_modEq_range (L m : ℕ) (hm : 0 < m) (hdvd : m ∣ L) (a : ℤ) :
    ((Finset.range L).filter (fun x : ℕ => Int.ModEq (m : ℤ) (x : ℤ) a)).card = L / m := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left q hm]
  set r : ℕ := (a.emod (m : ℤ)).toNat with hr_def
  have hrem_nn : 0 ≤ a.emod (m : ℤ) := Int.emod_nonneg a (by exact_mod_cast hm.ne')
  have hrem_lt : a.emod (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hm)
  have hr_cast : (r : ℤ) = a.emod (m : ℤ) := Int.toNat_of_nonneg hrem_nn
  have hr_lt : r < m := by omega
  have hset : (Finset.range (m * q)).filter (fun x : ℕ => Int.ModEq (m : ℤ) (x : ℤ) a) =
      (Finset.range q).image (fun j => j * m + r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hmod⟩
      refine ⟨x / m, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hx)
      · have hxmod : ((Nat.mod x m : ℕ) : ℤ) = (x : ℤ).emod (m : ℤ) := (Int.natCast_emod x m).symm
        have heq : (x : ℤ).emod (m : ℤ) = a.emod (m : ℤ) := hmod
        have hxm : Nat.mod x m = r := by omega
        have hdm : m * (x / m) + Nat.mod x m = x := Nat.div_add_mod x m
        linarith
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · nlinarith
      · refine Int.modEq_iff_dvd.mpr ?_
        have hdm : (m : ℤ) * (a / (m : ℤ)) + a.emod (m : ℤ) = a := Int.mul_ediv_add_emod a (m : ℤ)
        refine ⟨a / (m : ℤ) - (j : ℤ), ?_⟩
        push_cast
        linarith
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    dsimp only at h
    have : j₁ * m = j₂ * m := by omega
    exact Nat.eq_of_mul_eq_mul_right hm this

private lemma card_filter_dvd_range (Q L : ℕ) (hL : 0 < L) (hdvd : L ∣ Q) :
    ((Finset.range Q).filter (fun t : ℕ => L ∣ t)).card = Q / L := by
  have h : (Finset.range Q).filter (fun t : ℕ => L ∣ t) =
      (Finset.range Q).filter (fun t : ℕ => Int.ModEq (L : ℤ) (t : ℤ) 0) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ht, h2⟩
      refine ⟨ht, ?_⟩
      rw [Int.ModEq, Int.zero_emod]
      obtain ⟨c, rfl⟩ := h2
      push_cast
      exact Int.mul_emod_right _ _
    · rintro ⟨ht, h2⟩
      refine ⟨ht, ?_⟩
      rw [Int.ModEq, Int.zero_emod] at h2
      have h3 : (L : ℤ) ∣ (t : ℤ) := Int.dvd_of_emod_eq_zero h2
      exact_mod_cast h3
  rw [h]
  exact card_filter_modEq_range Q L hL hdvd 0

private lemma mod_le_card_mul_prod_lt {M : Finset ℕ} (hIrr : IsIrr M) {m₀ : ℕ} (hm₀ : m₀ ∈ M) :
    m₀ ≤ M.card * ∏ m ∈ M.filter (· < m₀), m := by
  set P := M.filter (· < m₀) with hP_def
  set R := M.filter (fun m => m₀ ≤ m) with hR_def
  have hP_sub : P ⊆ M := Finset.filter_subset _ _
  have hP_ne : P ≠ M := by
    intro heq
    have : m₀ ∈ P := heq ▸ hm₀
    rw [hP_def, Finset.mem_filter] at this
    exact lt_irrefl m₀ this.2
  have hnotcov : ¬ IsCov P := hIrr.2 P hP_sub hP_ne
  obtain ⟨hgt1, a, hcov⟩ := hIrr.1
  have hP_gt1 : ∀ m ∈ P, 1 < m := fun m hm => hgt1 m (hP_sub hm)
  have hmiss : ∃ z₀ : ℤ, ∀ m ∈ P, ¬ Int.ModEq (m : ℤ) z₀ (a m) := by
    by_contra hall
    push Not at hall
    exact hnotcov ⟨hP_gt1, a, hall⟩
  obtain ⟨z₀, hz₀⟩ := hmiss
  set L := ∏ m ∈ P, m with hL_def
  set Q := ∏ m ∈ M, m with hQ_def
  have hL_pos : 0 < L := Finset.prod_pos fun m hm => by have := hP_gt1 m hm; omega
  have hQ_pos : 0 < Q := Finset.prod_pos fun m hm => by have := hgt1 m hm; omega
  have hLQ : L ∣ Q := Finset.prod_dvd_prod_of_subset P M id hP_sub
  have hsub_cov : (Finset.range Q).filter (fun t : ℕ => L ∣ t) ⊆
      R.biUnion (fun m => (Finset.range Q).filter (fun t : ℕ => Int.ModEq (m : ℤ) (t : ℤ) (a m - z₀))) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨m, hmM, hmod⟩ := hcov (z₀ + (t : ℤ))
    have hmR : m ∈ R := by
      rw [hR_def, Finset.mem_filter]
      refine ⟨hmM, ?_⟩
      by_contra hlt
      push Not at hlt
      have hmP : m ∈ P := by rw [hP_def, Finset.mem_filter]; exact ⟨hmM, hlt⟩
      have hmL : m ∣ L := Finset.dvd_prod_of_mem id hmP
      have hmt : m ∣ t := dvd_trans hmL ht.2
      have ht0 : Int.ModEq (m : ℤ) (t : ℤ) 0 := by
        rw [Int.ModEq, Int.zero_emod]
        obtain ⟨c, rfl⟩ := hmt
        push_cast
        exact Int.mul_emod_right _ _
      have hsame : Int.ModEq (m : ℤ) (z₀ + (t : ℤ)) z₀ := by
        simpa using (Int.ModEq.refl z₀).add ht0
      exact hz₀ m hmP (hsame.symm.trans hmod)
    rw [Finset.mem_biUnion]
    refine ⟨m, hmR, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨ht.1, ?_⟩
    have hsub := hmod.sub (Int.ModEq.refl z₀)
    simpa [add_sub_cancel_left] using hsub
  have hcard_le : Q / L ≤ ∑ m ∈ R, Q / m := by
    calc Q / L = ((Finset.range Q).filter (fun t : ℕ => L ∣ t)).card :=
          (card_filter_dvd_range Q L hL_pos hLQ).symm
      _ ≤ (R.biUnion (fun m => (Finset.range Q).filter
            (fun t : ℕ => Int.ModEq (m : ℤ) (t : ℤ) (a m - z₀)))).card := Finset.card_le_card hsub_cov
      _ ≤ ∑ m ∈ R, ((Finset.range Q).filter
            (fun t : ℕ => Int.ModEq (m : ℤ) (t : ℤ) (a m - z₀))).card := Finset.card_biUnion_le
      _ = ∑ m ∈ R, Q / m := by
          apply Finset.sum_congr rfl
          intro m hm
          have hmM : m ∈ M := (Finset.mem_filter.mp hm).1
          exact card_filter_modEq_range Q m (by have := hgt1 m hmM; omega)
            (Finset.dvd_prod_of_mem id hmM) (a m - z₀)
  have hsum_le : ∑ m ∈ R, Q / m ≤ R.card * (Q / m₀) := by
    calc ∑ m ∈ R, Q / m ≤ ∑ _m ∈ R, Q / m₀ := by
          apply Finset.sum_le_sum
          intro m hm
          have hm_ge : m₀ ≤ m := (Finset.mem_filter.mp hm).2
          exact Nat.div_le_div_left hm_ge (by have := hgt1 m₀ hm₀; omega)
      _ = R.card * (Q / m₀) := by simp
  have hR_le : R.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hdiv_ineq : Q / L ≤ M.card * (Q / m₀) :=
    hcard_le.trans (hsum_le.trans (Nat.mul_le_mul_right _ hR_le))
  have hm₀Q : m₀ ∣ Q := Finset.dvd_prod_of_mem id hm₀
  have h1 : Q * m₀ ≤ M.card * L * Q := by
    have hmul := Nat.mul_le_mul_right (L * m₀) hdiv_ineq
    have hLHS : Q / L * (L * m₀) = Q * m₀ := by
      rw [← mul_assoc, Nat.div_mul_cancel hLQ]
    have hRHS : M.card * (Q / m₀) * (L * m₀) = M.card * L * Q := by
      calc M.card * (Q / m₀) * (L * m₀) = M.card * L * (Q / m₀ * m₀) := by ring
        _ = M.card * L * Q := by rw [Nat.div_mul_cancel hm₀Q]
    omega
  exact Nat.le_of_mul_le_mul_left (by linarith : Q * m₀ ≤ Q * (M.card * L)) hQ_pos

private lemma isIrr_mem_le_bound {M : Finset ℕ} (hIrr : IsIrr M) :
    ∀ m ∈ M, m ≤ (M.card + 1) ^ (2 ^ (M.filter (· < m)).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hstep := mod_le_card_mul_prod_lt hIrr hm
    set P := M.filter (· < m) with hP_def
    have hprod_le : ∏ x ∈ P, x ≤ (M.card + 1) ^ (2 ^ P.card - 1) := by
      have hcard_lt : ∀ x ∈ P, (M.filter (· < x)).card < P.card := by
        intro x hx
        have hxlt : x < m := (Finset.mem_filter.mp hx).2
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, hx, ?_⟩
          simp
        · intro y hy
          rw [hP_def, Finset.mem_filter]
          rw [Finset.mem_filter] at hy
          exact ⟨hy.1, lt_trans hy.2 hxlt⟩
      have hinj : Set.InjOn (fun x => (M.filter (· < x)).card) (P : Set ℕ) := by
        intro x hx y hy heq
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hltc : (M.filter (· < x)).card < (M.filter (· < y)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hlt⟩, by simp⟩
            · intro z hz
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, lt_trans hz.2 hlt⟩
          omega
        · have hltc : (M.filter (· < y)).card < (M.filter (· < x)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hgt⟩, by simp⟩
            · intro z hz
              simp only [Finset.mem_filter] at hz ⊢
              exact ⟨hz.1, lt_trans hz.2 hgt⟩
          omega
      calc ∏ x ∈ P, x
          ≤ ∏ x ∈ P, (M.card + 1) ^ (2 ^ (M.filter (· < x)).card) := by
            apply Finset.prod_le_prod
            intro x hx
            exact ih x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx).1
        _ = (M.card + 1) ^ (∑ x ∈ P, 2 ^ (M.filter (· < x)).card) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ (M.card + 1) ^ (∑ j ∈ Finset.range P.card, 2 ^ j) := by
            apply Nat.pow_le_pow_right (Nat.succ_pos _)
            rw [← Finset.sum_image (f := fun j => 2 ^ j) (by
              intro x hx y hy h; exact hinj hx hy h)]
            apply Finset.sum_le_sum_of_subset
            intro j hj
            rw [Finset.mem_image] at hj
            obtain ⟨x, hx, rfl⟩ := hj
            rw [Finset.mem_range]
            exact hcard_lt x hx
        _ = (M.card + 1) ^ (2 ^ P.card - 1) := by
            have hgeom : ∑ j ∈ Finset.range P.card, 2 ^ j = 2 ^ P.card - 1 := by
              have h := Nat.geomSum_eq (by norm_num : 2 ≤ 2) P.card
              omega
            rw [hgeom]
    have hpow_ge : 1 ≤ 2 ^ P.card := Nat.one_le_two_pow
    calc m ≤ M.card * ∏ x ∈ P, x := hstep
      _ ≤ (M.card + 1) * (M.card + 1) ^ (2 ^ P.card - 1) :=
        Nat.mul_le_mul (Nat.le_succ _) hprod_le
      _ = (M.card + 1) ^ (2 ^ P.card - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = (M.card + 1) ^ (2 ^ P.card) := by rw [Nat.sub_add_cancel hpow_ge]

private lemma finite_isIrr_card (k : ℕ) : {M : Finset ℕ | IsIrr M ∧ M.card = k}.Finite := by
  set B := (k + 1) ^ (2 ^ k) + 1
  refine ((Finset.range B).powerset.finite_toSet).subset ?_
  intro M hM
  rcases hM with ⟨hIrr, hcard⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro m hm
  rw [Finset.mem_range]
  have h1 := isIrr_mem_le_bound hIrr m hm
  have h2 : (M.filter (· < m)).card ≤ k := hcard ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have h3 : (M.card + 1) ^ (2 ^ (M.filter (· < m)).card) ≤ (k + 1) ^ (2 ^ k) := by
    rw [hcard]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right (by norm_num) h2)
  omega

/-! ### Part 3: The Multi-Stage Irreducible Covering Family -/

private noncomputable def stageQ (a : ℕ) (i : ℕ) : ℕ :=
  2 ^ a * ∏ j ∈ Finset.Ico 1 (i + 1), pr j

private lemma stageQ_zero (a : ℕ) : stageQ a 0 = 2 ^ a := by
  simp [stageQ]

private lemma stageQ_succ (a i : ℕ) : stageQ a (i + 1) = stageQ a i * pr (i + 1) := by
  unfold stageQ
  rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ i + 1)]
  ring

private lemma stageQ_pos (a i : ℕ) : 0 < stageQ a i := by
  unfold stageQ
  exact mul_pos (pow_pos (by norm_num) a) (Finset.prod_pos fun j _ => pr_pos j)

private lemma prime_dvd_finset_prod_iff {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (h | ⟨i, hi, hd⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hd⟩
    · rintro ⟨i, hi, hd⟩
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hi'
      · exact Or.inl hd
      · exact Or.inr ⟨i, hi', hd⟩

private lemma stageQ_coprime_pr (a i : ℕ) : Nat.Coprime (stageQ a i) (pr (i + 1)) := by
  have hp := pr_prime (i + 1)
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  unfold stageQ at hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | hprod
  · have h2' : pr (i + 1) ∣ 2 := hp.dvd_of_dvd_pow h2
    have heq : pr (i + 1) = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2'
    have hgt : 2 < pr (i + 1) := by rw [← pr_zero]; exact pr_strictMono (Nat.succ_pos i)
    omega
  · rw [prime_dvd_finset_prod_iff hp] at hprod
    obtain ⟨j, hj, hdiv⟩ := hprod
    have heq : pr (i + 1) = pr j := (Nat.prime_dvd_prime_iff_eq hp (pr_prime j)).mp hdiv
    have hij : i + 1 = j := pr_strictMono.injective heq
    rw [Finset.mem_Ico] at hj
    omega

private lemma stageQ_dvd_of_le (a : ℕ) {i j : ℕ} (h : i ≤ j) : stageQ a i ∣ stageQ a j := by
  unfold stageQ
  apply Nat.mul_dvd_mul_left
  apply Finset.prod_dvd_prod_of_subset
  intro x hx
  simp only [Finset.mem_Ico] at hx ⊢
  omega

private noncomputable def sqDiv (i : ℕ) : Finset ℕ :=
  (Finset.range i).powerset.image (fun S => ∏ j ∈ S, pr j)

private lemma sqDiv_card (i : ℕ) : (sqDiv i).card = 2 ^ i := by
  unfold sqDiv
  rw [Finset.card_image_of_injOn]
  · simp
  · intro S₁ _ S₂ _ heq
    ext j
    constructor <;> intro hj
    · have hdvd : pr j ∣ ∏ t ∈ S₂, pr t := by
        have h1 : ∏ t ∈ S₁, pr t = ∏ t ∈ S₂, pr t := heq
        rw [← h1]
        exact Finset.dvd_prod_of_mem pr hj
      rw [prime_dvd_finset_prod_iff (pr_prime j)] at hdvd
      obtain ⟨t, ht, hdiv⟩ := hdvd
      have hpeq : pr j = pr t := (Nat.prime_dvd_prime_iff_eq (pr_prime j) (pr_prime t)).mp hdiv
      have hjt : j = t := pr_strictMono.injective hpeq
      exact hjt ▸ ht
    · have hdvd : pr j ∣ ∏ t ∈ S₁, pr t := by
        have h1 : ∏ t ∈ S₁, pr t = ∏ t ∈ S₂, pr t := heq
        rw [h1]
        exact Finset.dvd_prod_of_mem pr hj
      rw [prime_dvd_finset_prod_iff (pr_prime j)] at hdvd
      obtain ⟨t, ht, hdiv⟩ := hdvd
      have hpeq : pr j = pr t := (Nat.prime_dvd_prime_iff_eq (pr_prime j) (pr_prime t)).mp hdiv
      have hjt : j = t := pr_strictMono.injective hpeq
      exact hjt ▸ ht

private lemma sqDiv_dvd_stageQ {a i d : ℕ} (ha : 1 ≤ a) (hi : 1 ≤ i) (hd : d ∈ sqDiv i) :
    d ∣ stageQ a (i - 1) := by
  unfold sqDiv at hd
  rw [Finset.mem_image] at hd
  obtain ⟨S, hS, rfl⟩ := hd
  rw [Finset.mem_powerset] at hS
  have hprod_split : ∏ j ∈ S, pr j =
      (∏ j ∈ S.filter (· = 0), pr j) * (∏ j ∈ S.filter (· ≠ 0), pr j) :=
    (Finset.prod_filter_mul_prod_filter_not S (· = 0) pr).symm
  rw [hprod_split]
  unfold stageQ
  apply Nat.mul_dvd_mul
  · by_cases h0 : 0 ∈ S
    · have hf : S.filter (· = 0) = {0} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      rw [hf, Finset.prod_singleton, pr_zero]
      exact dvd_pow_self 2 (by omega)
    · have hf : S.filter (· = 0) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hx0; exact h0 (hx0 ▸ hx)
      rw [hf, Finset.prod_empty]
      exact one_dvd _
  · apply Finset.prod_dvd_prod_of_subset
    intro j hj
    rw [Finset.mem_filter] at hj
    have hlt : j < i := Finset.mem_range.mp (hS hj.1)
    rw [Finset.mem_Ico]
    omega

private lemma pow2_chain_cover (a : ℕ) (z : ℤ) :
    (∃ u ∈ Finset.Icc 1 a, Int.ModEq ((2 ^ u : ℕ) : ℤ) z ((2 ^ (u - 1) - 1 : ℕ) : ℤ)) ∨
    Int.ModEq ((2 ^ a : ℕ) : ℤ) z (-1) := by
  induction a with
  | zero =>
    right
    simp [Int.ModEq]
  | succ n ih =>
    rcases ih with ⟨u, hu, hmod⟩ | hrem
    · left
      exact ⟨u, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩, hmod⟩
    · have hdiv : ((2 ^ n : ℕ) : ℤ) ∣ z + 1 := by
        have h := hrem.add (Int.ModEq.refl 1)
        simp only [neg_add_cancel] at h
        exact Int.dvd_of_emod_eq_zero (by simpa [Int.ModEq, Int.zero_emod] using h)
      obtain ⟨q, hq⟩ := hdiv
      rcases Int.even_or_odd q with ⟨c, hc⟩ | ⟨c, hc⟩
      · right
        have heq : z + 1 = ((2 ^ (n + 1) : ℕ) : ℤ) * c := by
          rw [hq, hc]; push_cast [pow_succ]; ring
        have hdvd : ((2 ^ (n + 1) : ℕ) : ℤ) ∣ (-1) - z := ⟨-c, by linarith⟩
        exact Int.modEq_iff_dvd.mpr hdvd
      · left
        refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
        have h1le : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hdvd : ((2 ^ (n + 1) : ℕ) : ℤ) ∣ ((2 ^ n - 1 : ℕ) : ℤ) - z := by
          refine ⟨-c, ?_⟩
          have hcast : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
            rw [Nat.cast_sub h1le]; push_cast; rfl
          rw [hcast]
          have hq' : z + 1 = (2 : ℤ) ^ n * (2 * c + 1) := by
            rw [hq, hc]; push_cast; ring
          push_cast [pow_succ]
          linarith
        exact Int.modEq_iff_dvd.mpr (by simpa [Nat.add_sub_cancel] using hdvd)

private lemma exists_crt_int {m n : ℕ} (hcop : Nat.Coprime m n) (a b : ℤ) :
    ∃ x : ℤ, Int.ModEq (m : ℤ) x a ∧ Int.ModEq (n : ℤ) x b := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn
    exact ⟨a, Int.ModEq.refl a, by simp [Int.ModEq]⟩
  by_cases hn : n = 0
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp hcop
    subst hm1
    exact ⟨b, by simp [Int.ModEq], Int.ModEq.refl b⟩
  set ra : ℕ := (a.emod (m : ℤ)).toNat
  set rb : ℕ := (b.emod (n : ℤ)).toNat
  have hra : (ra : ℤ) = a.emod (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hrb : (rb : ℤ) = b.emod (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b (by omega))
  let crt := Nat.chineseRemainder hcop ra rb
  refine ⟨(crt.1 : ℤ), ?_, ?_⟩
  · have h1 : Int.ModEq (m : ℤ) (crt.1 : ℤ) (ra : ℤ) := Int.natCast_modEq_iff.mpr crt.2.1
    exact h1.trans (by rw [hra]; exact Int.mod_modEq a (m : ℤ))
  · have h2 : Int.ModEq (n : ℤ) (crt.1 : ℤ) (rb : ℤ) := Int.natCast_modEq_iff.mpr crt.2.2
    exact h2.trans (by rw [hrb]; exact Int.mod_modEq b (n : ℤ))

private lemma modEq_of_dvd {d m : ℕ} (hd : d ∣ m) {x y : ℤ} (h : Int.ModEq (m : ℤ) x y) :
    Int.ModEq (d : ℤ) x y :=
  h.of_dvd (Int.natCast_dvd_natCast.mpr hd)

private noncomputable def stageModSet (a r : ℕ) (D : ℕ → Finset ℕ) : Finset ℕ :=
  ((Finset.Icc 1 a).image (fun u => 2 ^ u)) ∪
    (Finset.Ico 1 (r + 1)).biUnion (fun i => (D i).image (· * pr i))

private structure ValidChoice (a r : ℕ) (D : ℕ → Finset ℕ) : Prop where
  ha : 1 ≤ a
  hr : 1 ≤ r
  dvd_Q : ∀ i ∈ Finset.Ico 1 (r + 1), ∀ d ∈ D i, d ∣ stageQ a (i - 1)
  card_mid : ∀ i ∈ Finset.Ico 1 r, (D i).card = pr i - 1
  card_top : (D r).card = pr r
  top_has_Q : stageQ a (r - 1) ∈ D r

private lemma mem_stageModSet_gt_one {a r : ℕ} {D : ℕ → Finset ℕ} (hV : ValidChoice a r D)
    {m : ℕ} (hm : m ∈ stageModSet a r D) : 1 < m := by
  unfold stageModSet at hm
  rw [Finset.mem_union] at hm
  rcases hm with h0 | h1
  · rw [Finset.mem_image] at h0
    obtain ⟨u, hu, rfl⟩ := h0
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu1
    omega
  · rw [Finset.mem_biUnion] at h1
    obtain ⟨i, hi, hm'⟩ := h1
    rw [Finset.mem_image] at hm'
    obtain ⟨d, hd, rfl⟩ := hm'
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hV.dvd_Q i hi d hd) (stageQ_pos a (i - 1))
    have hp1 : 1 < pr i := pr_one_lt i
    nlinarith

private lemma stage_disjoint_pr_dvd {a r : ℕ} {D : ℕ → Finset ℕ} (hV : ValidChoice a r D)
    {i j : ℕ} (hi : i ∈ Finset.Ico 1 (r + 1)) (hj : j ∈ Finset.Ico 1 (r + 1))
    {d : ℕ} (hd : d ∈ D j) :
    (pr i ∣ d * pr j ∧ ∀ t ∈ Finset.Ico (i + 1) (r + 1), ¬ pr t ∣ d * pr j) ↔ j = i := by
  constructor
  · rintro ⟨hdvd, hno⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdQ : d * pr j ∣ stageQ a j := by
        have h1 := hV.dvd_Q j hj d hd
        have h2 : stageQ a (j - 1) * pr j = stageQ a j := by
          have : j - 1 + 1 = j := by rw [Finset.mem_Ico] at hj; omega
          conv_rhs => rw [← this, stageQ_succ, this]
        rw [← h2]
        exact Nat.mul_dvd_mul_right h1 (pr j)
      have hi_div : pr i ∣ stageQ a (i - 1) := by
        exact dvd_trans (dvd_trans hdvd hdQ) (stageQ_dvd_of_le a (by omega))
      have hcop := stageQ_coprime_pr a (i - 1)
      have hsucc : i - 1 + 1 = i := by rw [Finset.mem_Ico] at hi; omega
      rw [hsucc] at hcop
      have h1 : pr i ∣ 1 := by
        have := Nat.dvd_gcd hi_div (dvd_refl (pr i))
        rwa [hcop] at this
      have := pr_one_lt i
      have := Nat.le_of_dvd (by norm_num) h1
      omega
    · exact hno j (by rw [Finset.mem_Ico] at hj ⊢; omega) (dvd_mul_left (pr j) d)
  · intro hji
    subst j
    refine ⟨dvd_mul_left (pr i) d, ?_⟩
    intro t ht hdvd
    have hcop := stageQ_coprime_pr a (t - 1)
    have hsucc : t - 1 + 1 = t := by rw [Finset.mem_Ico] at ht; omega
    rw [hsucc] at hcop
    have hdQ : d * pr i ∣ stageQ a i := by
      have h1 := hV.dvd_Q i hi d hd
      have h2 : stageQ a (i - 1) * pr i = stageQ a i := by
        have : i - 1 + 1 = i := by rw [Finset.mem_Ico] at hi; omega
        conv_rhs => rw [← this, stageQ_succ, this]
      rw [← h2]
      exact Nat.mul_dvd_mul_right h1 (pr i)
    have ht_div : pr t ∣ stageQ a (t - 1) :=
      dvd_trans (dvd_trans hdvd hdQ) (stageQ_dvd_of_le a (by rw [Finset.mem_Ico] at ht; omega))
    have h1 : pr t ∣ 1 := by
      have := Nat.dvd_gcd ht_div (dvd_refl (pr t))
      rwa [hcop] at this
    have := pr_one_lt t
    have := Nat.le_of_dvd (by norm_num) h1
    omega

private lemma stage_filter_eq {a r : ℕ} {D : ℕ → Finset ℕ} (hV : ValidChoice a r D)
    {i : ℕ} (hi : i ∈ Finset.Ico 1 (r + 1)) :
    (stageModSet a r D).filter (fun m => pr i ∣ m ∧ ∀ t ∈ Finset.Ico (i + 1) (r + 1), ¬ pr t ∣ m) =
      (D i).image (· * pr i) := by
  ext m
  simp only [Finset.mem_filter, stageModSet, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨(⟨u, _, rfl⟩ | ⟨j, hj, d, hd, rfl⟩), hdvd, hno⟩
    · have h2 : pr i ∣ 2 := (pr_prime i).dvd_of_dvd_pow hdvd
      have heq : pr i = 2 := (Nat.prime_dvd_prime_iff_eq (pr_prime i) Nat.prime_two).mp h2
      have hgt : 2 < pr i := by rw [← pr_zero]; exact pr_strictMono (by rw [Finset.mem_Ico] at hi; omega)
      omega
    · have hji : j = i := (stage_disjoint_pr_dvd hV hi hj hd).mp ⟨hdvd, hno⟩
      subst hji
      exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨Or.inr ⟨i, hi, d, hd, rfl⟩, (stage_disjoint_pr_dvd hV hi hi hd).mpr rfl⟩

private lemma stageModSet_card {a r : ℕ} {D : ℕ → Finset ℕ} (hV : ValidChoice a r D) :
    (stageModSet a r D).card = a + (∑ i ∈ Finset.Ico 1 r, (pr i - 1)) + pr r := by
  unfold stageModSet
  have hdisj0 : Disjoint ((Finset.Icc 1 a).image (fun u => 2 ^ u))
      ((Finset.Ico 1 (r + 1)).biUnion (fun i => (D i).image (· * pr i))) := by
    rw [Finset.disjoint_left]
    intro m hm0 hm1
    rw [Finset.mem_image] at hm0
    obtain ⟨u, _, rfl⟩ := hm0
    rw [Finset.mem_biUnion] at hm1
    obtain ⟨i, hi, hm1'⟩ := hm1
    rw [Finset.mem_image] at hm1'
    obtain ⟨d, _, heq⟩ := hm1'
    have hdiv : pr i ∣ 2 ^ u := ⟨d, by linarith⟩
    have h2 : pr i ∣ 2 := (pr_prime i).dvd_of_dvd_pow hdiv
    have hpeq : pr i = 2 := (Nat.prime_dvd_prime_iff_eq (pr_prime i) Nat.prime_two).mp h2
    have hgt : 2 < pr i := by rw [← pr_zero]; exact pr_strictMono (by rw [Finset.mem_Ico] at hi; omega)
    omega
  rw [Finset.card_union_of_disjoint hdisj0]
  have hcard0 : ((Finset.Icc 1 a).image (fun u => 2 ^ u)).card = a := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 2 ≤ 2))]
    simp
  have hpw : Set.PairwiseDisjoint (Finset.Ico 1 (r + 1) : Set ℕ) (fun i => (D i).image (· * pr i)) := by
    intro i hi j hj hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hmi hmj
    rw [Finset.mem_image] at hmi hmj
    obtain ⟨d₁, hd₁, rfl⟩ := hmi
    obtain ⟨d₂, hd₂, heq⟩ := hmj
    have h1 := (stage_disjoint_pr_dvd hV hi hi hd₁).mpr rfl
    rw [← heq] at h1
    have hji := (stage_disjoint_pr_dvd hV hi hj hd₂).mp h1
    exact hne hji.symm
  rw [hcard0, Finset.card_biUnion hpw]
  have hsum_eq : ∑ i ∈ Finset.Ico 1 (r + 1), ((D i).image (· * pr i)).card =
      (∑ i ∈ Finset.Ico 1 r, (pr i - 1)) + pr r := by
    rw [Finset.sum_Ico_succ_top hV.hr]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos i).ne')]
      exact hV.card_mid i hi
    · rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos r).ne')]
      exact hV.card_top
  rw [hsum_eq, add_assoc]

private lemma stageModSet_isCov {a r : ℕ} {D : ℕ → Finset ℕ} (hV : ValidChoice a r D) :
    IsCov (stageModSet a r D) := by
  classical
  refine ⟨fun m hm => mem_stageModSet_gt_one hV hm, ?_⟩
  -- Build a sequence of target uncovered residues R_i mod stageQ a i:
  -- R_0 = -1 (mod 2^a); R_i ≡ R_{i-1} (mod stageQ a (i-1)) and R_i ≡ 0 (mod pr i).
  -- Actually, even simpler: take R_i = -1 (mod 2^a) AND R_i ≡ 0 (mod pr j) for 1 ≤ j ≤ i!
  -- By CRT, there exists ONE global integer R_glob with R_glob ≡ -1 (mod 2^a) and
  -- R_glob ≡ 0 (mod ∏_{j=1}^{r-1} pr j)!
  have hcop_glob : Nat.Coprime (2 ^ a) (∏ j ∈ Finset.Ico 1 r, pr j) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro j hj
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro hdvd
    have heq : 2 = pr j := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr_prime j)).mp hdvd
    have hgt : 2 < pr j := by rw [← pr_zero]; exact pr_strictMono (by rw [Finset.mem_Ico] at hj; omega)
    omega
  obtain ⟨R, hR2, hRodd⟩ := exists_crt_int hcop_glob (-1) 0
  have hR_pr : ∀ j ∈ Finset.Ico 1 r, Int.ModEq (pr j : ℤ) R 0 := fun j hj =>
    modEq_of_dvd (Finset.dvd_prod_of_mem pr hj) hRodd
  -- For each i ∈ Ico 1 (r+1), pick a bijection between D i and its residues mod pr i:
  -- for i < r: Finset.Ico 1 (pr i); for i = r: Finset.range (pr r).
  have hbij_mid : ∀ i ∈ Finset.Ico 1 r, ∃ f : ℕ → ℕ,
      (∀ res ∈ Finset.Ico 1 (pr i), ∃ d ∈ D i, f d = res) := by
    intro i hi
    have hcard : (D i).card = (Finset.Ico 1 (pr i)).card := by
      rw [hV.card_mid i hi, Nat.card_Ico]
    let e := Finset.equivOfCardEq hcard
    refine ⟨fun d => if h : d ∈ D i then (e ⟨d, h⟩).1 else 0, ?_⟩
    intro res hres
    refine ⟨(e.symm ⟨res, hres⟩).1, (e.symm ⟨res, hres⟩).2, ?_⟩
    simp
  have hbij_top : ∃ f : ℕ → ℕ, ∀ res ∈ Finset.range (pr r), ∃ d ∈ D r, f d = res := by
    have hcard : (D r).card = (Finset.range (pr r)).card := by
      rw [hV.card_top, Finset.card_range]
    let e := Finset.equivOfCardEq hcard
    refine ⟨fun d => if h : d ∈ D r then (e ⟨d, h⟩).1 else 0, ?_⟩
    intro res hres
    refine ⟨(e.symm ⟨res, hres⟩).1, (e.symm ⟨res, hres⟩).2, ?_⟩
    simp
  choose fmid hfmid using hbij_mid
  obtain ⟨ftop, hftop⟩ := hbij_top
  -- Define residue function a_fn on all moduli:
  have hmod_res : ∀ (i d : ℕ) (hi : i ∈ Finset.Ico 1 (r + 1)), d ∈ D i →
      ∃ x : ℤ, Int.ModEq (d : ℤ) x R ∧
        Int.ModEq (pr i : ℤ) x (if hlt : i < r then (fmid i (by rw [Finset.mem_Ico] at hi ⊢; omega) d : ℤ) else (ftop d : ℤ)) := by
    intro i d hi hd
    have hcop : Nat.Coprime d (pr i) := by
      have hdQ := hV.dvd_Q i hi d hd
      have hcopQ := stageQ_coprime_pr a (i - 1)
      have hsucc : i - 1 + 1 = i := by rw [Finset.mem_Ico] at hi; omega
      rw [hsucc] at hcopQ
      exact Nat.Coprime.coprime_dvd_left hdQ hcopQ
    exact exists_crt_int hcop R _
  -- Assign a(m) uniquely by checking which stage m belongs to:
  let a_fn : ℕ → ℤ := fun m =>
    if h2 : ∃ u ∈ Finset.Icc 1 a, 2 ^ u = m then
      ((2 ^ (h2.choose - 1) - 1 : ℕ) : ℤ)
    else if hs : ∃ i ∈ Finset.Ico 1 (r + 1), ∃ d ∈ D i, d * pr i = m then
      (hmod_res hs.choose hs.choose_spec.2.choose hs.choose_spec.1 hs.choose_spec.2.choose_spec.1).choose
    else 0
  refine ⟨a_fn, ?_⟩
  intro z
  -- Check Stage 0 first:
  rcases pow2_chain_cover a z with ⟨u, hu, hmodu⟩ | hz2
  · refine ⟨2 ^ u, ?_, ?_⟩
    · unfold stageModSet
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
    · have hex : ∃ u' ∈ Finset.Icc 1 a, 2 ^ u' = 2 ^ u := ⟨u, hu, rfl⟩
      have hval : a_fn (2 ^ u) = ((2 ^ (u - 1) - 1 : ℕ) : ℤ) := by
        dsimp only [a_fn]
        simp only [hex, ↓reduceDIte]
        have hu_eq : hex.choose = u :=
          Nat.pow_right_injective (by norm_num : 2 ≤ 2) hex.choose_spec.2
        rw [hu_eq]
      rw [hval]
      exact hmodu
  · -- z ≡ -1 (mod 2^a), i.e., z ≡ R (mod stageQ a 0)
    have hzR0 : Int.ModEq (stageQ a 0 : ℤ) z R := by
      rw [stageQ_zero]
      exact hz2.trans hR2.symm
    -- Find first stage i ∈ Ico 1 r where z ≢ 0 (mod pr i), or else z ≡ R (mod stageQ a (r-1))
    by_cases hall : ∀ i ∈ Finset.Ico 1 r, Int.ModEq (pr i : ℤ) z 0
    · -- z ≡ R (mod stageQ a (r - 1))
      have hzR_top : Int.ModEq (stageQ a (r - 1) : ℤ) z R := by
        have hrec : ∀ t ≤ r - 1, Int.ModEq (stageQ a t : ℤ) z R := by
          intro t ht
          induction t with
          | zero => exact hzR0
          | succ s ih =>
            rw [stageQ_succ, Nat.cast_mul]
            have h1 := ih (by omega)
            have h2 : Int.ModEq (pr (s + 1) : ℤ) z R :=
              (hall (s + 1) (by rw [Finset.mem_Ico]; omega)).trans
                (hR_pr (s + 1) (by rw [Finset.mem_Ico]; omega)).symm
            exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using stageQ_coprime_pr a s)).mp ⟨h1, h2⟩
        exact hrec (r - 1) le_rfl
      set res := (z.emod (pr r : ℤ)).toNat with hres_def
      have hres_cast : (res : ℤ) = z.emod (pr r : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast (pr_pos r).ne'))
      have hres_lt : res < pr r := by
        have hlt_int : (res : ℤ) < (pr r : ℤ) := by
          rw [hres_cast]
          exact Int.emod_lt_of_pos z (Nat.cast_pos.mpr (pr_pos r))
        exact_mod_cast hlt_int
      obtain ⟨d, hd, hfd⟩ := hftop res (Finset.mem_range.mpr hres_lt)
      have hr_mem : r ∈ Finset.Ico 1 (r + 1) := Finset.mem_Ico.mpr ⟨hV.hr, Nat.lt_succ_self r⟩
      refine ⟨d * pr r, ?_, ?_⟩
      · unfold stageModSet
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_image_of_mem _ hd⟩)
      · have hnot2 : ¬ ∃ u ∈ Finset.Icc 1 a, 2 ^ u = d * pr r := by
          rintro ⟨u, _, heq⟩
          have hdiv : pr r ∣ 2 ^ u := ⟨d, by linarith⟩
          have h2 : pr r ∣ 2 := (pr_prime r).dvd_of_dvd_pow hdiv
          have hpeq : pr r = 2 := (Nat.prime_dvd_prime_iff_eq (pr_prime r) Nat.prime_two).mp h2
          have hgt : 2 < pr r := by rw [← pr_zero]; exact pr_strictMono hV.hr
          omega
        have hs : ∃ i ∈ Finset.Ico 1 (r + 1), ∃ d' ∈ D i, d' * pr i = d * pr r :=
          ⟨r, hr_mem, d, hd, rfl⟩
        have hcho_i : hs.choose = r := by
          have hspec := hs.choose_spec
          have h1 := (stage_disjoint_pr_dvd hV hr_mem hr_mem hd).mpr rfl
          rw [← hspec.2.choose_spec.2] at h1
          exact (stage_disjoint_pr_dvd hV hr_mem hspec.1 hspec.2.choose_spec.1).mp h1
        have hcho_d : hs.choose_spec.2.choose = d := by
          set d' := hs.choose_spec.2.choose
          have heq0 : d' * pr hs.choose = d * pr r := hs.choose_spec.2.choose_spec.2
          rw [hcho_i] at heq0
          exact mul_right_cancel₀ (pr_pos r).ne' heq0
        set i' := hs.choose
        set d' := hs.choose_spec.2.choose
        set x_val := (hmod_res i' d' hs.choose_spec.1 hs.choose_spec.2.choose_spec.1).choose
        have hval : a_fn (d * pr r) = x_val := by
          dsimp only [a_fn, x_val, i', d']
          simp only [hnot2, hs, ↓reduceDIte]
        have hprop : Int.ModEq (d' : ℤ) x_val R ∧
            Int.ModEq (pr i' : ℤ) x_val
              (if hlt : i' < r then (fmid i' (by rw [Finset.mem_Ico] at *; have := hs.choose_spec.1; rw [Finset.mem_Ico] at this; omega) d' : ℤ) else (ftop d' : ℤ)) :=
          (hmod_res i' d' hs.choose_spec.1 hs.choose_spec.2.choose_spec.1).choose_spec
        rw [hval]
        have hprop_d : Int.ModEq (d : ℤ) x_val R := by
          have h1 := hprop.1
          rw [hcho_d] at h1
          exact h1
        have hprop_p : Int.ModEq (pr r : ℤ) x_val (res : ℤ) := by
          have hp2 := hprop.2
          have hnotlt : ¬ i' < r := by omega
          simp only [hnotlt, ↓reduceDIte] at hp2
          rw [hcho_i, hcho_d, hfd] at hp2
          exact hp2
        have hz_d : Int.ModEq (d : ℤ) z R := modEq_of_dvd (hV.dvd_Q r hr_mem d hd) hzR_top
        have hz_p : Int.ModEq (pr r : ℤ) z (res : ℤ) := by
          rw [hres_cast]; exact (Int.mod_modEq z (pr r : ℤ)).symm
        have hcop_dp : Nat.Coprime d (pr r) := by
          have hcopQ := stageQ_coprime_pr a (r - 1)
          have hsucc : r - 1 + 1 = r := by have := hV.hr; omega
          rw [hsucc] at hcopQ
          exact Nat.Coprime.coprime_dvd_left (hV.dvd_Q r hr_mem d hd) hcopQ
        rw [Nat.cast_mul]
        exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop_dp)).mp ⟨hz_d.trans hprop_d.symm, hz_p.trans hprop_p.symm⟩
    · -- Some i ∈ Ico 1 r has ¬ Int.ModEq (pr i) z 0; pick the least such i
      push Not at hall
      let bad := (Finset.Ico 1 r).filter (fun i => ¬ Int.ModEq (pr i : ℤ) z 0)
      have hbad_ne : bad.Nonempty := by
        obtain ⟨i, hi, hni⟩ := hall
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hni⟩⟩
      set i := bad.min' hbad_ne with hi_def
      have hi_mem_bad : i ∈ bad := Finset.min'_mem bad hbad_ne
      have hi_ico : i ∈ Finset.Ico 1 r := (Finset.mem_filter.mp hi_mem_bad).1
      have hi_not0 : ¬ Int.ModEq (pr i : ℤ) z 0 := (Finset.mem_filter.mp hi_mem_bad).2
      have hi_lt : i < r := (Finset.mem_Ico.mp hi_ico).2
      have hi_ge1 : 1 ≤ i := (Finset.mem_Ico.mp hi_ico).1
      have hprev_all : ∀ j ∈ Finset.Ico 1 i, Int.ModEq (pr j : ℤ) z 0 := by
        intro j hj
        by_contra hnj
        have hj_bad : j ∈ bad := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, lt_trans (Finset.mem_Ico.mp hj).2 hi_lt⟩, hnj⟩
        have hle := Finset.min'_le bad j hj_bad
        have := (Finset.mem_Ico.mp hj).2
        omega
      have hzR_prev : Int.ModEq (stageQ a (i - 1) : ℤ) z R := by
        have hrec : ∀ t ≤ i - 1, Int.ModEq (stageQ a t : ℤ) z R := by
          intro t ht
          induction t with
          | zero => exact hzR0
          | succ s ih =>
            rw [stageQ_succ, Nat.cast_mul]
            have h1 := ih (by omega)
            have h2 : Int.ModEq (pr (s + 1) : ℤ) z R :=
              (hprev_all (s + 1) (by rw [Finset.mem_Ico]; omega)).trans
                (hR_pr (s + 1) (by rw [Finset.mem_Ico]; omega)).symm
            exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using stageQ_coprime_pr a s)).mp ⟨h1, h2⟩
        exact hrec (i - 1) le_rfl
      set res := (z.emod (pr i : ℤ)).toNat with hres_def
      have hres_cast : (res : ℤ) = z.emod (pr i : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast (pr_pos i).ne'))
      have hres_lt : res < pr i := by
        have hlt_int : (res : ℤ) < (pr i : ℤ) := by
          rw [hres_cast]
          exact Int.emod_lt_of_pos z (Nat.cast_pos.mpr (pr_pos i))
        exact_mod_cast hlt_int
      have hres_ge1 : 1 ≤ res := by
        by_contra h0
        have hr0 : res = 0 := by omega
        apply hi_not0
        change z.emod (pr i : ℤ) = (0 : ℤ).emod (pr i : ℤ)
        rw [← hres_cast, hr0]
        exact (Int.zero_emod (pr i : ℤ)).symm
      obtain ⟨d, hd, hfd⟩ := hfmid i hi_ico res (Finset.mem_Ico.mpr ⟨hres_ge1, hres_lt⟩)
      have hi_mem : i ∈ Finset.Ico 1 (r + 1) := Finset.mem_Ico.mpr ⟨hi_ge1, by omega⟩
      refine ⟨d * pr i, ?_, ?_⟩
      · unfold stageModSet
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_mem, Finset.mem_image_of_mem _ hd⟩)
      · have hnot2 : ¬ ∃ u ∈ Finset.Icc 1 a, 2 ^ u = d * pr i := by
          rintro ⟨u, _, heq⟩
          have hdiv : pr i ∣ 2 ^ u := ⟨d, by linarith⟩
          have h2 : pr i ∣ 2 := (pr_prime i).dvd_of_dvd_pow hdiv
          have hpeq : pr i = 2 := (Nat.prime_dvd_prime_iff_eq (pr_prime i) Nat.prime_two).mp h2
          have hgt : 2 < pr i := by rw [← pr_zero]; exact pr_strictMono hi_ge1
          omega
        have hs : ∃ i' ∈ Finset.Ico 1 (r + 1), ∃ d' ∈ D i', d' * pr i' = d * pr i :=
          ⟨i, hi_mem, d, hd, rfl⟩
        have hcho_i : hs.choose = i := by
          have hspec := hs.choose_spec
          have h1 := (stage_disjoint_pr_dvd hV hi_mem hi_mem hd).mpr rfl
          rw [← hspec.2.choose_spec.2] at h1
          exact (stage_disjoint_pr_dvd hV hi_mem hspec.1 hspec.2.choose_spec.1).mp h1
        have hcho_d : hs.choose_spec.2.choose = d := by
          set d' := hs.choose_spec.2.choose
          have heq0 : d' * pr hs.choose = d * pr i := hs.choose_spec.2.choose_spec.2
          rw [hcho_i] at heq0
          exact mul_right_cancel₀ (pr_pos i).ne' heq0
        set i' := hs.choose
        set d' := hs.choose_spec.2.choose
        set x_val := (hmod_res i' d' hs.choose_spec.1 hs.choose_spec.2.choose_spec.1).choose
        have hval : a_fn (d * pr i) = x_val := by
          dsimp only [a_fn, x_val, i', d']
          simp only [hnot2, hs, ↓reduceDIte]
        have hprop : Int.ModEq (d' : ℤ) x_val R ∧
            Int.ModEq (pr i' : ℤ) x_val
              (if hlt : i' < r then (fmid i' (by have := hs.choose_spec.1; rw [Finset.mem_Ico] at this ⊢; omega) d' : ℤ) else (ftop d' : ℤ)) :=
          (hmod_res i' d' hs.choose_spec.1 hs.choose_spec.2.choose_spec.1).choose_spec
        rw [hval]
        have hprop_d : Int.ModEq (d : ℤ) x_val R := by
          have h1 := hprop.1
          rw [hcho_d] at h1
          exact h1
        have hprop_p : Int.ModEq (pr i : ℤ) x_val (res : ℤ) := by
          have hp2 := hprop.2
          have hlt' : i' < r := by omega
          simp only [hlt', ↓reduceDIte] at hp2
          have hf_eq : ∀ (i₁ d₁ : ℕ) (h₁ : i₁ ∈ Finset.Ico 1 r), i₁ = i → d₁ = d → fmid i₁ h₁ d₁ = res := by
            rintro _ _ _ rfl rfl
            exact hfd
          rw [hf_eq i' d' _ hcho_i hcho_d, hcho_i] at hp2
          exact hp2
        have hz_d : Int.ModEq (d : ℤ) z R := modEq_of_dvd (hV.dvd_Q i hi_mem d hd) hzR_prev
        have hz_p : Int.ModEq (pr i : ℤ) z (res : ℤ) := by
          rw [hres_cast]; exact (Int.mod_modEq z (pr i : ℤ)).symm
        have hcop_dp : Nat.Coprime d (pr i) := by
          have hcopQ := stageQ_coprime_pr a (i - 1)
          have hsucc : i - 1 + 1 = i := by omega
          rw [hsucc] at hcopQ
          exact Nat.Coprime.coprime_dvd_left (hV.dvd_Q i hi_mem d hd) hcopQ
        rw [Nat.cast_mul]
        exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop_dp)).mp ⟨hz_d.trans hprop_d.symm, hz_p.trans hprop_p.symm⟩

private lemma exists_avoid_mod_pr {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (b : ℕ → ℤ)
    (hcard : S.card < p) :
    ∃ c : ℤ, ∀ m ∈ S, ¬ Int.ModEq (p : ℤ) c (b m) := by
  classical
  let used := S.image (fun m => ((b m).emod (p : ℤ)).toNat)
  have hsub : used ⊆ Finset.range p := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨m, _, rfl⟩ := hx
    rw [Finset.mem_range]
    have hnn := Int.emod_nonneg (b m) (Nat.cast_ne_zero.mpr hp.ne')
    have hlt := Int.emod_lt_of_pos (b m) (Nat.cast_pos.mpr hp)
    have hcast : (((b m).emod (p : ℤ)).toNat : ℤ) = (b m).emod (p : ℤ) := Int.toNat_of_nonneg hnn
    exact Int.ofNat_lt.mp (by rw [hcast]; exact hlt)
  have hlt : used.card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hcard
  have hne : ((Finset.range p) \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_eq := Finset.card_sdiff_of_subset hsub
    rw [hemp, Finset.card_empty] at hcard_eq
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_range] at hc
  refine ⟨(c : ℤ), fun m hm hmod => hc.2 ?_⟩
  rw [Finset.mem_image]
  refine ⟨m, hm, ?_⟩
  have h1 : (c : ℤ).emod (p : ℤ) = (c : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (b m).emod (p : ℤ) = (c : ℤ) := by rw [← h1]; exact hmod.symm
  rw [h2]; simp

private lemma exists_two_avoid_mod_pr {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (b : ℕ → ℤ)
    (hcard : S.card + 2 ≤ p) :
    ∃ c₁ c₂ : ℤ, ¬ Int.ModEq (p : ℤ) c₁ c₂ ∧
      (∀ m ∈ S, ¬ Int.ModEq (p : ℤ) c₁ (b m)) ∧
      (∀ m ∈ S, ¬ Int.ModEq (p : ℤ) c₂ (b m)) := by
  classical
  let used := S.image (fun m => ((b m).emod (p : ℤ)).toNat)
  have hsub : used ⊆ Finset.range p := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨m, _, rfl⟩ := hx
    rw [Finset.mem_range]
    have hnn := Int.emod_nonneg (b m) (Nat.cast_ne_zero.mpr hp.ne')
    have hlt := Int.emod_lt_of_pos (b m) (Nat.cast_pos.mpr hp)
    have hcast : (((b m).emod (p : ℤ)).toNat : ℤ) = (b m).emod (p : ℤ) := Int.toNat_of_nonneg hnn
    exact Int.ofNat_lt.mp (by rw [hcast]; exact hlt)
  have hge2 : 2 ≤ ((Finset.range p) \ used).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have hule : used.card ≤ S.card := Finset.card_image_le
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.range p) \ used).card)
  rw [Finset.mem_sdiff, Finset.mem_range] at hc₁ hc₂
  refine ⟨(c₁ : ℤ), (c₂ : ℤ), ?_, ?_, ?_⟩
  · intro hmod
    have h1 : (c₁ : ℤ).emod (p : ℤ) = (c₁ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (c₂ : ℤ).emod (p : ℤ) = (c₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have : (c₁ : ℤ) = (c₂ : ℤ) := by rw [← h1, ← h2]; exact hmod
    exact hne (by omega)
  · intro m hm hmod
    apply hc₁.2
    rw [Finset.mem_image]
    refine ⟨m, hm, ?_⟩
    have h1 : (c₁ : ℤ).emod (p : ℤ) = (c₁ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (b m).emod (p : ℤ) = (c₁ : ℤ) := by rw [← h1]; exact hmod.symm
    rw [h2]; simp
  · intro m hm hmod
    apply hc₂.2
    rw [Finset.mem_image]
    refine ⟨m, hm, ?_⟩
    have h1 : (c₂ : ℤ).emod (p : ℤ) = (c₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (b m).emod (p : ℤ) = (c₂ : ℤ) := by rw [← h1]; exact hmod.symm
    rw [h2]; simp

private lemma pow2_sum_sub (a : ℕ) : ∑ u ∈ Finset.Icc 1 a, 2 ^ (a - u) = 2 ^ a - 1 := by
  have hbij : ∑ u ∈ Finset.Icc 1 a, 2 ^ (a - u) = ∑ j ∈ Finset.range a, 2 ^ j := by
    apply Finset.sum_nbij (fun u => a - u)
    · intro u hu; rw [Finset.mem_Icc] at hu; rw [Finset.mem_range]; omega
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hu₁ hu₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨a - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro u _; rfl
  rw [hbij]
  have h := Nat.geomSum_eq (by norm_num : 2 ≤ 2) a
  omega

private lemma stage0_uncovered_one (a : ℕ) (b : ℕ → ℤ) :
    ∃ R : ℤ, ∀ u ∈ Finset.Icc 1 a, ¬ Int.ModEq ((2 ^ u : ℕ) : ℤ) R (b (2 ^ u)) := by
  classical
  let cov := (Finset.Icc 1 a).biUnion (fun u =>
    (Finset.range (2 ^ a)).filter (fun x : ℕ => Int.ModEq ((2 ^ u : ℕ) : ℤ) (x : ℤ) (b (2 ^ u))))
  have hcard : cov.card ≤ 2 ^ a - 1 := by
    calc cov.card ≤ ∑ u ∈ Finset.Icc 1 a, ((Finset.range (2 ^ a)).filter
            (fun x : ℕ => Int.ModEq ((2 ^ u : ℕ) : ℤ) (x : ℤ) (b (2 ^ u)))).card := Finset.card_biUnion_le
      _ = ∑ u ∈ Finset.Icc 1 a, 2 ^ a / 2 ^ u := by
          apply Finset.sum_congr rfl
          intro u hu
          have hua := (Finset.mem_Icc.mp hu).2
          exact card_filter_modEq_range (2 ^ a) (2 ^ u) (pow_pos (by norm_num) u)
            (Nat.pow_dvd_pow 2 hua) (b (2 ^ u))
      _ = ∑ u ∈ Finset.Icc 1 a, 2 ^ (a - u) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Nat.pow_div (Finset.mem_Icc.mp hu).2 (by norm_num)]
      _ = 2 ^ a - 1 := pow2_sum_sub a
  have hsub : cov ⊆ Finset.range (2 ^ a) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨u, _, hx'⟩ := hx
    exact (Finset.mem_filter.mp hx').1
  have hpos : 1 ≤ ((Finset.range (2 ^ a)) \ cov).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have := Nat.one_le_two_pow (n := a)
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < ((Finset.range (2 ^ a)) \ cov).card by omega)
  rw [Finset.mem_sdiff] at hr
  refine ⟨(r : ℤ), fun u hu hmod => hr.2 ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨u, hu, Finset.mem_filter.mpr ⟨hr.1, hmod⟩⟩

private lemma stage0_erase_uncovered_two (a s : ℕ) (hs : s ∈ Finset.Icc 1 a) (b : ℕ → ℤ) :
    ∃ R₁ R₂ : ℤ, ¬ Int.ModEq ((2 ^ a : ℕ) : ℤ) R₁ R₂ ∧
      (∀ u ∈ (Finset.Icc 1 a).erase s, ¬ Int.ModEq ((2 ^ u : ℕ) : ℤ) R₁ (b (2 ^ u))) ∧
      (∀ u ∈ (Finset.Icc 1 a).erase s, ¬ Int.ModEq ((2 ^ u : ℕ) : ℤ) R₂ (b (2 ^ u))) := by
  classical
  let A := (Finset.Icc 1 a).erase s
  let cov := A.biUnion (fun u =>
    (Finset.range (2 ^ a)).filter (fun x : ℕ => Int.ModEq ((2 ^ u : ℕ) : ℤ) (x : ℤ) (b (2 ^ u))))
  have hcard : cov.card ≤ 2 ^ a - 2 := by
    have hsum_er : ∑ u ∈ A, 2 ^ (a - u) + 2 ^ (a - s) = 2 ^ a - 1 := by
      rw [← pow2_sum_sub a]
      exact Finset.sum_erase_add _ _ hs
    have h1 : 1 ≤ 2 ^ (a - s) := Nat.one_le_two_pow
    calc cov.card ≤ ∑ u ∈ A, ((Finset.range (2 ^ a)).filter
            (fun x : ℕ => Int.ModEq ((2 ^ u : ℕ) : ℤ) (x : ℤ) (b (2 ^ u)))).card := Finset.card_biUnion_le
      _ = ∑ u ∈ A, 2 ^ (a - u) := by
          apply Finset.sum_congr rfl
          intro u hu
          have hua := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hu)).2
          rw [card_filter_modEq_range (2 ^ a) (2 ^ u) (pow_pos (by norm_num) u)
            (Nat.pow_dvd_pow 2 hua) (b (2 ^ u)), Nat.pow_div hua (by norm_num)]
      _ ≤ 2 ^ a - 2 := by omega
  have hsub : cov ⊆ Finset.range (2 ^ a) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨u, _, hx'⟩ := hx
    exact (Finset.mem_filter.mp hx').1
  have h2a : 2 ≤ 2 ^ a := by
    have ha1 : 1 ≤ a := by have := Finset.mem_Icc.mp hs; omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
  have hge2 : 2 ≤ ((Finset.range (2 ^ a)) \ cov).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.range (2 ^ a)) \ cov).card)
  rw [Finset.mem_sdiff, Finset.mem_range] at hr₁ hr₂
  refine ⟨(r₁ : ℤ), (r₂ : ℤ), ?_, ?_, ?_⟩
  · intro hmod
    have h1 : (r₁ : ℤ).emod ((2 ^ a : ℕ) : ℤ) = (r₁ : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr₁.1)
    have h2 : (r₂ : ℤ).emod ((2 ^ a : ℕ) : ℤ) = (r₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr₂.1)
    have : (r₁ : ℤ) = (r₂ : ℤ) := by rw [← h1, ← h2]; exact hmod
    exact hne (by omega)
  · intro u hu hmod
    apply hr₁.2
    rw [Finset.mem_biUnion]
    exact ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₁.1, hmod⟩⟩
  · intro u hu hmod
    apply hr₂.2
    rw [Finset.mem_biUnion]
    exact ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₂.1, hmod⟩⟩

private lemma lift_one_stage {a : ℕ} {D : ℕ → Finset ℕ} {r : ℕ} (hV : ValidChoice a r D)
    {t : ℕ} (_ht : t < r) (N : Finset ℕ) (hN : N ⊆ stageModSet a r D)
    (b : ℕ → ℤ)
    (hcard_next : (N ∩ (D (t + 1)).image (· * pr (t + 1))).card < pr (t + 1))
    (R : ℤ)
    (hmiss : ∀ m ∈ N, m ∣ stageQ a t → ¬ Int.ModEq (m : ℤ) R (b m)) :
    ∃ R' : ℤ, Int.ModEq (stageQ a t : ℤ) R' R ∧
      ∀ m ∈ N, m ∣ stageQ a (t + 1) → ¬ Int.ModEq (m : ℤ) R' (b m) := by
  let S := N ∩ (D (t + 1)).image (· * pr (t + 1))
  obtain ⟨c, hc⟩ := exists_avoid_mod_pr (pr_pos (t + 1)) S b hcard_next
  obtain ⟨R', hR'Q, hR'p⟩ := exists_crt_int (stageQ_coprime_pr a t) R c
  refine ⟨R', hR'Q, ?_⟩
  intro m hmN hmQ hmod
  -- Every m ∈ stageModSet a r D dividing stageQ a (t + 1) either divides stageQ a t or is in stage (t + 1)
  have hmM := hN hmN
  unfold stageModSet at hmM
  rw [Finset.mem_union] at hmM
  rcases hmM with h0 | h1
  · rw [Finset.mem_image] at h0
    obtain ⟨u, hu, rfl⟩ := h0
    have hd : 2 ^ u ∣ stageQ a t := dvd_trans (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hu).2)
      (by rw [← stageQ_zero]; exact stageQ_dvd_of_le a (Nat.zero_le t))
    exact hmiss (2 ^ u) hmN hd ((modEq_of_dvd hd hR'Q).symm.trans hmod)
  · rw [Finset.mem_biUnion] at h1
    obtain ⟨j, hj, hm'⟩ := h1
    rw [Finset.mem_image] at hm'
    obtain ⟨d, hd, rfl⟩ := hm'
    by_cases hjt : j ≤ t
    · have hdiv_t : d * pr j ∣ stageQ a t := by
        have h1' := hV.dvd_Q j hj d hd
        have h2' : stageQ a (j - 1) * pr j = stageQ a j := by
          have : j - 1 + 1 = j := by rw [Finset.mem_Ico] at hj; omega
          conv_rhs => rw [← this, stageQ_succ, this]
        exact dvd_trans (h2' ▸ Nat.mul_dvd_mul_right h1' (pr j)) (stageQ_dvd_of_le a hjt)
      exact hmiss (d * pr j) hmN hdiv_t ((modEq_of_dvd hdiv_t hR'Q).symm.trans hmod)
    · by_cases hjeq : j = t + 1
      · subst hjeq
        have hmS : d * pr (t + 1) ∈ S :=
          Finset.mem_inter.mpr ⟨hmN, Finset.mem_image_of_mem _ hd⟩
        have hmodp : Int.ModEq (pr (t + 1) : ℤ) R' (b (d * pr (t + 1))) :=
          modEq_of_dvd (dvd_mul_left (pr (t + 1)) d) hmod
        exact hc (d * pr (t + 1)) hmS (hR'p.symm.trans hmodp)
      · -- Impossible: j > t + 1 means pr j ∣ stageQ a (t + 1), contradicting coprimality
        have hgt : t + 1 < j := by omega
        have hp_dvd : pr j ∣ stageQ a (j - 1) :=
          dvd_trans (dvd_trans (dvd_mul_left (pr j) d) hmQ) (stageQ_dvd_of_le a (by omega))
        have hcop := stageQ_coprime_pr a (j - 1)
        have hsucc : j - 1 + 1 = j := by rw [Finset.mem_Ico] at hj; omega
        rw [hsucc] at hcop
        have h1' : pr j ∣ 1 := by
          have := Nat.dvd_gcd hp_dvd (dvd_refl (pr j))
          rwa [hcop] at this
        have := pr_one_lt j
        have := Nat.le_of_dvd (by norm_num) h1'
        omega

private lemma stageModSet_isIrr {a r : ℕ} {D : ℕ → Finset ℕ} (hV : ValidChoice a r D) :
    IsIrr (stageModSet a r D) := by
  classical
  refine ⟨stageModSet_isCov hV, ?_⟩
  intro N hNsub hNne hNcov
  -- Pick some m₀ ∈ stageModSet a r D \ N
  have hdiff : (stageModSet a r D \ N).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub2 : stageModSet a r D ⊆ N := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact hNne (Finset.Subset.antisymm hNsub hsub2)
  obtain ⟨m₀, hm₀⟩ := hdiff
  rw [Finset.mem_sdiff] at hm₀
  obtain ⟨hm₀M, hm₀N⟩ := hm₀
  obtain ⟨_, b, hbcov⟩ := hNcov
  -- Helper: given R₁, R₂ distinct mod stageQ a t and both missed by all m ∈ N dividing stageQ a t
  -- for some t ≤ r - 1, reach contradiction!
  have htwo_contradict : ∀ t ≤ r - 1, ∀ R₁ R₂ : ℤ,
      ¬ Int.ModEq (stageQ a t : ℤ) R₁ R₂ →
      (∀ m ∈ N, m ∣ stageQ a t → ¬ Int.ModEq (m : ℤ) R₁ (b m)) →
      (∀ m ∈ N, m ∣ stageQ a t → ¬ Int.ModEq (m : ℤ) R₂ (b m)) → False := by
    intro t ht
    -- Induct on d = (r - 1) - t
    suffices ∀ gap t, t + gap = r - 1 → ∀ R₁ R₂ : ℤ,
        ¬ Int.ModEq (stageQ a t : ℤ) R₁ R₂ →
        (∀ m ∈ N, m ∣ stageQ a t → ¬ Int.ModEq (m : ℤ) R₁ (b m)) →
        (∀ m ∈ N, m ∣ stageQ a t → ¬ Int.ModEq (m : ℤ) R₂ (b m)) → False by
      exact this (r - 1 - t) t (by omega)
    intro gap
    induction gap with
    | zero =>
      intro t ht R₁ R₂ hne h1 h2
      have htr : t = r - 1 := by omega
      subst htr
      -- Final stage r: stageQ a (r - 1) * pr r ∈ stageModSet a r D
      set mtop := stageQ a (r - 1) * pr r
      -- Pick R ∈ {R₁, R₂} such that ¬ Int.ModEq (stageQ a (r - 1)) R (b mtop)
      have hpick : ∃ R : ℤ, ¬ Int.ModEq (stageQ a (r - 1) : ℤ) R (b mtop) ∧
          (∀ m ∈ N, m ∣ stageQ a (r - 1) → ¬ Int.ModEq (m : ℤ) R (b m)) := by
        by_cases h1m : Int.ModEq (stageQ a (r - 1) : ℤ) R₁ (b mtop)
        · refine ⟨R₂, ?_, h2⟩
          intro h2m
          exact hne (h1m.trans h2m.symm)
        · exact ⟨R₁, h1m, h1⟩
      obtain ⟨R, hRtop, hRprev⟩ := hpick
      let S := (N ∩ (D r).image (· * pr r)).erase mtop
      have hScard : S.card < pr r := by
        have htop_mem : mtop ∈ (D r).image (· * pr r) :=
          Finset.mem_image_of_mem _ hV.top_has_Q
        have hsub : S ⊆ ((D r).image (· * pr r)).erase mtop := by
          intro x hx
          rw [Finset.mem_erase] at hx ⊢
          exact ⟨hx.1, (Finset.mem_inter.mp hx.2).2⟩
        have hcard_er : (((D r).image (· * pr r)).erase mtop).card = pr r - 1 := by
          rw [Finset.card_erase_of_mem htop_mem,
              Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos r).ne'), hV.card_top]
        have := Finset.card_le_card hsub
        have := pr_pos r
        omega
      obtain ⟨c, hc⟩ := exists_avoid_mod_pr (pr_pos r) S b hScard
      have hcop : Nat.Coprime (stageQ a (r - 1)) (pr r) := by
        have h := stageQ_coprime_pr a (r - 1)
        have hsucc : r - 1 + 1 = r := by have := hV.hr; omega
        rwa [hsucc] at h
      obtain ⟨z, hzQ, hzp⟩ := exists_crt_int hcop R c
      obtain ⟨m, hmN, hmod⟩ := hbcov z
      have hmM := hNsub hmN
      unfold stageModSet at hmM
      rw [Finset.mem_union] at hmM
      rcases hmM with h0 | h1'
      · rw [Finset.mem_image] at h0
        obtain ⟨u, hu, rfl⟩ := h0
        have hd : 2 ^ u ∣ stageQ a (r - 1) := dvd_trans (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hu).2)
          (by rw [← stageQ_zero]; exact stageQ_dvd_of_le a (Nat.zero_le _))
        exact hRprev (2 ^ u) hmN hd ((modEq_of_dvd hd hzQ).symm.trans hmod)
      · rw [Finset.mem_biUnion] at h1'
        obtain ⟨j, hj, hm'⟩ := h1'
        rw [Finset.mem_image] at hm'
        obtain ⟨d, hd, rfl⟩ := hm'
        by_cases hjr : j = r
        · subst j
          by_cases htop : d * pr r = mtop
          · rw [htop] at hmod
            have hmodQ := modEq_of_dvd (dvd_mul_right (stageQ a (r - 1)) (pr r)) hmod
            exact hRtop (hzQ.symm.trans hmodQ)
          · have hmS : d * pr r ∈ S :=
              Finset.mem_erase.mpr ⟨htop, Finset.mem_inter.mpr ⟨hmN, Finset.mem_image_of_mem _ hd⟩⟩
            have hmodp := modEq_of_dvd (dvd_mul_left (pr r) d) hmod
            exact hc (d * pr r) hmS (hzp.symm.trans hmodp)
        · have hjle : j ≤ r - 1 := by rw [Finset.mem_Ico] at hj; omega
          have hdiv : d * pr j ∣ stageQ a (r - 1) := by
            have h1'' := hV.dvd_Q j hj d hd
            have h2'' : stageQ a (j - 1) * pr j = stageQ a j := by
              have : j - 1 + 1 = j := by rw [Finset.mem_Ico] at hj; omega
              conv_rhs => rw [← this, stageQ_succ, this]
            exact dvd_trans (h2'' ▸ Nat.mul_dvd_mul_right h1'' (pr j)) (stageQ_dvd_of_le a hjle)
          exact hRprev (d * pr j) hmN hdiv ((modEq_of_dvd hdiv hzQ).symm.trans hmod)
    | succ g ih =>
      intro t ht R₁ R₂ hne h1 h2
      have ht_lt : t < r := by omega
      have ht1_ico : t + 1 ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hcard_next : (N ∩ (D (t + 1)).image (· * pr (t + 1))).card < pr (t + 1) := by
        have h1' : (N ∩ (D (t + 1)).image (· * pr (t + 1))).card ≤ ((D (t + 1)).image (· * pr (t + 1))).card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos (t + 1)).ne'),
            hV.card_mid (t + 1) ht1_ico] at h1'
        have := pr_pos (t + 1)
        omega
      obtain ⟨R₁', hR₁Q, hR₁m⟩ := lift_one_stage hV ht_lt N hNsub b hcard_next R₁ h1
      obtain ⟨R₂', hR₂Q, hR₂m⟩ := lift_one_stage hV ht_lt N hNsub b hcard_next R₂ h2
      have hne' : ¬ Int.ModEq (stageQ a (t + 1) : ℤ) R₁' R₂' := by
        intro hmod
        have hmodQ := modEq_of_dvd (stageQ_dvd_of_le a (Nat.le_succ t)) hmod
        exact hne (hR₁Q.symm.trans (hmodQ.trans hR₂Q))
      exact ih (t + 1) (by omega) R₁' R₂' hne' hR₁m hR₂m
  -- Now split on where the missing element m₀ lies in stageModSet a r D:
  unfold stageModSet at hm₀M
  rw [Finset.mem_union] at hm₀M
  rcases hm₀M with h0 | h1
  · -- Case 1: m₀ = 2^s ∈ Stage 0
    rw [Finset.mem_image] at h0
    obtain ⟨s, hs, rfl⟩ := h0
    obtain ⟨R₁, R₂, hne, h1', h2'⟩ := stage0_erase_uncovered_two a s hs b
    have hmiss_Q0 : ∀ R : ℤ,
        (∀ u ∈ (Finset.Icc 1 a).erase s, ¬ Int.ModEq ((2 ^ u : ℕ) : ℤ) R (b (2 ^ u))) →
        ∀ m ∈ N, m ∣ stageQ a 0 → ¬ Int.ModEq (m : ℤ) R (b m) := by
      intro R hR m hmN hmQ
      have hmM := hNsub hmN
      unfold stageModSet at hmM
      rw [Finset.mem_union] at hmM
      rcases hmM with h0' | h1''
      · rw [Finset.mem_image] at h0'
        obtain ⟨u, hu, rfl⟩ := h0'
        have hus : u ≠ s := fun heq => hm₀N (heq ▸ hmN)
        exact hR u (Finset.mem_erase.mpr ⟨hus, hu⟩)
      · rw [Finset.mem_biUnion] at h1''
        obtain ⟨j, hj, hm'⟩ := h1''
        rw [Finset.mem_image] at hm'
        obtain ⟨d, _, rfl⟩ := hm'
        rw [stageQ_zero] at hmQ
        have h2 : pr j ∣ 2 := (pr_prime j).dvd_of_dvd_pow (dvd_trans (dvd_mul_left (pr j) d) hmQ)
        have hpeq : pr j = 2 := (Nat.prime_dvd_prime_iff_eq (pr_prime j) Nat.prime_two).mp h2
        have hgt : 2 < pr j := by rw [← pr_zero]; exact pr_strictMono (by rw [Finset.mem_Ico] at hj; omega)
        omega
    exact htwo_contradict 0 (Nat.zero_le _) R₁ R₂ (by rwa [stageQ_zero])
      (hmiss_Q0 R₁ h1') (hmiss_Q0 R₂ h2')
  · -- Case 2: m₀ = d₀ * pr j ∈ Stage j (1 ≤ j ≤ r)
    rw [Finset.mem_biUnion] at h1
    obtain ⟨j, hj, hm'⟩ := h1
    rw [Finset.mem_image] at hm'
    obtain ⟨d₀, hd₀, rfl⟩ := hm'
    have hj_ge1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_le : j ≤ r := by have := (Finset.mem_Ico.mp hj).2; omega
    -- First build R_prev missed by all m ∈ N dividing stageQ a (j - 1)
    have hreach : ∀ t ≤ j - 1, ∃ R : ℤ, ∀ m ∈ N, m ∣ stageQ a t → ¬ Int.ModEq (m : ℤ) R (b m) := by
      intro t ht
      induction t with
      | zero =>
        obtain ⟨R, hR⟩ := stage0_uncovered_one a b
        refine ⟨R, fun m hmN hmQ => ?_⟩
        have hmM := hNsub hmN
        unfold stageModSet at hmM
        rw [Finset.mem_union] at hmM
        rcases hmM with h0' | h1''
        · rw [Finset.mem_image] at h0'
          obtain ⟨u, hu, rfl⟩ := h0'
          exact hR u hu
        · rw [Finset.mem_biUnion] at h1''
          obtain ⟨i, hi, hm''⟩ := h1''
          rw [Finset.mem_image] at hm''
          obtain ⟨d, _, rfl⟩ := hm''
          rw [stageQ_zero] at hmQ
          have h2 : pr i ∣ 2 := (pr_prime i).dvd_of_dvd_pow (dvd_trans (dvd_mul_left (pr i) d) hmQ)
          have hpeq : pr i = 2 := (Nat.prime_dvd_prime_iff_eq (pr_prime i) Nat.prime_two).mp h2
          have hgt : 2 < pr i := by rw [← pr_zero]; exact pr_strictMono (by rw [Finset.mem_Ico] at hi; omega)
          omega
      | succ s ih =>
        obtain ⟨R, hR⟩ := ih (by omega)
        have hs1_ico : s + 1 ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hcard_next : (N ∩ (D (s + 1)).image (· * pr (s + 1))).card < pr (s + 1) := by
          have h1' : (N ∩ (D (s + 1)).image (· * pr (s + 1))).card ≤ ((D (s + 1)).image (· * pr (s + 1))).card :=
            Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos (s + 1)).ne'),
              hV.card_mid (s + 1) hs1_ico] at h1'
          have := pr_pos (s + 1)
          omega
        obtain ⟨R', _, hR'⟩ := lift_one_stage hV (by omega) N hNsub b hcard_next R hR
        exact ⟨R', hR'⟩
    obtain ⟨R, hR⟩ := hreach (j - 1) le_rfl
    let Sj := N ∩ (D j).image (· * pr j)
    have hSj_sub : Sj ⊆ ((D j).image (· * pr j)).erase (d₀ * pr j) := by
      intro x hx
      rw [Finset.mem_inter] at hx
      exact Finset.mem_erase.mpr ⟨fun heq => hm₀N (heq ▸ hx.1), hx.2⟩
    have hm₀_img : d₀ * pr j ∈ (D j).image (· * pr j) := Finset.mem_image_of_mem _ hd₀
    by_cases hjr : j = r
    · -- Subcase j = r: Sj.card ≤ pr r - 1 < pr r
      subst j
      have hScard : Sj.card < pr r := by
        have h1' := Finset.card_le_card hSj_sub
        rw [Finset.card_erase_of_mem hm₀_img,
            Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos r).ne'), hV.card_top] at h1'
        have := pr_pos r
        omega
      obtain ⟨c, hc⟩ := exists_avoid_mod_pr (pr_pos r) Sj b hScard
      have hcop : Nat.Coprime (stageQ a (r - 1)) (pr r) := by
        have h := stageQ_coprime_pr a (r - 1)
        have hsucc : r - 1 + 1 = r := by omega
        rwa [hsucc] at h
      obtain ⟨z, hzQ, hzp⟩ := exists_crt_int hcop R c
      obtain ⟨m, hmN, hmod⟩ := hbcov z
      have hmM := hNsub hmN
      unfold stageModSet at hmM
      rw [Finset.mem_union] at hmM
      rcases hmM with h0' | h1''
      · rw [Finset.mem_image] at h0'
        obtain ⟨u, hu, rfl⟩ := h0'
        have hd : 2 ^ u ∣ stageQ a (r - 1) := dvd_trans (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hu).2)
          (by rw [← stageQ_zero]; exact stageQ_dvd_of_le a (Nat.zero_le _))
        exact hR (2 ^ u) hmN hd ((modEq_of_dvd hd hzQ).symm.trans hmod)
      · rw [Finset.mem_biUnion] at h1''
        obtain ⟨i, hi, hm''⟩ := h1''
        rw [Finset.mem_image] at hm''
        obtain ⟨d, hd, rfl⟩ := hm''
        by_cases hir : i = r
        · subst i
          have hmS : d * pr r ∈ Sj := Finset.mem_inter.mpr ⟨hmN, Finset.mem_image_of_mem _ hd⟩
          exact hc (d * pr r) hmS (hzp.symm.trans (modEq_of_dvd (dvd_mul_left (pr r) d) hmod))
        · have hile : i ≤ r - 1 := by rw [Finset.mem_Ico] at hi; omega
          have hdiv : d * pr i ∣ stageQ a (r - 1) := by
            have h1''' := hV.dvd_Q i hi d hd
            have h2''' : stageQ a (i - 1) * pr i = stageQ a i := by
              have : i - 1 + 1 = i := by rw [Finset.mem_Ico] at hi; omega
              conv_rhs => rw [← this, stageQ_succ, this]
            exact dvd_trans (h2''' ▸ Nat.mul_dvd_mul_right h1''' (pr i)) (stageQ_dvd_of_le a hile)
          exact hR (d * pr i) hmN hdiv ((modEq_of_dvd hdiv hzQ).symm.trans hmod)
    · -- Subcase j < r: Sj.card ≤ pr j - 2, so we get TWO distinct classes mod stageQ a j!
      have hj_ico : j ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨hj_ge1, by omega⟩
      have hScard : Sj.card + 2 ≤ pr j := by
        have h1' := Finset.card_le_card hSj_sub
        rw [Finset.card_erase_of_mem hm₀_img,
            Finset.card_image_of_injective _ (mul_left_injective₀ (pr_pos j).ne'), hV.card_mid j hj_ico] at h1'
        have := pr_one_lt j
        omega
      obtain ⟨c₁, c₂, hcne, hc₁, hc₂⟩ := exists_two_avoid_mod_pr (pr_pos j) Sj b hScard
      have hcop : Nat.Coprime (stageQ a (j - 1)) (pr j) := by
        have h := stageQ_coprime_pr a (j - 1)
        have hsucc : j - 1 + 1 = j := by omega
        rwa [hsucc] at h
      obtain ⟨R₁, hR₁Q, hR₁p⟩ := exists_crt_int hcop R c₁
      obtain ⟨R₂, hR₂Q, hR₂p⟩ := exists_crt_int hcop R c₂
      have hQeq : stageQ a (j - 1) * pr j = stageQ a j := by
        have hsucc : j - 1 + 1 = j := by omega
        conv_rhs => rw [← hsucc, stageQ_succ, hsucc]
      have hne_Q : ¬ Int.ModEq (stageQ a j : ℤ) R₁ R₂ := by
        intro hmod
        have hmodp := modEq_of_dvd (hQeq ▸ dvd_mul_left (pr j) (stageQ a (j - 1))) hmod
        exact hcne (hR₁p.symm.trans (hmodp.trans hR₂p))
      have hmiss_Qj : ∀ (R' c : ℤ),
          Int.ModEq (stageQ a (j - 1) : ℤ) R' R →
          Int.ModEq (pr j : ℤ) R' c →
          (∀ m ∈ Sj, ¬ Int.ModEq (pr j : ℤ) c (b m)) →
          ∀ m ∈ N, m ∣ stageQ a j → ¬ Int.ModEq (m : ℤ) R' (b m) := by
        intro R' c hRQ hRp hc' m hmN hmQ hmod
        have hmM := hNsub hmN
        unfold stageModSet at hmM
        rw [Finset.mem_union] at hmM
        rcases hmM with h0' | h1''
        · rw [Finset.mem_image] at h0'
          obtain ⟨u, hu, rfl⟩ := h0'
          have hd : 2 ^ u ∣ stageQ a (j - 1) := dvd_trans (Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hu).2)
            (by rw [← stageQ_zero]; exact stageQ_dvd_of_le a (Nat.zero_le _))
          exact hR (2 ^ u) hmN hd ((modEq_of_dvd hd hRQ).symm.trans hmod)
        · rw [Finset.mem_biUnion] at h1''
          obtain ⟨i, hi, hm''⟩ := h1''
          rw [Finset.mem_image] at hm''
          obtain ⟨d, hd, rfl⟩ := hm''
          by_cases hij : i ≤ j - 1
          · have hdiv : d * pr i ∣ stageQ a (j - 1) := by
              have h1''' := hV.dvd_Q i hi d hd
              have h2''' : stageQ a (i - 1) * pr i = stageQ a i := by
                have : i - 1 + 1 = i := by rw [Finset.mem_Ico] at hi; omega
                conv_rhs => rw [← this, stageQ_succ, this]
              exact dvd_trans (h2''' ▸ Nat.mul_dvd_mul_right h1''' (pr i)) (stageQ_dvd_of_le a hij)
            exact hR (d * pr i) hmN hdiv ((modEq_of_dvd hdiv hRQ).symm.trans hmod)
          · by_cases hjeq : i = j
            · subst i
              have hmS : d * pr j ∈ Sj := Finset.mem_inter.mpr ⟨hmN, Finset.mem_image_of_mem _ hd⟩
              exact hc' (d * pr j) hmS (hRp.symm.trans (modEq_of_dvd (dvd_mul_left (pr j) d) hmod))
            · have hp_dvd : pr i ∣ stageQ a (i - 1) :=
                dvd_trans (dvd_trans (dvd_mul_left (pr i) d) hmQ) (stageQ_dvd_of_le a (by omega))
              have hcopi := stageQ_coprime_pr a (i - 1)
              have hsucc : i - 1 + 1 = i := by rw [Finset.mem_Ico] at hi; omega
              rw [hsucc] at hcopi
              have h1''' : pr i ∣ 1 := by
                have := Nat.dvd_gcd hp_dvd (dvd_refl (pr i))
                rwa [hcopi] at this
              have := pr_one_lt i
              have := Nat.le_of_dvd (by norm_num) h1'''
              omega
      exact htwo_contradict j (by omega) R₁ R₂ hne_Q
        (hmiss_Qj R₁ c₁ hR₁Q hR₁p hc₁) (hmiss_Qj R₂ c₂ hR₂Q hR₂p hc₂)

/-! ### Part 4: Counting the family and asymptotic bound -/

private lemma choose_ge_pow_of_mul_le {N m q : ℕ} (hq : m * q ≤ N) : q ^ m ≤ N.choose m := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [zero_pow hm0]; exact Nat.zero_le _
  have hfac : ∀ k N : ℕ, k * q ≤ N → k.factorial * q ^ k ≤ N.descFactorial k := by
    intro k
    induction k with
    | zero => intro N _; simp
    | succ k ih =>
      intro N hkq
      have hNge : (k + 1) * q ≤ N := hkq
      have hN1 : k * q ≤ N - 1 := by
        have : 1 ≤ q := Nat.pos_of_ne_zero hq0
        have : k * q + 1 ≤ (k + 1) * q := by nlinarith
        omega
      have hstep := ih (N - 1) hN1
      have hdesc : N.descFactorial (k + 1) = N * (N - 1).descFactorial k := by
        cases N with
        | zero =>
          have : 1 ≤ q := Nat.pos_of_ne_zero hq0
          nlinarith
        | succ M =>
          rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
      rw [hdesc, Nat.factorial_succ, pow_succ]
      calc (k + 1) * k.factorial * (q ^ k * q) = ((k + 1) * q) * (k.factorial * q ^ k) := by ring
        _ ≤ N * (N - 1).descFactorial k := Nat.mul_le_mul hNge hstep
  have h1 := hfac m N hq
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos m)

private noncomputable def baseSize (r : ℕ) : ℕ :=
  2 + ∑ i ∈ Finset.Ico 1 (r + 1), (pr i - 1)

private lemma baseSize_succ (r : ℕ) : baseSize (r + 1) = baseSize r + (pr (r + 1) - 1) := by
  unfold baseSize
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
  omega

private lemma baseSize_ge (r : ℕ) : r + 1 ≤ baseSize r := by
  unfold baseSize
  have h : ∑ _i ∈ Finset.Ico 1 (r + 1), 1 ≤ ∑ i ∈ Finset.Ico 1 (r + 1), (pr i - 1) := by
    apply Finset.sum_le_sum
    intro i _
    have := pr_one_lt i
    omega
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h
  omega

private lemma exists_fixed_choices (a r : ℕ) (ha : 1 ≤ a) (hr : 3 ≤ r) :
    (∀ i ∈ Finset.Ico 1 r, ∃ S : Finset ℕ, S ⊆ sqDiv i ∧ S.card = pr i - 1) ∧
    (∃ St : Finset ℕ, stageQ a (r - 1) ∈ St ∧ (∀ d ∈ St, d ∣ stageQ a (r - 1)) ∧ St.card = pr r) := by
  constructor
  · intro i hi
    have hle : pr i - 1 ≤ (sqDiv i).card := by
      rw [sqDiv_card]
      exact pr_sub_one_le_two_pow i (Finset.mem_Ico.mp hi).1
    exact Finset.exists_subset_card_eq hle
  · let pool := (sqDiv r).erase (stageQ a (r - 1))
    have hpool_card : pr r - 1 ≤ pool.card := by
      have h1 : (sqDiv r).card - 1 ≤ pool.card := Finset.pred_card_le_card_erase
      rw [sqDiv_card] at h1
      have h2 := pr_le_two_pow r hr
      omega
    obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq hpool_card
    have hnotmem : stageQ a (r - 1) ∉ S0 := fun hm => (Finset.mem_erase.mp (hS0sub hm)).1 rfl
    refine ⟨insert (stageQ a (r - 1)) S0, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_insert] at hd
      rcases hd with rfl | hd0
      · exact dvd_refl _
      · exact sqDiv_dvd_stageQ ha (by omega) (Finset.mem_of_mem_erase (hS0sub hd0))
    · rw [Finset.card_insert_of_notMem hnotmem, hS0card]
      have := pr_pos r
      omega

private lemma lower_bound_for_k (k : ℕ) (hk : baseSize 64 ≤ k) :
    ∃ r : ℕ, 64 ≤ r ∧ baseSize r ≤ k ∧ k < baseSize (r + 1) ∧
      2 ^ ((r / 4) * (∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1))) ≤ ICount k := by
  classical
  -- Find the largest r with baseSize r ≤ k
  let rs := (Finset.range (k + 1)).filter (fun r => baseSize r ≤ k)
  have hrs_ne : rs.Nonempty := by
    refine ⟨64, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hk⟩⟩
    have := baseSize_ge 64
    omega
  set r := rs.max' hrs_ne with hr_def
  have hr_mem : r ∈ rs := Finset.max'_mem rs hrs_ne
  have hr_le_k : baseSize r ≤ k := (Finset.mem_filter.mp hr_mem).2
  have hr64 : 64 ≤ r := Finset.le_max' rs 64 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := baseSize_ge 64; omega), hk⟩)
  have hr_next_gt : k < baseSize (r + 1) := by
    by_contra hle
    push Not at hle
    have h1 : r + 1 < k + 1 := by have := baseSize_ge (r + 1); omega
    have hmem : r + 1 ∈ rs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hle⟩
    have := Finset.le_max' rs (r + 1) hmem
    omega
  set a := 1 + (k - baseSize r) with ha_def
  have ha1 : 1 ≤ a := by omega
  obtain ⟨hmid_ex, ⟨Dtop, hDtop_Q, hDtop_dvd, hDtop_card⟩⟩ := exists_fixed_choices a r ha1 (by omega)
  choose Dbase hDbase_sub hDbase_card using hmid_ex
  -- Family of choices on I_hi := Ico (r / 2) r:
  let Ihi := Finset.Ico (r / 2) r
  let F : Finset (∀ i ∈ Ihi, Finset ℕ) :=
    Finset.pi Ihi (fun i => (sqDiv i).powersetCard (pr i - 1))
  let buildD : (∀ i ∈ Ihi, Finset ℕ) → (ℕ → Finset ℕ) := fun g i =>
    if h1 : i ∈ Ihi then g i h1
    else if h2 : i ∈ Finset.Ico 1 r then Dbase i h2
    else if i = r then Dtop
    else ∅
  have hbuild_valid : ∀ g ∈ F, ValidChoice a r (buildD g) := by
    intro g hg
    rw [Finset.mem_pi] at hg
    refine ⟨ha1, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi d hd
      dsimp only [buildD] at hd
      split_ifs at hd with h1 h2 h3
      · have hg1 := Finset.mem_powersetCard.mp (hg i h1)
        exact sqDiv_dvd_stageQ ha1 (by rw [Finset.mem_Ico] at hi; omega) (hg1.1 hd)
      · exact sqDiv_dvd_stageQ ha1 (by rw [Finset.mem_Ico] at hi; omega) (hDbase_sub i h2 hd)
      · subst h3
        exact hDtop_dvd d hd
      · simp at hd
    · intro i hi
      dsimp only [buildD]
      split_ifs with h1
      · exact (Finset.mem_powersetCard.mp (hg i h1)).2
      · exact hDbase_card i hi
    · dsimp only [buildD]
      have hn1 : r ∉ Ihi := by simp [Ihi]
      have hn2 : r ∉ Finset.Ico 1 r := by simp
      simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte]
      exact hDtop_card
    · dsimp only [buildD]
      have hn1 : r ∉ Ihi := by simp [Ihi]
      have hn2 : r ∉ Finset.Ico 1 r := by simp
      simp only [hn1, hn2, ↓reduceDIte, ↓reduceIte]
      exact hDtop_Q
  have hcard_eq : ∀ g ∈ F, (stageModSet a r (buildD g)).card = k := by
    intro g hg
    rw [stageModSet_card (hbuild_valid g hg)]
    have hsum : (∑ i ∈ Finset.Ico 1 r, (pr i - 1)) + pr r =
        1 + ∑ i ∈ Finset.Ico 1 (r + 1), (pr i - 1) := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r)]
      have := pr_pos r
      omega
    unfold baseSize at ha_def hr_le_k
    omega
  have hinj : Set.InjOn (fun g => stageModSet a r (buildD g)) (F : Set _) := by
    intro g₁ hg₁ g₂ hg₂ heq
    have hV1 := hbuild_valid g₁ hg₁
    have hV2 := hbuild_valid g₂ hg₂
    funext i hi
    have hi_ico : i ∈ Finset.Ico 1 (r + 1) := by
      rw [Finset.mem_Ico] at hi ⊢; omega
    have hflt1 := stage_filter_eq hV1 hi_ico
    have hflt2 := stage_filter_eq hV2 hi_ico
    have heq' : stageModSet a r (buildD g₁) = stageModSet a r (buildD g₂) := heq
    rw [heq'] at hflt1
    have himg : (buildD g₁ i).image (· * pr i) = (buildD g₂ i).image (· * pr i) :=
      hflt1.symm.trans hflt2
    have hDeq : buildD g₁ i = buildD g₂ i := by
      ext d
      constructor <;> intro hd
      · have hmem : d * pr i ∈ (buildD g₂ i).image (· * pr i) := himg ▸ Finset.mem_image_of_mem _ hd
        rw [Finset.mem_image] at hmem
        obtain ⟨d', hd', heq'⟩ := hmem
        have : d' = d := mul_right_cancel₀ (pr_pos i).ne' heq'
        exact this ▸ hd'
      · have hmem : d * pr i ∈ (buildD g₁ i).image (· * pr i) := himg.symm ▸ Finset.mem_image_of_mem _ hd
        rw [Finset.mem_image] at hmem
        obtain ⟨d', hd', heq'⟩ := hmem
        have : d' = d := mul_right_cancel₀ (pr_pos i).ne' heq'
        exact this ▸ hd'
    simpa [buildD, hi] using hDeq
  let imgFin := F.image (fun g => stageModSet a r (buildD g))
  have himg_sub : (imgFin : Set (Finset ℕ)) ⊆ {M : Finset ℕ | IsIrr M ∧ M.card = k} := by
    intro M hM
    rw [Finset.mem_coe, Finset.mem_image] at hM
    obtain ⟨g, hg, rfl⟩ := hM
    exact ⟨stageModSet_isIrr (hbuild_valid g hg), hcard_eq g hg⟩
  have hIC_ge : F.card ≤ ICount k := by
    unfold ICount
    calc F.card = imgFin.card := (Finset.card_image_of_injOn hinj).symm
      _ = (imgFin : Set (Finset ℕ)).ncard := (Set.ncard_coe_finset imgFin).symm
      _ ≤ {M : Finset ℕ | IsIrr M ∧ M.card = k}.ncard :=
          Set.ncard_le_ncard himg_sub (finite_isIrr_card k)
  have hF_card : F.card = ∏ i ∈ Ihi, (2 ^ i).choose (pr i - 1) := by
    rw [Finset.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.card_powersetCard, sqDiv_card]
  have hprod_ge : 2 ^ ((r / 4) * ∑ i ∈ Ihi, (pr i - 1)) ≤ ∏ i ∈ Ihi, (2 ^ i).choose (pr i - 1) := by
    rw [pow_mul, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi32 : 32 ≤ i := by omega
    have hp_le : pr i ≤ 2 ^ (i / 2) := pr_le_two_pow_half i hi32
    have hr4_le : r / 4 ≤ i / 2 := by omega
    have hmul_le : (pr i - 1) * 2 ^ (r / 4) ≤ 2 ^ i := by
      calc (pr i - 1) * 2 ^ (r / 4)
          ≤ pr i * 2 ^ (i / 2) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) hr4_le)
        _ ≤ 2 ^ (i / 2) * 2 ^ (i / 2) := Nat.mul_le_mul_right _ hp_le
        _ = 2 ^ (i / 2 + i / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact choose_ge_pow_of_mul_le hmul_le
  exact ⟨r, hr64, hr_le_k, hr_next_gt, hprod_ge.trans (hF_card ▸ hIC_ge)⟩

private lemma upper_half_sum_ge (k r : ℕ) (hr : 64 ≤ r) (hk_lt : k < baseSize (r + 1)) :
    k ≤ 2 + 9 * ∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1) := by
  have hsplit : ∑ i ∈ Finset.Ico 1 (r + 2), (pr i - 1) =
      (∑ i ∈ Finset.Ico 1 (r / 2), (pr i - 1)) +
      (∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1)) +
      (pr r - 1) + (pr (r + 1) - 1) := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ r)]
    have h1 := Finset.sum_Ico_consecutive (f := fun i => pr i - 1) (by omega : 1 ≤ r / 2) (by omega : r / 2 ≤ r)
    omega
  have hlo_le_hi : ∑ i ∈ Finset.Ico 1 (r / 2), (pr i - 1) ≤ ∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1) := by
    calc ∑ i ∈ Finset.Ico 1 (r / 2), (pr i - 1)
        ≤ ∑ i ∈ Finset.Ico 1 (r / 2), (pr (i + r / 2) - 1) := by
          apply Finset.sum_le_sum
          intro i _
          have hle : pr i ≤ pr (i + r / 2) := pr_strictMono.monotone (by omega)
          omega
      _ = ∑ j ∈ Finset.Ico (1 + r / 2) (r / 2 + r / 2), (pr j - 1) := by
          apply Finset.sum_nbij (· + r / 2)
          · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
          · intro i₁ _ i₂ _ h; dsimp only at h; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_Ico] at hj
            exact ⟨j - r / 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro _ _; rfl
      _ ≤ ∑ j ∈ Finset.Ico (r / 2) r, (pr j - 1) := by
          apply Finset.sum_le_sum_of_subset
          intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
  have htop_le : (pr r - 1) + (pr (r + 1) - 1) ≤ 7 * ∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1) := by
    have hmem : r - 1 ∈ Finset.Ico (r / 2) r := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsingle : pr (r - 1) - 1 ≤ ∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1) :=
      Finset.single_le_sum (f := fun i => pr i - 1) (fun _ _ => Nat.zero_le _) hmem
    have h1 : pr r ≤ 2 * pr (r - 1) := by
      have := pr_succ_le_two_mul (r - 1)
      rwa [show r - 1 + 1 = r by omega] at this
    have h2 : pr (r + 1) ≤ 2 * pr r := pr_succ_le_two_mul r
    have h3 : 5 ≤ pr (r - 1) := by
      have := pr_ge_add_two (r - 1)
      omega
    omega
  unfold baseSize at hk_lt
  rw [show r + 1 + 1 = r + 2 by omega] at hk_lt
  omega

private lemma main_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (c * ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (k : ℝ)))) ≤ (ICount k : ℝ) := by
  refine ⟨(1 / 2000 : ℝ), by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max (baseSize 64) 100, ?_⟩
  intro k hk
  have hk_base : baseSize 64 ≤ k := le_trans (le_max_left _ _) hk
  have hk100 : 100 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨r, hr64, hr_le_k, hk_lt_next, hpow_le⟩ := lower_bound_for_k k hk_base
  set S := ∑ i ∈ Finset.Ico (r / 2) r, (pr i - 1) with hS_def
  have hS_bound := upper_half_sum_ge k r hr64 hk_lt_next
  -- 1. Lower bound on S: k ≤ 2 + 9 S, and k ≥ 100 ⇒ k / 10 ≤ S
  have hS_real : (k : ℝ) / 10 ≤ (S : ℝ) := by
    have hnat : k ≤ 2 + 9 * S := hS_bound
    have hR : (k : ℝ) ≤ 2 + 9 * (S : ℝ) := by exact_mod_cast hnat
    have hkR : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
    linarith
  -- 2. Upper bound on k in terms of r: k < baseSize (r + 1) ≤ 2 + (r + 1) * pr (r + 1)
  have hk_le_r : (k : ℝ) ≤ 325 * (r : ℝ) ^ 2 * Real.log (k : ℝ) := by
    have hsum_le : ∑ i ∈ Finset.Ico 1 (r + 2), (pr i - 1) ≤ (r + 1) * pr (r + 1) := by
      calc ∑ i ∈ Finset.Ico 1 (r + 2), (pr i - 1)
          ≤ ∑ _i ∈ Finset.Ico 1 (r + 2), pr (r + 1) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_Ico] at hi
            have hmono := pr_strictMono.monotone (show i ≤ r + 1 by omega)
            omega
        _ = (r + 1) * pr (r + 1) := by simp
    have hknat : k ≤ 2 + (r + 1) * pr (r + 1) := by
      unfold baseSize at hk_lt_next
      rw [show r + 1 + 1 = r + 2 by omega] at hk_lt_next
      omega
    have hkR1 : (k : ℝ) ≤ 2 + ((r + 1 : ℕ) : ℝ) * (pr (r + 1) : ℝ) := by exact_mod_cast hknat
    have hpr : (pr (r + 1) : ℝ) ≤ 80 * ((r + 1 : ℕ) : ℝ) * Real.log ((r + 1 : ℕ) : ℝ) :=
      pr_le_real_log (r + 1) (by omega)
    have hr1_le_k : r + 1 ≤ k := (baseSize_ge r).trans hr_le_k
    have hlog_le : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hr1_le_k)
    have hr1_le_2r : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
      have : r + 1 ≤ 2 * r := by omega
      exact_mod_cast this
    have hrR : (64 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr64
    have hlogk_ge : (1 : ℝ) ≤ Real.log (k : ℝ) := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      have h := Real.log_le_log (by norm_num) hk4
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have h2 := Real.log_two_gt_d9
      linarith
    have hprod_le : ((r + 1 : ℕ) : ℝ) * (pr (r + 1) : ℝ) ≤ 320 * (r : ℝ) ^ 2 * Real.log (k : ℝ) := by
      have hnn1 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
      have h1 : ((r + 1 : ℕ) : ℝ) * (pr (r + 1) : ℝ) ≤
          80 * ((r + 1 : ℕ) : ℝ) ^ 2 * Real.log ((r + 1 : ℕ) : ℝ) := by nlinarith
      have hsq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (r : ℝ)) ^ 2 := by nlinarith
      have hlog_nn : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 1 by omega))
      nlinarith
    nlinarith
  -- 3. Lower bound on r / 4 in ℝ:
  have hr4_real : (r : ℝ) / 5 ≤ ((r / 4 : ℕ) : ℝ) := by
    have hnat : 4 * (r / 4) + 3 ≥ r := by omega
    have hR : (r : ℝ) ≤ 4 * ((r / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hnat
    have hrR : (64 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr64
    linarith
  -- 4. Lower bound on r: √(k / log k) / 19 ≤ r
  have hlogk_pos : 0 < Real.log (k : ℝ) := by
    apply Real.log_pos
    have : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk100
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr_ge_sqrt : Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) / 19 ≤ (r : ℝ) := by
    have hsq : (k : ℝ) / Real.log (k : ℝ) ≤ (19 * (r : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hlogk_pos]
      have h19 : (325 : ℝ) ≤ 19 ^ 2 := by norm_num
      have hr2_nn : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity : 0 ≤ 19 * (r : ℝ))] at h1
    linarith
  -- 5. Combine: (1/2000) * k^{3/2} / √(log k) ≤ ((r/4) * S : ℝ) * log 2
  have hexp_le : (1 / 2000 : ℝ) * ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (k : ℝ))) ≤
      (((r / 4) * S : ℕ) : ℝ) * Real.log 2 := by
    have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (k : ℝ)) =
        (k : ℝ) * Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := by
      have hpow : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos,
            Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hpow, Real.sqrt_div hk_pos.le]
      ring
    rw [hk32, Nat.cast_mul]
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hsq_nn : 0 ≤ Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) := Real.sqrt_nonneg _
    have hprod_rs : ((k : ℝ) / 10) * (Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) / 95) ≤
        ((r / 4 : ℕ) : ℝ) * (S : ℝ) := by
      have hr4_ge : Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) / 95 ≤ ((r / 4 : ℕ) : ℝ) := by linarith
      have hnn1 : 0 ≤ Real.sqrt ((k : ℝ) / Real.log (k : ℝ)) / 95 := by positivity
      have hnn2 : 0 ≤ (k : ℝ) / 10 := by positivity
      nlinarith
    -- (1 / (10 * 95)) * 0.69 = 0.69 / 950 > 0.00072 > 1/2000 = 0.0005
    have hprod_nn : 0 ≤ ((r / 4 : ℕ) : ℝ) * (S : ℝ) := by positivity
    nlinarith
  calc Real.exp ((1 / 2000 : ℝ) * ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (k : ℝ))))
      ≤ Real.exp ((((r / 4) * S : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = ((2 : ℝ) ^ ((r / 4) * S)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    _ ≤ (ICount k : ℝ) := by exact_mod_cast hpow_le

end ErdosP1189Aux

theorem Conjectures.Erdos.P1189 : ((
letI := Classical.propDecidable;
let IsCov (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, Int.ModEq m z (a m);
let IsIrr (M : Finset ℕ) : Prop := IsCov M ∧ ∀ N : Finset ℕ, N ⊆ M → N ≠ M → ¬ IsCov N;
let I (k : ℕ) : ℕ := {M : Finset ℕ | IsIrr M ∧ M.card = k}.ncard;
∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
  Real.exp (c * ((k : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (Real.log (k : ℝ)))) ≤ (I k : ℝ)
)) := by
  exact ErdosP1189Aux.main_asymptotic
