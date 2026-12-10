import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff

namespace KcOmegaShift2SatheLimit

open Real Filter Finset Topology ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-- Twin-prime constant matching the frozen statement. -/
def C2 : ℝ := KcOmegaTargetModmV2.PrincipalMuPhi.C2

/-- Singular series factor from `PrincipalMuPhi`. -/
def S0 (K : ℕ) : ℝ := KcOmegaTargetModmV2.PrincipalMuPhi.S0 K

/-- Multiplicative odd-prime weight `rho`. -/
def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Parity-filtered weight `rfun2` corresponding to `b = -2`. -/
def rfun2 (d : ℕ) : ℝ :=
  if Odd d then rho d else 0

/-- Main asymptotic term `H2 j x` matching the frozen statement. -/
def H2 (j x : ℕ) : ℝ :=
  2 * C2 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ (j - 1) /
    (((Nat.factorial (j - 1)) : ℝ) * (Real.log (x : ℝ)) ^ 2)

/-- Shifted prime counting function `pi2 j x`. -/
def pi2 (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (p + 2) = j)).card

/-- Squarefree shifted prime counting function `pi2b j x`. -/
def pi2b (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = j)).card

/-- Complex typical-pattern weight `F_J` for shift `h = 2`. -/
def F_J (x k : ℕ) (J : Finset ℕ) (z_c : ℂ) (u : ℕ) : ℂ :=
  z_c ^ ArithmeticFunction.cardFactors u * (GoldbachTypeI.q1f x 2 k J u : ℂ)

lemma C2_pos : 0 < C2 :=
  KcOmegaTargetModmV2.PrincipalMuPhiRough.C2_pos

lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  unfold rho
  refine Finset.prod_nonneg fun p hp => ?_
  have hgt : 2 < p := (Finset.mem_filter.mp hp).2
  have h1 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
  exact div_nonneg (by linarith) (by linarith)

lemma rfun2_nonneg (d : ℕ) : 0 ≤ rfun2 d := by
  unfold rfun2
  split_ifs
  · exact rho_nonneg d
  · exact le_rfl

lemma rfun2_eq_sd_rfun (d : ℕ) :
    rfun2 d =
      if Nat.Coprime d (Int.natAbs (-2 : ℤ)) ∧ Even ((-2 : ℤ) * (d : ℤ)) then rho d else 0 := by
  unfold rfun2
  have hiff : Odd d ↔ Nat.Coprime d (Int.natAbs (-2 : ℤ)) ∧ Even ((-2 : ℤ) * (d : ℤ)) := by
    have hev : Even ((-2 : ℤ) * (d : ℤ)) := ⟨-(d : ℤ), by ring⟩
    simp only [hev, and_true]
    change Odd d ↔ Nat.Coprime d 2
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
    omega
  by_cases hd : Odd d
  · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd)]
  · rw [ite_eq_right hd, ite_eq_right (mt hiff.mpr hd)]

lemma S0_two_mul_eq (u : ℕ) : S0 (2 * u) = 2 * C2 * rho u := by
  unfold S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0 C2 rho
  by_cases hu : u = 0
  · subst hu
    simp
  · congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hgt⟩
      have hcop : Nat.Coprime p 2 :=
        hp.coprime_iff_not_dvd.mpr fun h2 => by
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
          omega
      exact ⟨⟨hp, hcop.dvd_of_dvd_mul_left hdvd, hu⟩, hgt⟩
    · rintro ⟨⟨hp, hdvd, _⟩, hgt⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by omega⟩, hgt⟩

lemma S0_nonneg (K : ℕ) : 0 ≤ S0 K := by
  unfold S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0
  refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
  have hgt : 2 < p := (Finset.mem_filter.mp hp).2
  have h1 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
  exact div_nonneg (by linarith) (by linarith)

lemma norm_F_J_le_one {x k : ℕ} {J : Finset ℕ} {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) (u : ℕ) :
    ‖F_J x k J z_c u‖ ≤ 1 := by
  unfold F_J GoldbachTypeI.q1f
  rw [norm_mul, norm_pow]
  have hpow : ‖z_c‖ ^ ArithmeticFunction.cardFactors u ≤ 1 :=
    pow_le_one₀ (norm_nonneg z_c) hz
  split_ifs
  · simpa using hpow
  · simp

lemma sum_q1f_eq_indicator (x k u : ℕ) :
    (∑ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
      GoldbachTypeI.q1f x 2 k J u) =
    if GoldbachTypeI.qhl x 2 k u then 1 else 0 :=
  (GoldbachTypeI.ql3 x 2 k u).symm

lemma sum_F_J_eq_typical (x k : ℕ) (z_c : ℂ) (u : ℕ) :
    (∑ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
      F_J x k J z_c u) =
    if GoldbachTypeI.qhl x 2 k u then z_c ^ ArithmeticFunction.cardFactors u else 0 := by
  unfold F_J
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_q1f_eq_indicator x k u]
  split_ifs <;> simp

lemma two_pow_cardFactors_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
      rcases hdvd with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      have hp2 : 2 ≤ p := hp.two_le
      have hmlt : m < p * m := by nlinarith
      have hih := ih m hmlt hm1
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
        ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
      exact Nat.mul_le_mul hp2 hih

lemma cardFactors_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.cardFactors n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have h2 : ((2 ^ ArithmeticFunction.cardFactors n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast two_pow_cardFactors_le hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_pos : (0 : ℝ) < ((2 ^ ArithmeticFunction.cardFactors n : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_log hpow_pos h2
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  exact (le_div_iff₀ hlog2).mpr hlog

/-! ### Elementary Mertens second theorem upper bound with leading constant 1 -/

private lemma pow_div_dvd_factorial (p n : ℕ) : p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.succ_div]
    split_ifs with hdvd
    · rw [pow_add, pow_one, mul_comm (p ^ (k / p)) p]
      exact mul_dvd_mul hdvd ih
    · rw [add_zero]
      exact dvd_mul_of_dvd_right ih (k + 1)

private lemma prod_primesLE_pow_div_dvd_factorial (n : ℕ) :
    (∏ p ∈ Nat.primesLE n, p ^ (n / p)) ∣ n.factorial := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∏ p ∈ S, p ^ (n / p)) ∣ n.factorial := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q T hqT ih =>
      rw [Finset.prod_insert hqT]
      have hq_pr : Nat.Prime q := hS q (Finset.mem_insert_self q T)
      have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime (q ^ (n / q)) (∏ p ∈ T, p ^ (n / p)) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hqp : q ≠ p := fun heq => hqT (heq ▸ hp)
        exact ((Nat.coprime_primes hq_pr (hT_pr p hp)).mpr hqp).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (pow_div_dvd_factorial q n) (ih hT_pr)
  exact hgen (Nat.primesLE n) (fun _ hp => Nat.prime_of_mem_primesLE hp)

private lemma mertens_first_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hdvd : (∏ p ∈ Nat.primesLE n, p ^ (n / p)) ∣ n.factorial :=
    prod_primesLE_pow_div_dvd_factorial n
  have hle_fac : (∏ p ∈ Nat.primesLE n, p ^ (n / p)) ≤ n.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos n) hdvd
  have hle_pow : (∏ p ∈ Nat.primesLE n, p ^ (n / p)) ≤ n ^ n :=
    le_trans hle_fac (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) := by
    have h0 : 0 < ∏ p ∈ Nat.primesLE n, p ^ (n / p) :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
    exact_mod_cast h0
  have hlog_le :
      Real.log ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) ≤
        Real.log ((n ^ n : ℕ) : ℝ) :=
    Real.log_le_log hprod_pos (by exact_mod_cast hle_pow)
  have hlog_lhs :
      Real.log ((∏ p ∈ Nat.primesLE n, p ^ (n / p) : ℕ) : ℝ) =
        ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact_mod_cast pow_ne_zero (n / p) (Nat.prime_of_mem_primesLE hp).pos.ne'
  have hlog_rhs : Real.log ((n ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (n : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hdiv_bound :
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    have hlt_nat : n < p * (n / p + 1) := Nat.lt_mul_div_succ n (Nat.prime_of_mem_primesLE hp).pos
    have hlt_real : (n : ℝ) ≤ (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by
      have h1 : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
      linarith
    have hdiv_sub : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    calc
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_sub hlog_nn
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcombined :
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcombined hn_pos

private lemma mertens_second_sbp (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) / Real.log (n : ℝ) +
      ∑ k ∈ Finset.Ico 2 n,
        (∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / (p : ℝ)) *
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m ≤ 1
    · have hm : m = 1 := by omega
      subst hm
      have h2 : Nat.primesLE 2 = {2} := by decide
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      simp [h2]
      field_simp [hlog2]
    · have hIco : Finset.Ico 2 (m + 1) = insert m (Finset.Ico 2 m) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Ico 2 m := by
        simp only [Finset.mem_Ico]
        omega
      have hlogm : Real.log (m : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < m by omega)))
      have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < m + 1 by omega)))
      rw [hIco, Finset.sum_insert hnotmem, Nat.primesLE_succ]
      split_ifs with hprime
      · rw [Finset.sum_insert (Nat.notMem_primesLE m),
            Finset.sum_insert (Nat.notMem_primesLE m), ih (by omega)]
        field_simp [hlogm, hlogm1]
        ring
      · rw [ih (by omega)]
        field_simp [hlogm, hlogm1]
        ring

lemma mertens_second_upper (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (n : ℝ)) + 4 := by
  rw [mertens_second_sbp n hn]
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk =>
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogn : 0 < Real.log (n : ℝ) := hlog_pos n hn
  have hterm1 :
      (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) / Real.log (n : ℝ) ≤
        (Real.log (n : ℝ) + Real.log 4) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (mertens_first_upper n (by omega)) hlogn.le
  have hterm2 :
      (∑ k ∈ Finset.Ico 2 n,
        (∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) / (p : ℝ)) *
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) ≤
      ∑ k ∈ Finset.Ico 2 n,
        (Real.log (k : ℝ) + Real.log 4) *
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk2
    have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0 ≤ (1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      have hinv := one_div_le_one_div_of_le hlk hlk1
      linarith
    exact mul_le_mul_of_nonneg_right (mertens_first_upper k (by omega)) hdiff_nn
  have htele_inv :
      (∑ k ∈ Finset.Ico 2 n,
        ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) =
      (1 : ℝ) / Real.log (2 : ℝ) - (1 : ℝ) / Real.log (n : ℝ) := by
    have h := Finset.sum_Ico_sub (f := fun k : ℕ => -(1 : ℝ) / Real.log (k : ℝ)) hn
    have h1 : ∀ k : ℕ,
        (1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) =
          -(1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) - -(1 : ℝ) / Real.log (k : ℝ) := by
      intro k; ring
    simp_rw [h1]
    rw [h]
    ring
  have htele_log :
      (∑ k ∈ Finset.Ico 2 n,
        Real.log (k : ℝ) *
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
    calc
      ∑ k ∈ Finset.Ico 2 n,
          Real.log (k : ℝ) *
            ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico 2 n,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
          have hlk : 0 < Real.log (k : ℝ) := hlog_pos k hk2
          have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
          have hsub :
              Real.log (Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) ≤
                Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
          rw [Real.log_div (ne_of_gt hlk) (ne_of_gt hlk1)] at hsub
          have heq :
              Real.log (k : ℝ) *
                ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hlk, ne_of_gt hlk1]
          rw [heq]
          linarith
      _ = Real.log (Real.log (n : ℝ)) - Real.log (Real.log (2 : ℝ)) :=
          Finset.sum_Ico_sub (f := fun k : ℕ => Real.log (Real.log (k : ℝ))) hn
  have hsplit :
      (∑ k ∈ Finset.Ico 2 n,
        (Real.log (k : ℝ) + Real.log 4) *
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) =
      (∑ k ∈ Finset.Ico 2 n,
        Real.log (k : ℝ) *
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) +
      Real.log 4 *
        (∑ k ∈ Finset.Ico 2 n,
          ((1 : ℝ) / Real.log (k : ℝ) - (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hloglog2 : -1 < Real.log (Real.log (2 : ℝ)) := by
    have hexp_lt : Real.exp (-1) < Real.log (2 : ℝ) := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      linarith [Real.log_two_gt_d9]
    have hlt := Real.log_lt_log (Real.exp_pos (-1)) hexp_lt
    rwa [Real.log_exp] at hlt
  have hterm1_eq :
      (Real.log (n : ℝ) + Real.log 4) / Real.log (n : ℝ) +
        Real.log 4 * ((1 : ℝ) / Real.log (2 : ℝ) - (1 : ℝ) / Real.log (n : ℝ)) = 3 := by
    rw [hlog4]
    field_simp [ne_of_gt hlogn, ne_of_gt hlog2_pos]
    ring
  rw [htele_inv] at hsplit
  linarith [hterm1, hterm2, hsplit, htele_log, hterm1_eq, hloglog2]

/-! ### Unit-circle discrete Fourier indicator for `cardFactors` -/

/-- `M`-th roots of unity on the unit circle. -/
def fourierRoot (M r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (M : ℂ))

lemma norm_fourierRoot (M r : ℕ) : ‖fourierRoot M r‖ = 1 := by
  unfold fourierRoot
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (r : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma fourier_orthog {M : ℕ} (hM : 0 < M) {a b : ℕ} (ha : a < M) (hb : b < M) :
    (∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ b * (fourierRoot M r) ^ a) =
      if a = b then (M : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ))
  have hterm : ∀ r : ℕ, (fourierRoot M r)⁻¹ ^ b * (fourierRoot M r) ^ a = ζ ^ r := by
    intro r
    unfold fourierRoot
    dsimp only [ζ]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      simp
    rw [ite_eq_left rfl, hζ1]
    simp
  · rw [ite_eq_right hab]
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdiv : ((a : ℂ) - (b : ℂ)) / (M : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * Complex.I * (((a : ℂ) - (b : ℂ)) / (M : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
      have hmul : (a : ℂ) - (b : ℂ) = (n : ℂ) * (M : ℂ) := (div_eq_iff hM_ne).mp hdiv
      have hint : (a : ℤ) - (b : ℤ) = n * (M : ℤ) := by
        have hcast : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = (((n * (M : ℤ) : ℤ) : ℂ)) := by
          push_cast
          exact hmul
        exact_mod_cast hcast
      have hab_ne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
      have hlt : |(a : ℤ) - (b : ℤ)| < (M : ℤ) := by
        rw [abs_lt]
        omega
      have hn_ne : n ≠ 0 := by
        intro hn0
        subst hn0
        simp at hint
        exact hab_ne hint
      have hn_abs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
      have hM_nn : (0 : ℤ) ≤ (M : ℤ) := by omega
      have hge : (M : ℤ) ≤ |n * (M : ℤ)| := by
        rw [abs_mul, abs_of_nonneg hM_nn]
        nlinarith
      rw [← hint] at hge
      omega
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (b : ℂ)) / (M : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hM_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    rw [geom_sum_eq hζ_ne, hζM, sub_self, zero_div]

lemma fourier_cardFactors_indicator {M j n : ℕ} (hM : 0 < M)
    (hj : j < M) (hn : ArithmeticFunction.cardFactors n < M) :
    ((M : ℂ)⁻¹ *
      ∑ r ∈ Finset.range M,
        (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors n) =
      if ArithmeticFunction.cardFactors n = j then 1 else 0 := by
  rw [fourier_orthog hM hn hj]
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  split_ifs
  · exact inv_mul_cancel₀ hM_ne
  · simp

/-! ### Limit of the Selberg-Delange Euler factor `G(α) / Γ(1 + α) → 1` for `b = -2` -/

lemma kc_sb_neg_two : KcOmegaSDCoeff.kc_sb (-2 : ℤ) = 0 := by
  unfold KcOmegaSDCoeff.kc_sb
  rw [show Int.natAbs (-2 : ℤ) = 2 by norm_num, Nat.Prime.primeFactors Nat.prime_two]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_singleton] at hp
  omega

/-- Finite Euler product matching `KcOmegaSelbergDelangeCoeff` at `b = -2, flat = false`. -/
def GpartShift2 (α : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    Real.exp (α * Real.log (1 - 1 / (p : ℝ))) *
      (if 2 < p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ)) then
        1 + ((p : ℝ) - 1) * α / (((p : ℝ) - 2) * ((p : ℝ) - α))
      else if p = 2 then
        (if Even (-2 : ℤ) then 1 else 1 / (2 - α))
      else 1)

lemma G_div_Gamma_tendsto_one {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ α G : ℝ, 0 ≤ α → α ≤ δ →
        Filter.Tendsto (GpartShift2 α) Filter.atTop (nhds G) →
        |G / Real.Gamma (1 + α) - 1| ≤ ε := by
  obtain ⟨_, _, hEuler⟩ := KcOmegaSDCoeff.kc_euler_analytic_and_bounded 1 (by norm_num) false
  have hdiv : false = false → ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 1 → (p : ℤ) ∣ (-2 : ℤ) := by
    intro _ p hp hle
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  obtain ⟨G_C, hlimC, hdiffC, _⟩ := hEuler (-2 : ℤ) (by norm_num) hdiv
  let Ropen : ℝ := KcOmegaSDCoeff.kc_openRad 1 false
  have hRopen_pos : 0 < Ropen := by
    have h1 := KcOmegaSDCoeff.kc_rad_pos (by norm_num : (0 : ℝ) < 1) false
    have h2 := KcOmegaSDCoeff.kc_rad_lt_openRad (by norm_num : (0 : ℝ) < 1) false
    exact h1.trans h2
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Ropen := by
    simpa [Metric.mem_ball] using hRopen_pos
  have hGC0 : G_C 0 = 1 := by
    have hlim0 := hlimC 0 h0_mem
    have hconst : ∀ y : ℕ, KcOmegaSDCoeff.kc_GpartC false (-2 : ℤ) 0 y = 1 := by
      intro y
      unfold KcOmegaSDCoeff.kc_GpartC KcOmegaSDCoeff.kc_PhiC
      refine Finset.prod_eq_one fun p _ => ?_
      have hev : Even (-2 : ℤ) := ⟨-1, by norm_num⟩
      simp [hev]
    simp_rw [hconst] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  let F : ℂ → ℂ := fun ξ =>
    Complex.exp (ξ * (KcOmegaSDCoeff.kc_sb (-2 : ℤ) : ℂ)) * G_C ξ / Complex.Gamma (1 + ξ)
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [hGC0]
    simp [Complex.Gamma_one]
  have hF_cont : ContinuousAt F 0 :=
    (hdiffC.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).continuousAt
  rw [Metric.continuousAt_iff] at hF_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hF_cont ε hε
  let δ : ℝ := min (min (δ₁ / 2) (Ropen / 2)) 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  refine ⟨δ, hδ_pos, min_le_right _ _, ?_⟩
  intro α G hα0 hαδ hlimG
  have hα_lt_R : α < Ropen := by
    have h1 : α ≤ Ropen / 2 := hαδ.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hα_lt_δ1 : α < δ₁ := by
    have h1 : α ≤ δ₁ / 2 := hαδ.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hα_mem : (α : ℂ) ∈ Metric.ball (0 : ℂ) Ropen := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
    exact hα_lt_R
  have hG_eq : (G : ℂ) = G_C (α : ℂ) := by
    have h1 : Filter.Tendsto (fun y : ℕ => ((GpartShift2 α y : ℝ) : ℂ)) Filter.atTop (nhds (G : ℂ)) :=
      (Complex.continuous_ofReal.tendsto G).comp hlimG
    have h2 : ∀ y : ℕ, ((GpartShift2 α y : ℝ) : ℂ) = KcOmegaSDCoeff.kc_GpartC false (-2 : ℤ) (α : ℂ) y := by
      intro y
      exact KcOmegaSDCoeff.ofReal_Gpart_eq_kc_GpartC false (-2 : ℤ) α y
    simp_rw [h2] at h1
    exact tendsto_nhds_unique h1 (hlimC (α : ℂ) hα_mem)
  have hF_val : F (α : ℂ) = ((G / Real.Gamma (1 + α) : ℝ) : ℂ) := by
    dsimp only [F]
    rw [kc_sb_neg_two, ← hG_eq]
    have hgam : Complex.Gamma (1 + (α : ℂ)) = (Real.Gamma (1 + α) : ℂ) := by
      rw [← Complex.Gamma_ofReal (1 + α)]
      push_cast
      rfl
    rw [hgam]
    simp
  have hdist : dist (α : ℂ) 0 < δ₁ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
    exact hα_lt_δ1
  have hclose := (hδ₁ hdist).le
  rw [hF_val, hF0, dist_eq_norm] at hclose
  have hsub : ((G / Real.Gamma (1 + α) : ℝ) : ℂ) - 1 =
      (((G / Real.Gamma (1 + α) - 1 : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hclose
  exact hclose

/-! ### Complex Vaughan rough-sieved decomposition on dyadic block `(x, 2x]` for shift `h = 2` -/

/-- Vaughan Type I first sum `T1` on `(x, 2x]` with rough-sieve cutoff `Z = q1n x` and `U = q6k (1/2) x`. -/
def vaughanT1 (x : ℕ) (W : ℕ → ℂ) : ℂ :=
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  ∑ d ∈ Finset.Icc 1 U,
    (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
      ∑ c ∈ Finset.Ioc (x / d) (2 * x / d),
        ((Real.log (c : ℝ) * GoldbachVaughan.q07 Z 2 c : ℝ) : ℂ) * W (d * c)

/-- Vaughan Type I second sum `T2` on `(x, 2x]` with `U = V = q6k (1/2) x`. -/
def vaughanT2 (x : ℕ) (W : ℕ → ℂ) : ℂ :=
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
    (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d *
      ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z 2 l : ℝ) : ℂ) *
      ∑ c ∈ Finset.Ioc (x / (d * l)) (2 * x / (d * l)),
        (GoldbachVaughan.q07 Z 2 c : ℂ) * W (d * l * c)

/-- Vaughan Type II bilinear sum on `(x, 2x]` with `U = V = q6k (1/2) x`. -/
def vaughanTypeII (x : ℕ) (W : ℕ → ℂ) : ℂ :=
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  ∑ d ∈ Finset.Ioc U (2 * x), ∑ r ∈ Finset.Ioc U (2 * x),
    if x < d * r ∧ d * r ≤ 2 * x then
      (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
      ((GoldbachVaughan.q5i U r * GoldbachVaughan.q07 Z 2 r : ℝ) : ℂ) * W (d * r)
    else 0

lemma q6k_half_le_self {x : ℕ} (hx : 1 ≤ x) :
    GoldbachVaughan.q6k (1 / 2 : ℝ) x ≤ x := by
  unfold GoldbachVaughan.q6k GoldbachTypeI.q0z
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hle : (x : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 10) ≤ (x : ℝ) := by
    calc (x : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 10)
        ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one (x : ℝ)
  exact Nat.floor_le_of_le hle

lemma norm_sum_vonMangoldt_sub_rough_le {x : ℕ} (hx : 16 ≤ x)
    (W : ℕ → ℂ) (hW : ∀ n, ‖W n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc x (2 * x), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) 2 n : ℝ) : ℂ) * W n)‖ ≤
      2 * (((GoldbachTypeI.q1n x : ℝ) + 4 * Real.log (x : ℝ)) * Real.log ((2 * x : ℕ) : ℝ)) := by
  have hre_bd : ∀ n, |(W n).re| ≤ 1 := fun n => (Complex.abs_re_le_norm (W n)).trans (hW n)
  have him_bd : ∀ n, |(W n).im| ≤ 1 := fun n => (Complex.abs_im_le_norm (W n)).trans (hW n)
  have h2x : 2 ≤ x ^ 2 := by nlinarith
  have hre := GoldbachVaughan.qjm hx (by norm_num : 1 ≤ 2) h2x (fun n => (W n).re) hre_bd
  have him := GoldbachVaughan.qjm hx (by norm_num : 1 ≤ 2) h2x (fun n => (W n).im) him_bd
  set S : ℂ := (∑ n ∈ Finset.Ioc x (2 * x), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) 2 n : ℝ) : ℂ) * W n)
  have hS_re : S.re =
      (∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt n * (W n).re) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) 2 n * (W n).re) := by
    dsimp only [S]
    rw [Complex.sub_re, Complex.re_sum, Complex.re_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_ <;> simp
  have hS_im : S.im =
      (∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt n * (W n).im) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) 2 n * (W n).im) := by
    dsimp only [S]
    rw [Complex.sub_im, Complex.im_sum, Complex.im_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_ <;> simp
  have hnorm : ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
  rw [hS_re, hS_im] at hnorm
  linarith

lemma vaughan_rough_decomp_complex {x : ℕ} (hx : 16 ≤ x) (W : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc x (2 * x),
      ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) 2 n : ℝ) : ℂ) * W n) =
      vaughanT1 x W - vaughanT2 x W + vaughanTypeII x W := by
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  have hUx : U ≤ x := q6k_half_le_self (by omega)
  have hpt : ∀ n ∈ Finset.Ioc x (2 * x),
      ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 Z 2 n : ℝ) : ℂ) * W n =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
            ((Real.log ((n / d : ℕ) : ℝ) * GoldbachVaughan.q07 Z 2 (n / d) : ℝ) : ℂ) * W n) -
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ U),
            (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d *
              ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z 2 l : ℝ) : ℂ) *
              (GoldbachVaughan.q07 Z 2 (n / d / l) : ℂ) * W n) +
        (∑ d ∈ n.divisors.filter (fun d => U < d),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
            ((GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z 2 (n / d) : ℝ) : ℂ) * W n) := by
    intro n hn
    have hn_lo : x < n := (Finset.mem_Ioc.mp hn).1
    have hn1 : 1 ≤ n := by omega
    have hnotle : ¬ n ≤ U := by omega
    have hvh := GoldbachVaughan.qh9 U U n hn1
    rw [ite_eq_right hnotle, zero_add] at hvh
    have hmulR : ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 Z 2 n =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d) *
            (Real.log ((n / d : ℕ) : ℝ) * GoldbachVaughan.q07 Z 2 (n / d))) -
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ U),
            ((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d *
              ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z 2 l) *
              GoldbachVaughan.q07 Z 2 (n / d / l)) +
        (∑ d ∈ n.divisors.filter (fun d => U < d),
          ((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d) *
            (GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z 2 (n / d))) := by
      rw [hvh, add_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hd_div : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; simp at hd_div; omega
          have hnd0 : n / d ≠ 0 := by
            intro h0
            have hmul := Nat.mul_div_cancel' hd_div
            rw [h0, mul_zero] at hmul
            omega
          have hfac : GoldbachVaughan.q07 Z 2 n =
              GoldbachVaughan.q07 Z 2 d * GoldbachVaughan.q07 Z 2 (n / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hd_div]
            exact GoldbachVaughan.qgf hd0 hnd0
          rw [hfac]
          ring
        · refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hd_div : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; simp at hd_div; omega
          have hnd0 : n / d ≠ 0 := by
            intro h0
            have hmul := Nat.mul_div_cancel' hd_div
            rw [h0, mul_zero] at hmul
            omega
          have hl_div : l ∣ n / d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
          have hl0 : l ≠ 0 := by
            intro h0; subst h0; exact hnd0 (zero_dvd_iff.mp hl_div)
          have hndl0 : n / d / l ≠ 0 := by
            intro h0
            have hmul := Nat.mul_div_cancel' hl_div
            rw [h0, mul_zero] at hmul
            exact hnd0 hmul.symm
          have hfac1 : GoldbachVaughan.q07 Z 2 n =
              GoldbachVaughan.q07 Z 2 d * GoldbachVaughan.q07 Z 2 (n / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hd_div]
            exact GoldbachVaughan.qgf hd0 hnd0
          have hfac2 : GoldbachVaughan.q07 Z 2 (n / d) =
              GoldbachVaughan.q07 Z 2 l * GoldbachVaughan.q07 Z 2 (n / d / l) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hl_div]
            exact GoldbachVaughan.qgf hl0 hndl0
          rw [hfac1, hfac2]
          ring
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd_div : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hd0 : d ≠ 0 := by
          intro h0; subst h0; simp at hd_div; omega
        have hnd0 : n / d ≠ 0 := by
          intro h0
          have hmul := Nat.mul_div_cancel' hd_div
          rw [h0, mul_zero] at hmul
          omega
        have hfac : GoldbachVaughan.q07 Z 2 n =
            GoldbachVaughan.q07 Z 2 d * GoldbachVaughan.q07 Z 2 (n / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hd_div]
          exact GoldbachVaughan.qgf hd0 hnd0
        rw [hfac]
        ring
    rw [hmulR, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul]
    congr 1
    · congr 1
      · rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      · rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by push_cast; ring
    · rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hT1 :
      (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
          ((Real.log ((n / d : ℕ) : ℝ) * GoldbachVaughan.q07 Z 2 (n / d) : ℝ) : ℂ) * W n) =
      vaughanT1 x W := by
    unfold vaughanT1
    dsimp only [U, Z]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_Icc] at h ⊢
      rcases h with ⟨⟨hn1, hn2⟩, ⟨⟨hdn, hn0⟩, hdU⟩⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      refine ⟨⟨hdpos, hdU⟩, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdn]; exact hn1)
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdn]; exact hn2)
    · intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h1 h2
      have hd : d1 = d2 := congrArg Sigma.fst heq
      have hq : n1 / d1 = n2 / d2 := by
        simpa using congrArg Sigma.snd heq
      have hn : n1 = n2 := by
        calc n1 = d1 * (n1 / d1) := (Nat.mul_div_cancel' h1.2.1.1).symm
          _ = d2 * (n2 / d2) := by rw [hq, hd]
          _ = n2 := Nat.mul_div_cancel' h2.2.1.1
      exact Sigma.ext hn (heq_of_eq hd)
    · intro ⟨d, c⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at h
      rcases h with ⟨⟨hd1, hdU⟩, ⟨hc1, hc2⟩⟩
      have hdpos : 0 < d := by omega
      have hlo : x < d * c := by
        have h1 := (Nat.div_lt_iff_lt_mul hdpos).mp hc1
        linarith [mul_comm c d]
      have hhi : d * c ≤ 2 * x := by
        have h1 := (Nat.le_div_iff_mul_le hdpos).mp hc2
        linarith [mul_comm c d]
      refine ⟨⟨d * c, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hlo, hhi⟩, ⟨⟨dvd_mul_right d c, by omega⟩, hdU⟩⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left c hdpos))
    · intro ⟨n, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h
      dsimp only
      rw [Nat.mul_div_cancel' h.2.1.1, mul_assoc]
  have hT2 :
      (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ U),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d *
            ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z 2 l : ℝ) : ℂ) *
            (GoldbachVaughan.q07 Z 2 (n / d / l) : ℂ) * W n) =
      vaughanT2 x W := by
    unfold vaughanT2
    dsimp only [U, Z]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨⟨p.1.2, p.2⟩, p.1.1 / p.1.2 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨n, d⟩, l⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_Icc] at h ⊢
      rcases h with ⟨⟨⟨hn1, hn2⟩, ⟨⟨hdn, _⟩, hdU⟩⟩, ⟨⟨hlnd, hnd0⟩, hlU⟩⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hlpos : 0 < l := Nat.pos_of_dvd_of_pos hlnd (Nat.pos_of_ne_zero hnd0)
      have hdlpos : 0 < d * l := Nat.mul_pos hdpos hlpos
      have hmul : d * l * (n / d / l) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hlnd, Nat.mul_div_cancel' hdn]
      have hdl_div : d * l ∣ n := ⟨n / d / l, hmul.symm⟩
      refine ⟨⟨⟨hdpos, hdU⟩, ⟨hlpos, hlU⟩⟩, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hdlpos).mpr (by rw [mul_comm, hmul]; exact hn1)
      · exact (Nat.le_div_iff_mul_le hdlpos).mpr (by rw [mul_comm, hmul]; exact hn2)
    · intro ⟨⟨n1, d1⟩, l1⟩ h1 ⟨⟨n2, d2⟩, l2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h1 h2
      have hdl : (⟨d1, l1⟩ : Σ _ : ℕ, ℕ) = ⟨d2, l2⟩ := congrArg Sigma.fst heq
      have hd : d1 = d2 := congrArg Sigma.fst hdl
      have hl : l1 = l2 := by simpa using congrArg Sigma.snd hdl
      have hq : n1 / d1 / l1 = n2 / d2 / l2 := by simpa using congrArg Sigma.snd heq
      have hn1_eq : d1 * l1 * (n1 / d1 / l1) = n1 := by
        rw [mul_assoc, Nat.mul_div_cancel' h1.2.1.1, Nat.mul_div_cancel' h1.1.2.1.1]
      have hn2_eq : d2 * l2 * (n2 / d2 / l2) = n2 := by
        rw [mul_assoc, Nat.mul_div_cancel' h2.2.1.1, Nat.mul_div_cancel' h2.1.2.1.1]
      have hn : n1 = n2 := by rw [← hn1_eq, hq, hd, hl, hn2_eq]
      have hpair : (⟨n1, d1⟩ : Σ _ : ℕ, ℕ) = ⟨n2, d2⟩ := Sigma.ext hn (heq_of_eq hd)
      exact Sigma.ext hpair (heq_of_eq hl)
    · intro ⟨⟨d, l⟩, c⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at h
      rcases h with ⟨⟨⟨hd1, hdU⟩, ⟨hl1, hlU⟩⟩, ⟨hc1, hc2⟩⟩
      have hdpos : 0 < d := by omega
      have hlpos : 0 < l := by omega
      have hdlpos : 0 < d * l := Nat.mul_pos hdpos hlpos
      have hlo : x < d * l * c := by
        have h1 := (Nat.div_lt_iff_lt_mul hdlpos).mp hc1
        linarith [mul_comm c (d * l)]
      have hhi : d * l * c ≤ 2 * x := by
        have h1 := (Nat.le_div_iff_mul_le hdlpos).mp hc2
        linarith [mul_comm c (d * l)]
      refine ⟨⟨⟨d * l * c, d⟩, l⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
        have hdiv_d : d * l * c / d = l * c := by
          rw [mul_assoc, Nat.mul_div_cancel_left (l * c) hdpos]
        refine ⟨⟨⟨hlo, hhi⟩, ⟨⟨⟨l * c, by ring⟩, by omega⟩, hdU⟩⟩, ?_, hlU⟩
        rw [hdiv_d]
        exact ⟨dvd_mul_right l c, by
          have hcpos : 0 < c := by
            by_contra hc0
            have hcz : c = 0 := by omega
            subst hcz
            simp at hlo
          exact Nat.mul_ne_zero (by omega) (by omega)⟩
      · have hdiv_dl : d * l * c / d / l = c := by
          rw [mul_assoc, Nat.mul_div_cancel_left (l * c) hdpos,
            Nat.mul_div_cancel_left c hlpos]
        exact Sigma.ext rfl (heq_of_eq hdiv_dl)
    · intro ⟨⟨n, d⟩, l⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h
      dsimp only
      have hmul : d * l * (n / d / l) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' h.2.1.1, Nat.mul_div_cancel' h.1.2.1.1]
      rw [hmul, mul_assoc]
  have hTII :
      (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => U < d),
        (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
          ((GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z 2 (n / d) : ℝ) : ℂ) * W n) =
      vaughanTypeII x W := by
    unfold vaughanTypeII
    dsimp only [U, Z]
    have hlhs :
        (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => U < d),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
            ((GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z 2 (n / d) : ℝ) : ℂ) * W n) =
        ∑ p ∈ (Finset.Ioc x (2 * x)).sigma (fun n => n.divisors.filter (fun d => U < d)),
          if U < p.1 / p.2 then
            (((ArithmeticFunction.moebius p.2 : ℝ) * GoldbachVaughan.q07 Z 2 p.2 : ℝ) : ℂ) *
              ((GoldbachVaughan.q5i U (p.1 / p.2) * GoldbachVaughan.q07 Z 2 (p.1 / p.2) : ℝ) : ℂ) * W p.1
          else 0 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_congr rfl fun ⟨n, d⟩ _ => ?_
      split_ifs with hgt
      · rfl
      · have hle : n / d ≤ U := Nat.le_of_not_lt hgt
        rw [GoldbachVaughan.qld hle]
        simp
    rw [hlhs, ← Finset.sum_filter]
    have hrhs :
        (∑ d ∈ Finset.Ioc U (2 * x), ∑ r ∈ Finset.Ioc U (2 * x),
          if x < d * r ∧ d * r ≤ 2 * x then
            (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z 2 d : ℝ) : ℂ) *
              ((GoldbachVaughan.q5i U r * GoldbachVaughan.q07 Z 2 r : ℝ) : ℂ) * W (d * r)
          else 0) =
        ∑ p ∈ ((Finset.Ioc U (2 * x)) ×ˢ (Finset.Ioc U (2 * x))).filter
            (fun p => x < p.1 * p.2 ∧ p.1 * p.2 ≤ 2 * x),
          (((ArithmeticFunction.moebius p.1 : ℝ) * GoldbachVaughan.q07 Z 2 p.1 : ℝ) : ℂ) *
            ((GoldbachVaughan.q5i U p.2 * GoldbachVaughan.q07 Z 2 p.2 : ℝ) : ℂ) * W (p.1 * p.2) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ h
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors,
        Finset.mem_product] at h ⊢
      rcases h with ⟨⟨⟨hn1, hn2⟩, ⟨⟨hdn, hn0⟩, hdU⟩⟩, hndU⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hd_le : d ≤ 2 * x := (Nat.le_of_dvd (by omega) hdn).trans hn2
      have hnd_le : n / d ≤ 2 * x := (Nat.div_le_self n d).trans hn2
      exact ⟨⟨⟨hdU, hd_le⟩, ⟨hndU, hnd_le⟩⟩, by rw [hmul]; exact hn1, by rw [hmul]; exact hn2⟩
    · intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at h1 h2
      have hd : d1 = d2 := congrArg Prod.fst heq
      have hq : n1 / d1 = n2 / d2 := congrArg Prod.snd heq
      have hn : n1 = n2 := by
        calc n1 = d1 * (n1 / d1) := (Nat.mul_div_cancel' h1.1.2.1.1).symm
          _ = d2 * (n2 / d2) := by rw [hq, hd]
          _ = n2 := Nat.mul_div_cancel' h2.1.2.1.1
      exact Sigma.ext hn (heq_of_eq hd)
    · intro ⟨d, r⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h
      rcases h with ⟨⟨⟨hdU, _⟩, ⟨hrU, _⟩⟩, hlo, hhi⟩
      have hdpos : 0 < d := by omega
      refine ⟨⟨d * r, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
        refine ⟨⟨⟨hlo, hhi⟩, ⟨⟨dvd_mul_right d r, by omega⟩, hdU⟩⟩, ?_⟩
        rw [Nat.mul_div_cancel_left r hdpos]
        exact hrU
      · exact Prod.ext rfl (Nat.mul_div_cancel_left r hdpos)
    · intro ⟨n, d⟩ h
      simp only [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at h
      dsimp only
      rw [Nat.mul_div_cancel' h.1.2.1.1]
  rw [hT1, hT2, hTII]

end

end KcOmegaShift2SatheLimit
