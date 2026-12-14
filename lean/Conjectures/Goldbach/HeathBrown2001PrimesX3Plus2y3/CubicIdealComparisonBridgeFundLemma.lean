import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeDiscrepancy

/-!
# Ideal Comparison Bridge (Part 7): Multi-Interval Brun-Hooley Fundamental Lemma & Thin Strips

Provides two key sieve tools needed for the Harman-Buchstab assembly:
1. Elementary Mertens prime-reciprocal interval upper bound and Euler-product upper bound:
   - `sum_inv_prime_Icc_le`: `sum_{U1 <= p <= U2} 1/p <= C * (log(log U2 / log U1) + 1 / log U1)`.
   - `prod_one_sub_inv_prime_le`: `prod_{2 <= p <= z} (1 - 1/p) <= 1 / log z`.
2. Multi-interval Brun-Hooley combinatorial sieve (`multi_brun_upper_indicator`,
   `multi_brun_lower_indicator`, and `sum_abs_harmanSiftSum_idealDiffWeight_fund_lemma`),
   upgrading single-interval Brun pure sieve to polynomial sifting parameter `z0 = floor(N^alpha)`
   with `D * N^(0.8) <= N^(2 - eta)`.
3. Thin-strip prime-factor upper bounds (`sum_thin_strip_aIdealWeight_le` and
   `sum_thin_strip_bIdealWeight_le`) for both the cubic-form sequence and the ideal model.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Elementary Mertens Upper Bound & Euler Product Decay -/

/-- Elementary harmonic-sum lower bound: `log (z + 1) <= sum_{n=1}^z 1/n`. -/
lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) hk1.ne']
      have hdiv : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1.ne']
      rw [hdiv]
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ) by positivity)
      linarith
    linarith

/-- Every integer `n in [1, z]` is a product of powers of primes `p <= z`, so
    `sum_{n=1}^z 1/n <= prod_{p <= z} (1 - 1/p)^(-1)`, hence `prod_{p <= z} (1 - 1/p) <= 1 / log z`. -/
theorem prod_one_sub_inv_prime_le {z : ℕ} (hz : 2 ≤ z) :
    (∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) ≤ 1 / Real.log (z : ℝ) := by
  set P := (Finset.Icc 2 z).filter Nat.Prime
  have hpos_fac : ∀ p ∈ P, 0 < 1 - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := Finset.prod_pos hpos_fac
  -- Expand `prod_{p in P} (sum_{k=0}^z 1/p^k) <= prod_{p in P} (1 - 1/p)^(-1)`.
  have hgeom : ∀ p ∈ P,
      (∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hr0 : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
    have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    rw [geom_sum_eq hr1.ne, inv_eq_one_div]
    have hnum : 1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1) ≤ 1 := by
      have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
      linarith
    have hden : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    rw [show (((1 : ℝ) / (p : ℝ)) ^ (z + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
        (1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1)) / (1 - (1 : ℝ) / (p : ℝ)) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right hnum hden.le
  -- Map each `n in [1, z]` injectively to its prime-exponent tuple `e : P -> Finset.range (z + 1)`.
  set B := Fintype.piFinset (fun _ : P => Finset.range (z + 1))
  have hexpand :
      (∏ p ∈ P, ∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k) =
      ∑ e ∈ B, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
    rw [← Finset.prod_attach P (fun p => ∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k)]
    exact Finset.prod_univ_sum (t := fun _ : P => Finset.range (z + 1))
      (f := fun (p : P) (k : ℕ) => ((1 : ℝ) / (p.1 : ℝ)) ^ k)
  -- Inject `n in [1, z]` into `B` via `e_n(p) = n.factorization p`.
  let φ : ℕ → (P → ℕ) := fun n p => n.factorization p.1
  have hφ_mem : ∀ n ∈ Finset.Icc 1 z, φ n ∈ B := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    dsimp only [φ]
    have hn_le : n ≤ z := (Finset.mem_Icc.mp hn).2
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hpow_le : p.1 ^ (n.factorization p.1) ≤ n :=
      Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p.1)
    have hlt : n.factorization p.1 < p.1 ^ (n.factorization p.1) :=
      Nat.lt_pow_self hp_prime.one_lt
    omega
  have hφ_val : ∀ n ∈ Finset.Icc 1 z,
      (∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p)) = (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ z := (Finset.mem_Icc.mp hn).2
    have hprod_nat : (∏ p : P, p.1 ^ (n.factorization p.1)) = n := by
      have hsub : n.primeFactors ⊆ P := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
        exact ⟨⟨hqp.two_le, le_trans (Nat.le_of_dvd hn_pos hqd) hn_le⟩, hqp⟩
      calc (∏ p : P, p.1 ^ (n.factorization p.1))
          = ∏ p ∈ P, p ^ (n.factorization p) := Finset.prod_attach P (fun p => p ^ (n.factorization p))
        _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
            refine (Finset.prod_subset hsub ?_).symm
            intro p _ hpnot
            have h0 : n.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)
            simp [h0]
        _ = n.factorization.prod (· ^ ·) := by
            rw [Finsupp.prod, Nat.support_factorization]
        _ = n := Nat.prod_factorization_pow_eq_self hn_pos.ne'
    have hcast : (∏ p : P, ((p.1 : ℝ) ^ (φ n p))) = (n : ℝ) := by
      exact_mod_cast hprod_nat
    simp only [one_div, inv_pow]
    rw [Finset.prod_inv_distrib, hcast]
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 z) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hφ_val n₁ hn₁
    have h2 := hφ_val n₂ hn₂
    rw [heq] at h1
    have hinv : (1 : ℝ) / (n₁ : ℝ) = (1 : ℝ) / (n₂ : ℝ) := h1.symm.trans h2
    have h1pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn₁).1
    have h2pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn₂).1
    have hR : (n₁ : ℝ) = (n₂ : ℝ) := by
      field_simp [h1pos.ne', h2pos.ne'] at hinv
      exact hinv.symm
    exact_mod_cast hR
  have hharm_le : (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ≤
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    calc (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 z, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ n p) :=
          Finset.sum_congr rfl fun n hn => (hφ_val n hn).symm
      _ ≤ ∑ e ∈ B, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p) := by
          classical
          rw [← Finset.sum_image (f := fun e : P → ℕ => ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (e p))
            (g := φ) (fun x hx y hy h => hφ_inj hx hy h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem)
            fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p ∈ P, ∑ k ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ k := hexpand.symm
      _ ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
          gcongr with p hp
          exact hgeom p hp
      _ = (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by rw [Finset.prod_inv_distrib]
  have hlog_pos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlog_le : Real.log (z : ℝ) ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    calc Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by linarith)
      _ ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := log_succ_le_harmonic z
      _ ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := hharm_le
  rw [le_div_iff₀ hlog_pos]
  have hmul := mul_le_mul_of_nonneg_left hlog_le hprod_pos.le
  rw [mul_inv_cancel₀ hprod_pos.ne'] at hmul
  linarith

/-- Elementary Chebyshev bound from Mathlib's `Chebyshev.theta_le_log4_mul_x`:
    for all `X >= 1`, `sum_{p <= X, p prime} log p <= 2 * X`. -/
lemma sum_prime_log_le_two_mul (X : ℕ) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (X : ℝ) := by
  have hth := Chebyshev.theta_le_log4_mul_x (x := (X : ℝ)) (Nat.cast_nonneg X)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
      _ = 2 := Real.log_exp 2
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆ (Finset.Ioc 0 (⌊(X : ℝ)⌋₊)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hle : ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ) ≤ Chebyshev.theta (X : ℝ) := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  calc ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ)
      ≤ Chebyshev.theta (X : ℝ) := hle
    _ ≤ Real.log 4 * (X : ℝ) := hth
    _ ≤ 2 * (X : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg X)

/-- Dyadic prime-reciprocal bound: for `t >= 2`,
    `sum_{t <= p <= 2*t, p prime} 1/p <= 4 / log t`. -/
lemma sum_inv_prime_dyadic_le {t : ℕ} (ht : 2 ≤ t) :
    ∑ p ∈ (Finset.Icc t (2 * t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / Real.log (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hpt : ∀ p ∈ (Finset.Icc t (2 * t)).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / ((t : ℝ) * Real.log (t : ℝ)) := by
    intro p hp
    have hpt_le : (t : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le ht_pos hpt_le
    have hlog_le : Real.log (t : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log ht_pos hpt_le
    rw [div_le_div_iff₀ hp_pos (mul_pos ht_pos hlog_pos)]
    nlinarith
  have hsub : (Finset.Icc t (2 * t)).filter Nat.Prime ⊆ (Finset.Icc 1 (2 * t)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  calc ∑ p ∈ (Finset.Icc t (2 * t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Icc t (2 * t)).filter Nat.Prime,
          Real.log (p : ℝ) / ((t : ℝ) * Real.log (t : ℝ)) := Finset.sum_le_sum hpt
    _ = (∑ p ∈ (Finset.Icc t (2 * t)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((t : ℝ) * Real.log (t : ℝ)) := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ p ∈ (Finset.Icc 1 (2 * t)).filter Nat.Prime, Real.log (p : ℝ)) /
          ((t : ℝ) * Real.log (t : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos ht_pos hlog_pos).le
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    _ ≤ (2 * ((2 * t : ℕ) : ℝ)) / ((t : ℝ) * Real.log (t : ℝ)) :=
        div_le_div_of_nonneg_right (sum_prime_log_le_two_mul (2 * t)) (mul_pos ht_pos hlog_pos).le
    _ = 4 / Real.log (t : ℝ) := by push_cast; field_simp [ht_pos.ne', hlog_pos.ne']; ring

/-- **Mertens Interval Upper Bound**: for `2 <= U₁ <= U₂`,
    `sum_{U₁ <= p <= U₂, p prime} 1/p <= 8 * (log(log U₂ / log U₁) + 1 / log U₁)`. -/
theorem sum_inv_prime_Icc_le {U₁ U₂ : ℕ} (hU₁ : 2 ≤ U₁) (hU : U₁ ≤ U₂) :
    ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      8 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ)) := by
  have hU₁pos : (0 : ℝ) < (U₁ : ℝ) := by exact_mod_cast (show 0 < U₁ by omega)
  have hU₂pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (show 0 < U₂ by omega)
  have hlog1_pos : 0 < Real.log (U₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U₁ by omega))
  have hlog2_ge : Real.log (U₁ : ℝ) ≤ Real.log (U₂ : ℝ) :=
    Real.log_le_log hU₁pos (by exact_mod_cast hU)
  have hlog2_pos : 0 < Real.log (U₂ : ℝ) := lt_of_lt_of_le hlog1_pos hlog2_ge
  -- Number of dyadic blocks `K` so `U₁ * 2^K <= U₂ < U₁ * 2^(K+1)`.
  set K : ℕ := Nat.log 2 (U₂ / U₁)
  have hK_pow_le : 2 ^ K ≤ U₂ / U₁ := Nat.pow_log_le_self 2 (by
    have : 1 ≤ U₂ / U₁ := Nat.div_pos hU (by omega)
    omega)
  have hK_pow_gt : U₂ / U₁ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hU₂_lt : U₂ < U₁ * 2 ^ (K + 1) := by
    have hdiv := Nat.div_add_mod U₂ U₁
    have hmod := Nat.mod_lt U₂ (show 0 < U₁ by omega)
    nlinarith
  -- Cover `[U₁, U₂]` by `⋃_{k=0}^K [U₁ * 2^k, U₁ * 2^(k+1)]`.
  have hcover : (Finset.Icc U₁ U₂).filter Nat.Prime ⊆
      (Finset.range (K + 1)).biUnion (fun k =>
        (Finset.Icc (U₁ * 2 ^ k) (2 * (U₁ * 2 ^ k))).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_biUnion]
    set k := Nat.log 2 (p / U₁)
    have hk_le : 2 ^ k ≤ p / U₁ := Nat.pow_log_le_self 2 (by
      have : 1 ≤ p / U₁ := Nat.div_pos hp.1.1 (by omega)
      omega)
    have hk_gt : p / U₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hk_le_K : k ≤ K := Nat.log_mono_right (Nat.div_le_div_right hp.1.2)
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hdiv := Nat.div_add_mod p U₁
    have hmod := Nat.mod_lt p (show 0 < U₁ by omega)
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · calc U₁ * 2 ^ k ≤ U₁ * (p / U₁) := Nat.mul_le_mul_left U₁ hk_le
        _ ≤ p := Nat.mul_div_le p U₁
    · have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      nlinarith
  have hbiUnion_sum : ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ) (f : ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ S.biUnion F, f x ≤ ∑ k ∈ S, ∑ x ∈ F k, f x := by
    intro S F f hf
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hle : ∑ x ∈ F a ∪ s.biUnion F, f x ≤ (∑ x ∈ F a, f x) + ∑ x ∈ s.biUnion F, f x := by
        have hui := Finset.sum_union_inter (s₁ := F a) (s₂ := s.biUnion F) (f := f)
        have hinter : 0 ≤ ∑ x ∈ F a ∩ s.biUnion F, f x := Finset.sum_nonneg fun x _ => hf x
        linarith
      linarith
  have hsum_le :
      ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1), 4 / Real.log ((U₁ * 2 ^ k : ℕ) : ℝ) := by
    calc ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (K + 1)).biUnion (fun k =>
            (Finset.Icc (U₁ * 2 ^ k) (2 * (U₁ * 2 ^ k))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            ∑ p ∈ (Finset.Icc (U₁ * 2 ^ k) (2 * (U₁ * 2 ^ k))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          hbiUnion_sum _ _ _ (fun _ => by positivity)
      _ ≤ ∑ k ∈ Finset.range (K + 1), 4 / Real.log ((U₁ * 2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact sum_inv_prime_dyadic_le (by
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            nlinarith)
  -- Bound `∑_{k=0}^K 1 / (log U₁ + k * log 2)` using `1 / (a + k*b) <= (1/b) * log((a + k*b)/(a + (k-1)*b))` for `k >= 1`.
  have hlog2_pos_c : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2
  have htail : ∀ k : ℕ, 1 ≤ k →
      1 / (Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2) ≤
      (1 / Real.log 2) *
        (Real.log (Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2) -
         Real.log (Real.log (U₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * Real.log 2)) := by
    intro k hk
    set a : ℝ := Real.log (U₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * Real.log 2
    set b : ℝ := Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2
    have ha_pos : 0 < a := by positivity
    have hb_eq : b = a + Real.log 2 := by
      dsimp only [a, b]
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
      rw [hsub]; ring
    have hb_pos : 0 < b := by linarith
    have hlog_step : Real.log 2 / b ≤ Real.log (b / a) := by
      have h1 : 1 - a / b ≤ -Real.log (a / b) := by
        have hle := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
        linarith
      have h2 : -Real.log (a / b) = Real.log (b / a) := by
        rw [← Real.log_inv, inv_div]
      have h3 : 1 - a / b = Real.log 2 / b := by
        rw [hb_eq]; field_simp [hb_pos.ne']; ring
      linarith
    rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog_step
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos_c, div_mul_eq_mul_div, one_mul]
    exact hlog_step
  have hsum_inv_le :
      (∑ k ∈ Finset.range (K + 1), 1 / Real.log ((U₁ * 2 ^ k : ℕ) : ℝ)) ≤
      1 / Real.log (U₁ : ℝ) +
        (1 / Real.log 2) * Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) := by
    have hterm_eq : ∀ k ∈ Finset.range (K + 1),
        Real.log ((U₁ * 2 ^ k : ℕ) : ℝ) = Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2 := by
      intro k _
      push_cast
      rw [Real.log_mul hU₁pos.ne' (by positivity), Real.log_pow]
    rw [Finset.sum_congr rfl fun k hk => by rw [hterm_eq k hk]]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hteles :
        (∑ k ∈ Finset.range K, 1 / (Real.log (U₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        (1 / Real.log 2) *
          (Real.log (Real.log (U₁ : ℝ) + (K : ℝ) * Real.log 2) - Real.log (Real.log (U₁ : ℝ))) := by
      calc (∑ k ∈ Finset.range K, 1 / (Real.log (U₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2))
          ≤ ∑ k ∈ Finset.range K, (1 / Real.log 2) *
              (Real.log (Real.log (U₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2) -
               Real.log (Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            simpa using htail (k + 1) (by omega)
        _ = (1 / Real.log 2) * ∑ k ∈ Finset.range K,
              (Real.log (Real.log (U₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2) -
               Real.log (Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2)) := (Finset.mul_sum _ _ _).symm
        _ = (1 / Real.log 2) *
              (Real.log (Real.log (U₁ : ℝ) + (K : ℝ) * Real.log 2) - Real.log (Real.log (U₁ : ℝ))) := by
            rw [Finset.sum_range_sub (fun k => Real.log (Real.log (U₁ : ℝ) + (k : ℝ) * Real.log 2))]
            simp
    have hK_log_le : Real.log (U₁ : ℝ) + (K : ℝ) * Real.log 2 ≤ Real.log (U₂ : ℝ) := by
      have hmul_le : (U₁ : ℝ) * (2 : ℝ) ^ K ≤ (U₂ : ℝ) := by
        have hnat : U₁ * 2 ^ K ≤ U₂ := le_trans (Nat.mul_le_mul_left U₁ hK_pow_le) (Nat.mul_div_le U₂ U₁)
        exact_mod_cast hnat
      calc Real.log (U₁ : ℝ) + (K : ℝ) * Real.log 2
          = Real.log ((U₁ : ℝ) * (2 : ℝ) ^ K) := by
            rw [Real.log_mul hU₁pos.ne' (by positivity), Real.log_pow]
        _ ≤ Real.log (U₂ : ℝ) := Real.log_le_log (by positivity) hmul_le
    have hlog_mono :
        Real.log (Real.log (U₁ : ℝ) + (K : ℝ) * Real.log 2) - Real.log (Real.log (U₁ : ℝ)) ≤
        Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) := by
      rw [Real.log_div hlog2_pos.ne' hlog1_pos.ne']
      have := Real.log_le_log (by positivity) hK_log_le
      linarith
    have hmul_mono := mul_le_mul_of_nonneg_left hlog_mono (by positivity : (0 : ℝ) ≤ 1 / Real.log 2)
    linarith
  have hlog_ratio_nn : 0 ≤ Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) :=
    Real.log_nonneg ((one_le_div hlog1_pos).mpr hlog2_ge)
  have hinv_log2_le : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ hlog2_pos_c]; linarith
  calc ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ k ∈ Finset.range (K + 1), 4 / Real.log ((U₁ * 2 ^ k : ℕ) : ℝ) := hsum_le
    _ = 4 * ∑ k ∈ Finset.range (K + 1), 1 / Real.log ((U₁ * 2 ^ k : ℕ) : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * (1 / Real.log (U₁ : ℝ) +
          (1 / Real.log 2) * Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_inv_le (by norm_num)
    _ ≤ 8 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ)) := by
        have h1 : (1 / Real.log 2) * Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) ≤
            2 * Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_log2_le hlog_ratio_nn
        have h2 : 0 ≤ 1 / Real.log (U₁ : ℝ) := by positivity
        linarith

/-- Pointwise upper bound `typeIDensity p <= 3 / p` for any prime `p`. -/
lemma typeIDensity_le_three_div {p : ℕ} (hp : p.Prime) :
    typeIDensity p ≤ 3 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h3 : (cubicRootCount p : ℝ) ≤ 3 := by
    by_cases hp5 : 5 ≤ p
    · exact_mod_cast cubicRootCount_le_three hp hp5
    · have hp23 : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      rcases hp23 with rfl | rfl
      · have : cubicRootCount 2 ≤ 3 := by decide
        exact_mod_cast this
      · have : cubicRootCount 3 ≤ 3 := by decide
        exact_mod_cast this
  have htd : typeIDensity p = (cubicRootCount p : ℝ) / ((p : ℝ) + 1) := by
    rw [typeIDensity_prime hp, rhoCubic_eq_cubicRootCount]
  rw [htd]
  calc (cubicRootCount p : ℝ) / ((p : ℝ) + 1)
      ≤ 3 / ((p : ℝ) + 1) := div_le_div_of_nonneg_right h3 (by positivity)
    _ ≤ 3 / (p : ℝ) := div_le_div_of_nonneg_left (by norm_num) hp_pos (by linarith)

/-- Pointwise upper bound `idealTypeIDensity p <= 4 / p` for any prime `p >= 5`. -/
lemma idealTypeIDensity_le_four_div_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    idealTypeIDensity p ≤ 4 / (p : ℝ) :=
  idealTypeIDensity_le_four_div hp hp5

/-- Universal positive lower and upper bounds on `prod_{p <= Y} Lchi3InvEulerFactor p 1`
    from `tendsto_prod_Lchi3InvEulerFactor_one`. -/
lemma exists_bounds_prod_Lchi3InvEulerFactor_one :
    ∃ (cL CL : ℝ), 0 < cL ∧ 0 < CL ∧
      ∀ Y : ℕ, cL ≤ (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) ∧
        (∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1) ≤ CL := by
  have hlim := tendsto_prod_Lchi3InvEulerFactor_one
  have hLpos : 0 < (Lchi3Real 1)⁻¹ := inv_pos.mpr Lchi3Real_one_pos
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.mp hlim) ((Lchi3Real 1)⁻¹ / 2) (by positivity)
  have hpos : ∀ Y : ℕ, 0 < ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1 := fun Y =>
    Finset.prod_pos fun p hp => Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl
  let f : ℕ → ℝ := fun Y => ∏ p ∈ primeSet Y, Lchi3InvEulerFactor p 1
  let S := Finset.range (Y₀ + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set c_init : ℝ := S.inf' hS_ne f
  set C_init : ℝ := S.sup' hS_ne f
  have hc_init_pos : 0 < c_init := by
    rw [Finset.lt_inf'_iff]; intro y _; exact hpos y
  have hC_init_pos : 0 < C_init :=
    lt_of_lt_of_le (hpos 0) (Finset.le_sup' f (Finset.mem_range.mpr (by omega)))
  refine ⟨min c_init ((Lchi3Real 1)⁻¹ / 2), max C_init (3 * (Lchi3Real 1)⁻¹ / 2),
    lt_min hc_init_pos (by positivity), lt_of_lt_of_le hC_init_pos (le_max_left _ _), fun Y => ?_⟩
  by_cases hY : Y ≤ Y₀
  · have hmem : Y ∈ S := Finset.mem_range.mpr (by omega)
    exact ⟨le_trans (min_le_left _ _) (Finset.inf'_le f hmem),
      le_trans (Finset.le_sup' f hmem) (le_max_left _ _)⟩
  · have hdist : |f Y - (Lchi3Real 1)⁻¹| < (Lchi3Real 1)⁻¹ / 2 := by
      simpa [Real.dist_eq] using hY₀ Y (by omega)
    have hlo : (Lchi3Real 1)⁻¹ / 2 ≤ f Y := by linarith [(abs_sub_le_iff.mp hdist.le).2]
    have hhi : f Y ≤ 3 * (Lchi3Real 1)⁻¹ / 2 := by linarith [(abs_sub_le_iff.mp hdist.le).1]
    exact ⟨le_trans (min_le_right _ _) hlo, le_trans hhi (le_max_right _ _)⟩

/-- Universal Euler product decay for `typeIDensity`:
    there exists a universal constant `C_eu > 0` such that for all `24 <= Y` and `Y + 2 <= z`,
    `(prod_{p <= Y} (1 - typeIDensity p)) * (prod_{Y < p < z} (1 - typeIDensity p)) <= C_eu / log (z - 1)`. -/
theorem exists_univ_prod_one_sub_typeIDensity_le :
    ∃ C_eu : ℝ, 0 < C_eu ∧
      ∀ {Y z : ℕ}, 24 ≤ Y → Y + 2 ≤ z →
        (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          (∏ p ∈ (Finset.Ico (Y + 1) z).filter Nat.Prime, (1 - typeIDensity p)) ≤
        C_eu / Real.log ((z - 1 : ℕ) : ℝ) ∧
        (∏ p ∈ primeSet Y, (1 - typeIDensity p)) *
          (∏ p ∈ (Finset.Ico (Y + 1) z).filter Nat.Prime, (1 - idealTypeIDensity p)) ≤
        C_eu / Real.log ((z - 1 : ℕ) : ℝ) := by
  obtain ⟨cL, CL, hcL_pos, hCL_pos, hL_bd⟩ := exists_bounds_prod_Lchi3InvEulerFactor_one
  set K24 : ℝ := ∏ p ∈ primeSet 24, (1 - (1 : ℝ) / (p : ℝ))⁻¹
  have hK24_pos : 0 < K24 := Finset.prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    exact inv_pos.mpr (by linarith)
  refine ⟨4 * K24 * (CL / cL), by positivity, fun {Y z} hY hz => ?_⟩
  set P := (Finset.Ico (Y + 1) z).filter Nat.Prime
  set Q := (Finset.Ico 25 z).filter Nat.Prime
  have hdisj_Y : Disjoint (primeSet Y) P := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion_Y : primeSet Y ∪ P = primeSet (z - 1) := by
    ext p
    simp only [Finset.mem_union, primeSet, P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    by_cases hp : p.Prime
    · have := hp.two_le; simp [hp]; omega
    · simp [hp]
  have hdisj_24 : Disjoint (primeSet 24) Q := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion_24 : primeSet 24 ∪ Q = primeSet (z - 1) := by
    ext p
    simp only [Finset.mem_union, primeSet, Q, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    by_cases hp : p.Prime
    · have := hp.two_le; simp [hp]; omega
    · simp [hp]
  -- Bound `∏_{p ∈ primeSet (z - 1)} (1 - typeIDensity p)` via `Q`.
  have h24_le1 : ∏ p ∈ primeSet 24, (1 - typeIDensity p) ≤ 1 := by
    calc ∏ p ∈ primeSet 24, (1 - typeIDensity p)
        ≤ ∏ _p ∈ primeSet 24, (1 : ℝ) := by
          gcongr with p hp
          · exact fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
          · linarith [typeIDensity_nonneg p]
      _ = 1 := by simp
  have hQ_diff := abs_prod_one_sub_typeIDensity_sub_ideal_le (Y := 24) le_rfl Q (fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    exact ⟨hmem.2, (Finset.mem_Ico.mp hmem.1).1⟩)
  have hQ_ideal_pos : 0 < ∏ p ∈ Q, (1 - idealTypeIDensity p) :=
    Finset.prod_pos fun p hp => by
      unfold idealTypeIDensity; rw [sub_sub_cancel]; exact idealLocalSurvival_pos (Finset.mem_filter.mp hp).2
  have hQ_le : ∏ p ∈ Q, (1 - typeIDensity p) ≤ 2 * ∏ p ∈ Q, (1 - idealTypeIDensity p) := by
    have h1 := (abs_sub_le_iff.mp hQ_diff).1
    have h24_one : (24 : ℝ) / ((24 : ℕ) : ℝ) = 1 := by norm_num
    rw [h24_one] at h1
    linarith
  have hQ_ideal_eq : ∏ p ∈ Q, (1 - idealTypeIDensity p) =
      (∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ Q, Lchi3InvEulerFactor p 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold idealTypeIDensity
    rw [sub_sub_cancel, idealLocalSurvival_eq (Finset.mem_filter.mp hp).2]
  have hQ_inv_le : ∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ)) ≤ K24 / Real.log ((z - 1 : ℕ) : ℝ) := by
    have hsplit : (∏ p ∈ primeSet 24, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))) = ∏ p ∈ primeSet (z - 1), (1 - (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.prod_union hdisj_24, hunion_24]
    have h24_pos : 0 < ∏ p ∈ primeSet 24, (1 - (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
    have hK24_eq : K24 = (∏ p ∈ primeSet 24, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
      dsimp only [K24]; rw [Finset.prod_inv_distrib]
    have hfull : ∏ p ∈ primeSet (z - 1), (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / Real.log ((z - 1 : ℕ) : ℝ) := by
      have heq_ps : primeSet (z - 1) = (Finset.Icc 2 (z - 1)).filter Nat.Prime := by
        ext p; simp only [primeSet, Finset.mem_filter, Finset.mem_Icc]
        by_cases hp : p.Prime
        · have := hp.two_le; simp [hp]; omega
        · simp [hp]
      rw [heq_ps]
      exact prod_one_sub_inv_prime_le (z := z - 1) (by omega)
    calc ∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))
        = K24 * ∏ p ∈ primeSet (z - 1), (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [hK24_eq, ← hsplit, ← mul_assoc, inv_mul_cancel₀ h24_pos.ne', one_mul]
      _ ≤ K24 * (1 / Real.log ((z - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hfull hK24_pos.le
      _ = K24 / Real.log ((z - 1 : ℕ) : ℝ) := by ring
  have hQ_L_le : ∏ p ∈ Q, Lchi3InvEulerFactor p 1 ≤ CL / cL := by
    have hsplit : (∏ p ∈ primeSet 24, Lchi3InvEulerFactor p 1) *
        (∏ p ∈ Q, Lchi3InvEulerFactor p 1) = ∏ p ∈ primeSet (z - 1), Lchi3InvEulerFactor p 1 := by
      rw [← Finset.prod_union hdisj_24, hunion_24]
    have hlo := (hL_bd 24).1
    have hhi := (hL_bd (z - 1)).2
    rw [le_div_iff₀ hcL_pos]
    have hq_nn : 0 ≤ ∏ p ∈ Q, Lchi3InvEulerFactor p 1 :=
      Finset.prod_nonneg fun p hp => (Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl).le
    calc (∏ p ∈ Q, Lchi3InvEulerFactor p 1) * cL
        ≤ (∏ p ∈ Q, Lchi3InvEulerFactor p 1) * (∏ p ∈ primeSet 24, Lchi3InvEulerFactor p 1) :=
          mul_le_mul_of_nonneg_left hlo hq_nn
      _ = ∏ p ∈ primeSet (z - 1), Lchi3InvEulerFactor p 1 := by rw [mul_comm, hsplit]
      _ ≤ CL := hhi
  have hprod_td_le : ∏ p ∈ primeSet (z - 1), (1 - typeIDensity p) ≤
      2 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by
    rw [← hunion_24, Finset.prod_union hdisj_24]
    calc (∏ p ∈ primeSet 24, (1 - typeIDensity p)) * (∏ p ∈ Q, (1 - typeIDensity p))
        ≤ 1 * (2 * ∏ p ∈ Q, (1 - idealTypeIDensity p)) :=
          mul_le_mul h24_le1 hQ_le
            (Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le)
            (by norm_num)
      _ = 2 * ((∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ Q, Lchi3InvEulerFactor p 1)) := by
          rw [one_mul, hQ_ideal_eq]
      _ ≤ 2 * ((K24 / Real.log ((z - 1 : ℕ) : ℝ)) * (CL / cL)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hQ_inv_le hQ_L_le
            (Finset.prod_nonneg fun p hp => (Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl).le)
            (div_nonneg hK24_pos.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z - 1 by omega))))
      _ = 2 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by ring
  have hlog_pos : 0 < Real.log ((z - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z - 1 by omega))
  have hfirst : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - typeIDensity p)) ≤
      4 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by
    rw [← Finset.prod_union hdisj_Y, hunion_Y]
    have hnn : 0 ≤ 2 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by positivity
    linarith [show 4 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) =
      2 * (2 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ)) by ring]
  have hP_diff := abs_prod_one_sub_typeIDensity_sub_ideal_le hY P (fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    exact ⟨hmem.2, (Finset.mem_Ico.mp hmem.1).1⟩)
  have hP_ideal_pos : 0 < ∏ p ∈ P, (1 - idealTypeIDensity p) :=
    Finset.prod_pos fun p hp => by
      unfold idealTypeIDensity; rw [sub_sub_cancel]; exact idealLocalSurvival_pos (Finset.mem_filter.mp hp).2
  have hP_lo : (1 - 24 / (Y : ℝ)) * (∏ p ∈ P, (1 - idealTypeIDensity p)) ≤
      ∏ p ∈ P, (1 - typeIDensity p) := by
    have := (abs_sub_le_iff.mp hP_diff).2
    linarith
  -- Wait: at Y = 24, 1 - 24/Y = 0! Use `abs_prod_one_sub_typeIDensity_sub_ideal_le` with `Q` instead, or `Y >= 48`!
  -- Actually, `∏_{p ∈ primeSet Y} (1 - typeIDensity p) * ∏_{p ∈ P} (1 - idealTypeIDensity p)`
  -- <= `∏_{p ∈ primeSet 24} (1 - typeIDensity p) * ∏_{p ∈ (24, Y]} (1 - typeIDensity p) * ∏_{p ∈ P} (1 - idealTypeIDensity p)`
  -- <= `1 * (2 * ∏_{p ∈ (24, Y]} (1 - idealTypeIDensity p)) * ∏_{p ∈ P} (1 - idealTypeIDensity p)`
  -- = `2 * ∏_{p ∈ Q} (1 - idealTypeIDensity p)`!!
  have hsecond : (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p)) ≤
      4 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by
    set QY := (Finset.Ico 25 (Y + 1)).filter Nat.Prime
    have hdisj_24Y : Disjoint (primeSet 24) QY := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion_24Y : primeSet 24 ∪ QY = primeSet Y := by
      ext p; simp only [Finset.mem_union, primeSet, QY, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      by_cases hp : p.Prime
      · have := hp.two_le; simp [hp]; omega
      · simp [hp]
    have hdisj_QYP : Disjoint QY P := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have a := (Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hunion_QYP : QY ∪ P = Q := by
      ext p; simp only [Finset.mem_union, QY, P, Q, Finset.mem_filter, Finset.mem_Ico]
      by_cases hp : p.Prime
      · simp [hp]; omega
      · simp [hp]
    have hQY_diff := abs_prod_one_sub_typeIDensity_sub_ideal_le (Y := 24) le_rfl QY (fun p hp => by
      have hmem := Finset.mem_filter.mp hp
      exact ⟨hmem.2, (Finset.mem_Ico.mp hmem.1).1⟩)
    have hQY_le : ∏ p ∈ QY, (1 - typeIDensity p) ≤ 2 * ∏ p ∈ QY, (1 - idealTypeIDensity p) := by
      have h1 := (abs_sub_le_iff.mp hQY_diff).1
      have h24_one : (24 : ℝ) / ((24 : ℕ) : ℝ) = 1 := by norm_num
      rw [h24_one] at h1
      linarith
    have hQY_nn : 0 ≤ ∏ p ∈ QY, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    calc (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p))
        = (∏ p ∈ primeSet 24, (1 - typeIDensity p)) * (∏ p ∈ QY, (1 - typeIDensity p)) *
            (∏ p ∈ P, (1 - idealTypeIDensity p)) := by
          rw [← hunion_24Y, Finset.prod_union hdisj_24Y]
      _ ≤ (1 * (2 * ∏ p ∈ QY, (1 - idealTypeIDensity p))) * (∏ p ∈ P, (1 - idealTypeIDensity p)) := by
          refine mul_le_mul_of_nonneg_right ?_ hP_ideal_pos.le
          exact mul_le_mul h24_le1 hQY_le hQY_nn (by norm_num)
      _ = 2 * (∏ p ∈ Q, (1 - idealTypeIDensity p)) := by
          rw [one_mul, mul_assoc, ← Finset.prod_union hdisj_QYP, hunion_QYP]
      _ = 2 * ((∏ p ∈ Q, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ Q, Lchi3InvEulerFactor p 1)) := by
          rw [hQ_ideal_eq]
      _ ≤ 2 * ((K24 / Real.log ((z - 1 : ℕ) : ℝ)) * (CL / cL)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul hQ_inv_le hQ_L_le
            (Finset.prod_nonneg fun p hp => (Lchi3InvEulerFactor_pos (Finset.mem_filter.mp hp).2 le_rfl).le)
            (div_nonneg hK24_pos.le hlog_pos.le)
      _ ≤ 4 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by
          have hnn : 0 ≤ K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) := by positivity
          linarith [show 2 * (K24 / Real.log ((z - 1 : ℕ) : ℝ) * (CL / cL)) =
            2 * (K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ)) by ring,
            show 4 * K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ) =
            4 * (K24 * (CL / cL) / Real.log ((z - 1 : ℕ) : ℝ)) by ring]
  exact ⟨hfirst, hsecond⟩

/-! ## Section 2: Multi-Interval Brun-Hooley Combinatorial Sieve -/

/-- Indicator `1` if `n` has no prime divisor in `S`, else `0`. -/
def indNoDiv (S : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ S, ¬ p ∣ n then 1 else 0

/-- Single-block Brun upper-sieve weight of truncation parameter `r`. -/
def brunPlus (S : Finset ℕ) (r : ℕ) (n : ℕ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * r),
    (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0)

/-- Single-block Brun lower-sieve weight of truncation parameter `r`. -/
def brunMinus (S : Finset ℕ) (r : ℕ) (n : ℕ) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 2 * r + 1),
    (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0)

lemma indNoDiv_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ indNoDiv S n := by
  unfold indNoDiv; split_ifs <;> norm_num

lemma indNoDiv_le_one (S : Finset ℕ) (n : ℕ) : indNoDiv S n ≤ 1 := by
  unfold indNoDiv; split_ifs <;> norm_num

private lemma prod_primes_dvd_of_forall_dvd {T : Finset ℕ} {n : ℕ}
    (hpr : ∀ p ∈ T, p.Prime) (hdvd : ∀ p ∈ T, p ∣ n) : (∏ p ∈ T, p) ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp)) (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

lemma indNoDiv_biUnion {J : ℕ} (S : Fin J → Finset ℕ) (n : ℕ) :
    indNoDiv (Finset.univ.biUnion S) n = ∏ j : Fin J, indNoDiv (S j) n := by
  unfold indNoDiv
  split_ifs with h
  · symm
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with hj
    · rfl
    · exfalso; exact hj fun p hp => h p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩)
  · push Not at h
    obtain ⟨p, hp, hpn⟩ := h
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    split_ifs with hj
    · exfalso; exact hj p hpj hpn
    · rfl

lemma indNoDiv_le_brunPlus {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r n : ℕ) :
    indNoDiv S n ≤ brunPlus S r n := by
  set D := S.filter (fun p => p ∣ n)
  have h1 : indNoDiv S n = if D = ∅ then 1 else 0 := by
    unfold indNoDiv
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2
      ext p; simp only [D, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact h1 p
    · exfalso; apply h1
      intro p hp hpn
      have : p ∈ D := Finset.mem_filter.mpr ⟨hp, hpn⟩
      rw [h2] at this; exact Finset.notMem_empty p this
    · rfl
  have h2 : brunPlus S r n = ∑ T ∈ D.powerset.filter (fun T => T.card ≤ 2 * r), (-1 : ℝ) ^ T.card := by
    unfold brunPlus
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have heq : (S.powerset.filter (fun T => T.card ≤ 2 * r)).filter (fun T => (∏ p ∈ T, p) ∣ n) =
        D.powerset.filter (fun T => T.card ≤ 2 * r) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hTS, hcard⟩, hdvd⟩
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨hTS hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩, hcard⟩
      · rintro ⟨hTD, hcard⟩
        refine ⟨⟨fun p hp => (Finset.mem_filter.mp (hTD hp)).1, hcard⟩, ?_⟩
        exact prod_primes_dvd_of_forall_dvd (fun p hp => hS p (Finset.mem_filter.mp (hTD hp)).1)
          (fun p hp => (Finset.mem_filter.mp (hTD hp)).2)
    rw [heq]
  rw [h1, h2]
  exact indicator_empty_le_brun_upper D r

lemma brunMinus_le_indNoDiv {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (r n : ℕ) :
    brunMinus S r n ≤ indNoDiv S n := by
  set D := S.filter (fun p => p ∣ n)
  have h1 : indNoDiv S n = if D = ∅ then 1 else 0 := by
    unfold indNoDiv
    by_cases h : D = ∅
    · rw [ite_eq_left h, ite_eq_left]
      intro p hp hpn
      have : p ∈ D := Finset.mem_filter.mpr ⟨hp, hpn⟩
      rw [h] at this; exact Finset.notMem_empty p this
    · rw [ite_eq_right h, ite_eq_right]
      intro hall
      apply h
      ext p; simp only [D, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact hall p
  have h2 : brunMinus S r n = ∑ T ∈ D.powerset.filter (fun T => T.card ≤ 2 * r + 1), (-1 : ℝ) ^ T.card := by
    unfold brunMinus
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have heq : (S.powerset.filter (fun T => T.card ≤ 2 * r + 1)).filter (fun T => (∏ p ∈ T, p) ∣ n) =
        D.powerset.filter (fun T => T.card ≤ 2 * r + 1) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hTS, hcard⟩, hdvd⟩
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨hTS hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩, hcard⟩
      · rintro ⟨hTD, hcard⟩
        refine ⟨⟨fun p hp => (Finset.mem_filter.mp (hTD hp)).1, hcard⟩, ?_⟩
        exact prod_primes_dvd_of_forall_dvd (fun p hp => hS p (Finset.mem_filter.mp (hTD hp)).1)
          (fun p hp => (Finset.mem_filter.mp (hTD hp)).2)
    rw [heq]
  rw [h1, h2]
  exact brun_lower_le_indicator_empty D r

/-- Telescoping product identity for any `J >= 1` and `a : Fin J -> ℝ`:
    `prod_{j} a j = a 0 - sum_{j > 0} (prod_{i < j} a i) * (1 - a j)`. -/
lemma prod_fin_telescoping {J : ℕ} (hJ : 0 < J) (a : Fin J → ℝ) :
    (∏ j : Fin J, a j) =
      a ⟨0, hJ⟩ - ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
        (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) * (1 - a j) := by
  have hgen : ∀ k : ℕ, (hk : k < J) →
      (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 ≤ k), a i) =
        a ⟨0, hJ⟩ - ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 ≤ k),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) * (1 - a j) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : Finset.univ.filter (fun i : Fin J => i.1 ≤ 0) = {⟨0, hJ⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      have h2 : Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 ≤ 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [h1, h2, Finset.prod_singleton, Finset.sum_empty, sub_zero]
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hprod_split :
          Finset.univ.filter (fun i : Fin J => i.1 ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun i : Fin J => i.1 ≤ m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot_p : ⟨m + 1, hm⟩ ∉ Finset.univ.filter (fun i : Fin J => i.1 ≤ m) := by simp
      have hsum_split :
          Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 ≤ m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot_s : ⟨m + 1, hm⟩ ∉ Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 ≤ m) := by simp
      have hlt_eq : Finset.univ.filter (fun i : Fin J => i.1 < (⟨m + 1, hm⟩ : Fin J).1) =
          Finset.univ.filter (fun i : Fin J => i.1 ≤ m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hprod_split, Finset.prod_insert hnot_p, hsum_split, Finset.sum_insert hnot_s, hlt_eq]
      set P_m := ∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 ≤ m), a i
      linarith [show a ⟨m + 1, hm⟩ * P_m = P_m - P_m * (1 - a ⟨m + 1, hm⟩) by ring]
  have htop := hgen (J - 1) (by omega)
  have hall1 : Finset.univ.filter (fun i : Fin J => i.1 ≤ J - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hall2 : Finset.univ.filter (fun j : Fin J => 0 < j.1 ∧ j.1 ≤ J - 1) =
      Finset.univ.filter (fun j : Fin J => 0 < j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hall1, hall2] at htop
  exact htop

/-- Multi-interval Brun upper bound on `indNoDiv (univ.biUnion S) n`. -/
lemma multi_brun_upper_indicator {J : ℕ} {S : Fin J → Finset ℕ}
    (hS : ∀ j, ∀ p ∈ S j, p.Prime) (r : Fin J → ℕ) (n : ℕ) :
    indNoDiv (Finset.univ.biUnion S) n ≤ ∏ j : Fin J, brunPlus (S j) (r j) n := by
  rw [indNoDiv_biUnion]
  gcongr with j _
  · exact fun _ _ => indNoDiv_nonneg _ _
  · exact indNoDiv_le_brunPlus (hS j) (r j) n

/-- Multi-interval Brun lower bound on `indNoDiv (univ.biUnion S) n`. -/
lemma multi_brun_lower_indicator {J : ℕ} (hJ : 0 < J) {S : Fin J → Finset ℕ}
    (hS : ∀ j, ∀ p ∈ S j, p.Prime) (r : Fin J → ℕ) (n : ℕ) :
    brunMinus (S ⟨0, hJ⟩) (r ⟨0, hJ⟩) n -
      ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
        (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
          (1 - brunMinus (S j) (r j) n) ≤
    indNoDiv (Finset.univ.biUnion S) n := by
  rw [indNoDiv_biUnion, prod_fin_telescoping hJ]
  have h0 := brunMinus_le_indNoDiv (hS ⟨0, hJ⟩) (r ⟨0, hJ⟩) n
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
      (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), indNoDiv (S i) n) *
        (1 - indNoDiv (S j) n) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
        (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
          (1 - brunMinus (S j) (r j) n) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hprod_le : (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), indNoDiv (S i) n) ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n := by
      gcongr with i _
      · exact fun _ _ => indNoDiv_nonneg _ _
      · exact indNoDiv_le_brunPlus (hS i) (r i) n
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n :=
      Finset.prod_nonneg fun i _ => le_trans (indNoDiv_nonneg _ _) (indNoDiv_le_brunPlus (hS i) (r i) n)
    have h1_le : 1 - indNoDiv (S j) n ≤ 1 - brunMinus (S j) (r j) n := by
      linarith [brunMinus_le_indNoDiv (hS j) (r j) n]
    have h1_nn : 0 ≤ 1 - indNoDiv (S j) n := by linarith [indNoDiv_le_one (S j) n]
    exact mul_le_mul hprod_le h1_le h1_nn hprod_nn
  linarith

/-! ## Section 3: Multi-Interval Brun-Hooley Fundamental Lemma & Thin-Strip Bounds -/

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  gcongr with i hi
  · exact fun i hi => by linarith [hx i hi]
  · linarith [Real.add_one_le_exp (x i)]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg] at h1
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
  have h3 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀' hpos).mpr h2
  have h4 : 1 / (1 - x) - 1 ≤ 2 * x := by
    rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma prod_one_sub_ge_exp_neg_two_sum {P : Finset ℕ} {g : ℕ → ℝ}
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hg1 : ∀ p ∈ P, g p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ P, g p) ≤ ∏ p ∈ P, (1 - g p) := by
  have hsum : -2 * ∑ p ∈ P, g p = ∑ p ∈ P, (-2 * g p) := by rw [Finset.mul_sum]
  rw [hsum, Real.exp_sum]
  gcongr with p hp
  have h0 := hg0 p hp
  have h1 := hg1 p hp
  have hexp : 1 + 2 * g p ≤ Real.exp (2 * g p) := by linarith [Real.add_one_le_exp (2 * g p)]
  have hmul : 1 ≤ (1 - g p) * (1 + 2 * g p) := by nlinarith
  have hpos : 0 < Real.exp (2 * g p) := Real.exp_pos _
  rw [show (-2 * g p : ℝ) = -(2 * g p) by ring, Real.exp_neg]
  have hle : 1 ≤ (1 - g p) * Real.exp (2 * g p) :=
    le_trans hmul (mul_le_mul_of_nonneg_left hexp (by linarith))
  have := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
  rw [one_mul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at this
  exact this

private lemma factorial_tail_le_pow_div {S : ℝ} (hS : 0 ≤ S) (m K : ℕ) :
    ∑ k ∈ Finset.Icc (m + 1) K, S ^ k / ((k.factorial : ℕ) : ℝ) ≤
      (S ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ)) * Real.exp S :=
  sum_pow_div_factorial_tail_le hS m K

/-- Stirling-free elementary upper bound: `S^m / m! <= (3 * S / m)^m` for `m >= 1` and `S >= 0`.
    Proof: `m^m / m! <= exp(m) <= 3^m`. -/
private lemma pow_div_factorial_le {S : ℝ} (hS : 0 ≤ S) {m : ℕ} (hm : 1 ≤ m) :
    S ^ m / ((m.factorial : ℕ) : ℝ) ≤ (3 * S / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hexp_ge : (m : ℝ) ^ m / ((m.factorial : ℕ) : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) hm_pos.le m
  have h3 : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc Real.exp (m : ℝ) = Real.exp ((m : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he3 m
  have hfac_ge : (m : ℝ) ^ m / (3 : ℝ) ^ m ≤ ((m.factorial : ℕ) : ℝ) := by
    have hle := le_trans hexp_ge h3
    rw [div_le_iff₀ hfac_pos] at hle
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [div_pow, mul_pow, div_le_div_iff₀ hfac_pos (by positivity)]
  have hmul : (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * ((m.factorial : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hfac_ge
    linarith
  calc S ^ m * (m : ℝ) ^ m
      ≤ S ^ m * ((3 : ℝ) ^ m * ((m.factorial : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (pow_nonneg hS m)
    _ = (3 : ℝ) ^ m * S ^ m * ((m.factorial : ℕ) : ℝ) := by ring

/-- Expanding a product of truncated alternating sums over pairwise disjoint prime sets `S j`. -/
private lemma multi_brun_prod_expand {J : ℕ} (I : Finset (Fin J))
    {S : Fin J → Finset ℕ} (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (m : Fin J → ℕ) (f : Finset ℕ → ℝ)
    (hf_mul : ∀ A B, Disjoint A B → f (A ∪ B) = f A * f B) (hf_empty : f ∅ = 1) :
    (∏ j ∈ I, ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
        (-1 : ℝ) ^ T.card * f T) =
      ∑ Ttuple ∈ Fintype.piFinset (fun j : I => (S j.1).powerset.filter (fun T => T.card ≤ m j.1)),
        (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card * f (Finset.univ.biUnion Ttuple) := by
  rw [← Finset.prod_coe_sort I (fun j => ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
      (-1 : ℝ) ^ T.card * f T)]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun Ttuple hT => ?_
  rw [Fintype.mem_piFinset] at hT
  have hpw : Pairwise fun (i j : I) => Disjoint (Ttuple i) (Ttuple j) := by
    intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact (hdisj hne).mono
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT i)).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1)
  have hcard : (Finset.univ.biUnion Ttuple).card = ∑ j : I, (Ttuple j).card :=
    Finset.card_biUnion (fun i _ j _ hij => hpw hij)
  have hf_prod : (∏ j : I, f (Ttuple j)) = f (Finset.univ.biUnion Ttuple) := by
    have hgen : ∀ (A : Finset I), (∏ j ∈ A, f (Ttuple j)) = f (A.biUnion Ttuple) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [hf_empty]
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.biUnion_insert, ih]
        have hd : Disjoint (Ttuple a) (s.biUnion Ttuple) :=
          Finset.disjoint_right.mpr fun p hp => by
            obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp hp
            exact Finset.disjoint_right.mp (hpw (show a ≠ b from fun h => ha (h ▸ hb))) hpb
        exact (hf_mul _ _ hd).symm
    exact hgen Finset.univ
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard, hf_prod]

/-- Injectivity of `Ttuple ↦ univ.biUnion Ttuple` when `Ttuple j ⊆ S j` and `S` are pairwise disjoint. -/
private lemma biUnion_piFinset_injOn {J : ℕ} (I : Finset (Fin J))
    {S : Fin J → Finset ℕ} (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (m : Fin J → ℕ) :
    Set.InjOn (fun (Ttuple : I → Finset ℕ) => Finset.univ.biUnion Ttuple)
      (Fintype.piFinset (fun j : I => (S j.1).powerset.filter (fun T => T.card ≤ m j.1)) : Set _) := by
  intro t1 ht1 t2 ht2 heq
  dsimp only at heq
  rw [Finset.mem_coe, Fintype.mem_piFinset] at ht1 ht2
  funext j
  ext p
  constructor
  · intro hp
    have hmem : p ∈ Finset.univ.biUnion t1 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩
    rw [heq] at hmem
    obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hmem
    by_cases hkj : k = j
    · rwa [← hkj]
    · exfalso
      have hne : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
      have hpS1 : p ∈ S j.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (ht1 j)).1 hp
      have hpS2 : p ∈ S k.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (ht2 k)).1 hpk
      exact Finset.disjoint_left.mp (hdisj hne) hpS2 hpS1
  · intro hp
    have hmem : p ∈ Finset.univ.biUnion t2 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩
    rw [← heq] at hmem
    obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hmem
    by_cases hkj : k = j
    · rwa [← hkj]
    · exfalso
      have hne : k.1 ≠ j.1 := fun h => hkj (Subtype.ext h)
      have hpS1 : p ∈ S k.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (ht1 k)).1 hpk
      have hpS2 : p ∈ S j.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (ht2 j)).1 hp
      exact Finset.disjoint_left.mp (hdisj hne) hpS1 hpS2

/-- Multiplicativity of the divisibility indicator `T ↦ if (∏ p ∈ T, p) ∣ n then 1 else 0`
    on pairwise disjoint sets of primes. -/
private lemma indDvd_union_primes {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime) (n : ℕ) :
    (if (∏ p ∈ A ∪ B, p) ∣ n then (1 : ℝ) else 0) =
      (if (∏ p ∈ A, p) ∣ n then (1 : ℝ) else 0) * (if (∏ p ∈ B, p) ∣ n then (1 : ℝ) else 0) := by
  rw [Finset.prod_union hdisj]
  have hcop : Nat.Coprime (∏ p ∈ A, p) (∏ p ∈ B, p) :=
    Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hA p hp) (hB q hq)).mpr (fun h => Finset.disjoint_left.mp hdisj hp (h ▸ hq))
  have hiff : ((∏ p ∈ A, p) * ∏ p ∈ B, p) ∣ n ↔ (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ B, p) ∣ n :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
     fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
  by_cases h1 : (∏ p ∈ A, p) ∣ n <;> by_cases h2 : (∏ p ∈ B, p) ∣ n <;> simp [hiff, h1, h2]

/-- Pointwise multi-interval Brun upper and lower sieve comparison for any nonnegative weight `w`
    and multiplicative density `g` on pairwise disjoint prime intervals `S : Fin J -> Finset ℕ`. -/
lemma multi_brun_weight_abs_sub_le {N J : ℕ} (hJ : 0 < J)
    {S : Fin J → Finset ℕ} (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hS : ∀ j, ∀ p ∈ S j, p.Prime) (r : Fin J → ℕ)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (g : ℕ → ℝ) (hg0 : ∀ j, ∀ p ∈ S j, 0 ≤ g p) (hg1 : ∀ j, ∀ p ∈ S j, g p ≤ 1 / 2)
    (gd : ℝ) (hgd : 0 ≤ gd) (d : ℕ) (hd_cop : ∀ j, ∀ p ∈ S j, ¬ p ∣ d)
    (hsum_eps : (∑ j : Fin J,
      ((∑ p ∈ S j, g p) ^ (2 * r j + 1) / (((2 * r j + 1).factorial : ℕ) : ℝ) *
        Real.exp (∑ p ∈ S j, g p)) / (∏ p ∈ S j, (1 - g p))) ≤ 1 / 2) :
    let P_all := Finset.univ.biUnion S
    let U_all := (Fintype.piFinset (fun j : Fin J =>
      (S j).powerset.filter (fun T => T.card ≤ 2 * r j + 1))).image
      (fun Ttuple => Finset.univ.biUnion Ttuple)
    let rem : Finset ℕ → ℝ := fun U =>
      (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ U, p) ∣ n), w n) -
        M0 * gd * (∏ p ∈ U, g p)
    let a : Fin J → ℝ := fun j => ∏ p ∈ S j, (1 - g p)
    let eps : Fin J → ℝ := fun j =>
      (∑ p ∈ S j, g p) ^ (2 * r j + 1) / (((2 * r j + 1).factorial : ℕ) : ℝ) *
        Real.exp (∑ p ∈ S j, g p)
    |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), w n * indNoDiv P_all n) -
        M0 * gd * (∏ j : Fin J, a j)| ≤
      M0 * gd * max (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j))
        (eps ⟨0, hJ⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
            (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) +
      (2 * (J : ℝ)) * ∑ U ∈ U_all, |rem U| := by
  classical
  intro P_all U_all rem a eps
  have ha_pos : ∀ j : Fin J, 0 < a j := fun j =>
    Finset.prod_pos fun p hp => by linarith [hg1 j p hp]
  have ha_le1 : ∀ j : Fin J, a j ≤ 1 := fun j => by
    calc ∏ p ∈ S j, (1 - g p) ≤ ∏ _p ∈ S j, (1 : ℝ) := by
          gcongr with p hp
          · exact fun p hp => by linarith [hg1 j p hp]
          · linarith [hg0 j p hp]
      _ = 1 := by simp
  have heps_nn : ∀ j : Fin J, 0 ≤ eps j := fun j => by
    dsimp only [eps]
    have hG : 0 ≤ ∑ p ∈ S j, g p := Finset.sum_nonneg fun p hp => hg0 j p hp
    positivity
  -- Truncated Euler products `Eplus j` and `Eminus j`.
  set Eplus : Fin J → ℝ := fun j =>
    ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ 2 * r j), (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p
  set Eminus : Fin J → ℝ := fun j =>
    ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ 2 * r j + 1), (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p
  have hEp_diff : ∀ j : Fin J, |Eplus j - a j| ≤ eps j := fun j => by
    have h1 := abs_truncated_euler_prod_sub_le (S j) g (fun p hp => hg0 j p hp) (2 * r j)
    have h2 := factorial_tail_le_pow_div (Finset.sum_nonneg fun p hp => hg0 j p hp) (2 * r j) (S j).card
    exact le_trans h1 h2
  have hEm_diff : ∀ j : Fin J, |Eminus j - a j| ≤ eps j := fun j => by
    have h1 := abs_truncated_euler_prod_sub_le (S j) g (fun p hp => hg0 j p hp) (2 * r j + 1)
    have hG : 0 ≤ ∑ p ∈ S j, g p := Finset.sum_nonneg fun p hp => hg0 j p hp
    have hsub : Finset.Icc (2 * r j + 2) (S j).card ⊆ Finset.Icc (2 * r j + 1) (S j).card :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    have h2 : ∑ k ∈ Finset.Icc (2 * r j + 2) (S j).card,
          (∑ p ∈ S j, g p) ^ k / ((k.factorial : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc (2 * r j + 1) (S j).card,
          (∑ p ∈ S j, g p) ^ k / ((k.factorial : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    exact le_trans h1 (le_trans h2 (factorial_tail_le_pow_div hG (2 * r j) (S j).card))
  have hEp_nn : ∀ j : Fin J, 0 ≤ Eplus j := fun j => by
    have hbd := (abs_sub_le_iff.mp (hEp_diff j)).2
    have hle : eps j / a j ≤ 1 / 2 := by
      have h1 := Finset.single_le_sum (f := fun i : Fin J => eps i / a i)
        (fun i _ => div_nonneg (heps_nn i) (ha_pos i).le) (Finset.mem_univ j)
      have h2 : ∑ i : Fin J, eps i / a i ≤ 1 / 2 := hsum_eps
      linarith
    have heps_le : eps j ≤ a j / 2 := by
      rw [div_le_iff₀ (ha_pos j)] at hle; linarith
    linarith [ha_pos j]
  -- Helper: expanding a product of `brunPlus`/`brunMinus` over any subset `I ⊆ Finset.univ`.
  have hexpand_sub : ∀ (I : Finset (Fin J)) (m : Fin J → ℕ), (∀ j ∈ I, m j ≤ 2 * r j + 1) →
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * (∏ j ∈ I, ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
            (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0))) -
        M0 * gd * (∏ j ∈ I, ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p)| ≤
      ∑ U ∈ U_all, |rem U| := by
    intro I m hm_le
    set PiI := Fintype.piFinset (fun j : I => (S j.1).powerset.filter (fun T => T.card ≤ m j.1))
    have hmain_eq :
        (∏ j ∈ I, ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) =
        ∑ Ttuple ∈ PiI, (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
          ∏ p ∈ Finset.univ.biUnion Ttuple, g p :=
      multi_brun_prod_expand I hdisj m (fun T => ∏ p ∈ T, g p)
        (fun A B h => Finset.prod_union h) Finset.prod_empty
    have hsum_eq :
        (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * (∏ j ∈ I, ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
            (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0))) =
        ∑ Ttuple ∈ PiI, (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter
              (fun n => (d * ∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n), w n := by
      have hpt : ∀ n : ℕ,
          (∏ j ∈ I, ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
            (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0)) =
          ∑ Ttuple ∈ PiI, (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
            (if (∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n then 1 else 0) := by
        intro n
        rw [← Finset.prod_coe_sort I (fun j => ∑ T ∈ (S j).powerset.filter (fun T => T.card ≤ m j),
            (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0))]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun Ttuple hT => ?_
        rw [Fintype.mem_piFinset] at hT
        have hpw : Pairwise fun (i j : I) => Disjoint (Ttuple i) (Ttuple j) := by
          intro i j hij
          have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          exact (hdisj hne).mono
            (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT i)).1)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1)
        have hcard : (Finset.univ.biUnion Ttuple).card = ∑ j : I, (Ttuple j).card :=
          Finset.card_biUnion (fun i _ j _ hij => hpw hij)
        have hind : (∏ j : I, (if (∏ p ∈ Ttuple j, p) ∣ n then (1 : ℝ) else 0)) =
            (if (∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n then 1 else 0) := by
          have hgen : ∀ (A : Finset I),
              (∏ j ∈ A, (if (∏ p ∈ Ttuple j, p) ∣ n then (1 : ℝ) else 0)) =
              (if (∏ p ∈ A.biUnion Ttuple, p) ∣ n then 1 else 0) := by
            intro A
            induction A using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.biUnion_insert, ih]
              have hd : Disjoint (Ttuple a) (s.biUnion Ttuple) :=
                Finset.disjoint_right.mpr fun p hp => by
                  obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp hp
                  exact Finset.disjoint_right.mp (hpw (show a ≠ b from fun h => ha (h ▸ hb))) hpb
              have hApr : ∀ p ∈ Ttuple a, p.Prime := fun p hp =>
                hS a.1 p (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT a)).1 hp)
              have hBpr : ∀ p ∈ s.biUnion Ttuple, p.Prime := fun p hp => by
                obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
                exact hS b.1 p (Finset.mem_powerset.mp (Finset.mem_filter.mp (hT b)).1 hpb)
              exact (indDvd_union_primes hd hApr hBpr n).symm
          exact hgen Finset.univ
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard, hind]
      simp_rw [hpt]
      trans (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
        ∑ Ttuple ∈ PiI, w n * ((-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
          if (∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n then 1 else 0))
      · refine Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Ttuple hT => ?_
      rw [Fintype.mem_piFinset] at hT
      have hcop : Nat.Coprime d (∏ p ∈ Finset.univ.biUnion Ttuple, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        have hpS : p ∈ S j.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (hT j)).1 hpj
        exact ((hS j.1 p hpS).coprime_iff_not_dvd.mpr (hd_cop j.1 p hpS)).symm
      calc ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
              w n * ((-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
                if (∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n then 1 else 0)
          = (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
              ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
                (if (∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n then w n else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        _ = (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
              ∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
                (fun n => (∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n), w n := by
            rw [← Finset.sum_filter]
        _ = (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
              ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter
                (fun n => (d * ∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n), w n := by
            congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext n; simp only [Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,
                   fun ⟨h1, h23⟩ => ⟨⟨h1, dvd_trans (dvd_mul_right _ _) h23⟩,
                     dvd_trans (dvd_mul_left _ _) h23⟩⟩
    rw [hsum_eq, hmain_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have htri : |∑ Ttuple ∈ PiI,
        ((-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
          (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter
              (fun n => (d * ∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n), w n) -
          M0 * gd * ((-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
            ∏ p ∈ Finset.univ.biUnion Ttuple, g p))| ≤
        ∑ Ttuple ∈ PiI, |rem (Finset.univ.biUnion Ttuple)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun Ttuple _ => ?_)
      have hfac : (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
          (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter
              (fun n => (d * ∏ p ∈ Finset.univ.biUnion Ttuple, p) ∣ n), w n) -
          M0 * gd * ((-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card *
            ∏ p ∈ Finset.univ.biUnion Ttuple, g p) =
          (-1 : ℝ) ^ (Finset.univ.biUnion Ttuple).card * rem (Finset.univ.biUnion Ttuple) := by
        dsimp only [rem]; ring
      rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine le_trans htri ?_
    have hinj := biUnion_piFinset_injOn I hdisj m
    rw [← Finset.sum_image (f := fun U => |rem U|)
      (g := fun (Ttuple : I → Finset ℕ) => Finset.univ.biUnion Ttuple)
      (fun x hx y hy h => hinj hx hy h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro U hU
    obtain ⟨Ttuple, hT, rfl⟩ := Finset.mem_image.mp hU
    rw [Fintype.mem_piFinset] at hT
    rw [Finset.mem_image]
    refine ⟨fun j : Fin J => if hj : j ∈ I then Ttuple ⟨j, hj⟩ else ∅, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      split_ifs with hj
      · have hTj := Finset.mem_filter.mp (hT ⟨j, hj⟩)
        exact Finset.mem_filter.mpr ⟨hTj.1, le_trans hTj.2 (hm_le j hj)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
    · ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hpj⟩
        split_ifs at hpj with hj
        · exact ⟨⟨j, hj⟩, hpj⟩
        · exact absurd hpj (Finset.notMem_empty p)
      · rintro ⟨⟨j, hj⟩, hpj⟩
        exact ⟨j, by simp [hj, hpj]⟩
  -- Upper bound via `multi_brun_upper_indicator`.
  have hupper :
      (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), w n * indNoDiv P_all n) -
        M0 * gd * (∏ j : Fin J, a j) ≤
      M0 * gd * (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j)) +
        ∑ U ∈ U_all, |rem U| := by
    have h1 : (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), w n * indNoDiv P_all n) ≤
        ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * (∏ j : Fin J, brunPlus (S j) (r j) n) :=
      Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (multi_brun_upper_indicator hS r n) (hw n)
    have h2 := hexpand_sub Finset.univ (fun j => 2 * r j) (fun j _ => by omega)
    have h2' := (abs_sub_le_iff.mp h2).1
    have hEp_prod : (∏ j : Fin J, Eplus j) - (∏ j : Fin J, a j) ≤
        2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j) := by
      have hle_fac : ∏ j : Fin J, Eplus j ≤ (∏ j : Fin J, a j) * ∏ j : Fin J, (1 + eps j / a j) := by
        rw [← Finset.prod_mul_distrib]
        gcongr with j _
        · exact fun j _ => hEp_nn j
        · have := (abs_sub_le_iff.mp (hEp_diff j)).1
          have hpos := ha_pos j
          have heq : a j * (1 + eps j / a j) = a j + eps j := by field_simp [hpos.ne']
          linarith
      have hexp := prod_one_add_le_exp_sum Finset.univ (fun j => eps j / a j)
        (fun j _ => div_nonneg (heps_nn j) (ha_pos j).le)
      have hexp2 := exp_sub_one_le_two_mul
        (Finset.sum_nonneg fun j _ => div_nonneg (heps_nn j) (ha_pos j).le) hsum_eps
      have ha_prod_nn : 0 ≤ ∏ j : Fin J, a j := Finset.prod_nonneg fun j _ => (ha_pos j).le
      calc (∏ j : Fin J, Eplus j) - (∏ j : Fin J, a j)
          ≤ (∏ j : Fin J, a j) * (Real.exp (∑ j : Fin J, eps j / a j) - 1) := by
            have := mul_le_mul_of_nonneg_left hexp ha_prod_nn
            linarith
        _ ≤ (∏ j : Fin J, a j) * (2 * ∑ j : Fin J, eps j / a j) :=
            mul_le_mul_of_nonneg_left hexp2 ha_prod_nn
        _ = 2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j) := by ring
    have hMgd_nn : 0 ≤ M0 * gd := mul_nonneg hM0 hgd
    have h3 := mul_le_mul_of_nonneg_left hEp_prod hMgd_nn
    dsimp only [brunPlus, Eplus] at h1 h2' h3
    linarith
  -- Lower bound via `multi_brun_lower_indicator`.
  have hlower :
      M0 * gd * (∏ j : Fin J, a j) -
        (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), w n * indNoDiv P_all n) ≤
      M0 * gd * (eps ⟨0, hJ⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
            (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) +
        (2 * (J : ℝ)) * ∑ U ∈ U_all, |rem U| := by
    have h1 : (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
        w n * (brunMinus (S ⟨0, hJ⟩) (r ⟨0, hJ⟩) n -
          ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
              (1 - brunMinus (S j) (r j) n))) ≤
        ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), w n * indNoDiv P_all n :=
      Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_left (multi_brun_lower_indicator hJ hS r n) (hw n)
    -- Remainder bound for `j = 0` (`brunMinus (S 0)`).
    have hrem0 : M0 * gd * Eminus ⟨0, hJ⟩ -
        (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * brunMinus (S ⟨0, hJ⟩) (r ⟨0, hJ⟩) n) ≤
        ∑ U ∈ U_all, |rem U| := by
      have h := hexpand_sub {⟨0, hJ⟩} (fun j => 2 * r j + 1) (fun _ _ => le_rfl)
      simp only [Finset.prod_singleton] at h
      exact (abs_sub_le_iff.mp h).2
    -- Remainder bound for each `j > 0`: rewrite `(∏_{i < j} B⁺_i) * (1 - B⁻_j)` as `(∏_{i < j} B⁺_i) - (∏_{i < j} B⁺_i) * B⁻_j`.
    have hrem_j : ∀ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
        (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
            (1 - brunMinus (S j) (r j) n))) -
        M0 * gd * ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) * (1 - Eminus j)) ≤
        2 * ∑ U ∈ U_all, |rem U| := by
      intro j hj
      set Ilt := Finset.univ.filter (fun i : Fin J => i.1 < j.1)
      have hj_not : j ∉ Ilt := by simp [Ilt]
      have hA := hexpand_sub Ilt (fun i => 2 * r i) (fun _ _ => by omega)
      have hB := hexpand_sub (insert j Ilt) (fun i => if i = j then 2 * r j + 1 else 2 * r i)
        (fun i _ => by by_cases h : i = j <;> simp [h])
      have hB_prod_m : (∏ i ∈ insert j Ilt, ∑ T ∈ (S i).powerset.filter
            (fun T => T.card ≤ (if i = j then 2 * r j + 1 else 2 * r i)),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p) =
          (∏ i ∈ Ilt, Eplus i) * Eminus j := by
        rw [Finset.prod_insert hj_not, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := fun h => hj_not (h ▸ hi)
          simp only [hne, ↓reduceIte, Eplus]
        · simp only [↓reduceIte, Eminus]
      have hB_prod_n : ∀ n : ℕ,
          (∏ i ∈ insert j Ilt, ∑ T ∈ (S i).powerset.filter
            (fun T => T.card ≤ (if i = j then 2 * r j + 1 else 2 * r i)),
            (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0)) =
          (∏ i ∈ Ilt, brunPlus (S i) (r i) n) * brunMinus (S j) (r j) n := by
        intro n
        rw [Finset.prod_insert hj_not, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := fun h => hj_not (h ▸ hi)
          simp only [hne, ↓reduceIte, brunPlus]
        · simp only [↓reduceIte, brunMinus]
      simp_rw [hB_prod_n] at hB
      rw [hB_prod_m] at hB
      have hsplit_sum :
          (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            w n * ((∏ i ∈ Ilt, brunPlus (S i) (r i) n) * (1 - brunMinus (S j) (r j) n))) =
          (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            w n * (∏ i ∈ Ilt, brunPlus (S i) (r i) n)) -
          (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            w n * ((∏ i ∈ Ilt, brunPlus (S i) (r i) n) * brunMinus (S j) (r j) n)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      have hA1 := (abs_sub_le_iff.mp hA).1
      have hB2 := (abs_sub_le_iff.mp hB).2
      rw [hsplit_sum]
      have hA1' : (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            w n * (∏ i ∈ Ilt, brunPlus (S i) (r i) n)) -
          M0 * gd * (∏ i ∈ Ilt, Eplus i) ≤ ∑ U ∈ U_all, |rem U| := hA1
      linarith [show M0 * gd * ((∏ i ∈ Ilt, Eplus i) * (1 - Eminus j)) =
        M0 * gd * (∏ i ∈ Ilt, Eplus i) - M0 * gd * ((∏ i ∈ Ilt, Eplus i) * Eminus j) by ring]
    -- Combine `h1`, `hrem0`, `hrem_j`, and telescope `∏ a` via `prod_fin_telescoping hJ`.
    have hsum_rem_j :
        (∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            w n * ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
              (1 - brunMinus (S j) (r j) n))) -
        M0 * gd * (∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) * (1 - Eminus j)) ≤
        ((Finset.univ.filter (fun j : Fin J => 0 < j.1)).card : ℝ) * (2 * ∑ U ∈ U_all, |rem U|) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
              ((∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
                w n * ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
                  (1 - brunMinus (S j) (r j) n))) -
               M0 * gd * ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) *
                 (1 - Eminus j)))
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1), (2 * ∑ U ∈ U_all, |rem U|) :=
            Finset.sum_le_sum hrem_j
        _ = ((Finset.univ.filter (fun j : Fin J => 0 < j.1)).card : ℝ) * (2 * ∑ U ∈ U_all, |rem U|) := by
            simp
    have hcard_lt : (Finset.univ.filter (fun j : Fin J => 0 < j.1)).card ≤ J - 1 := by
      have hnot : (⟨0, hJ⟩ : Fin J) ∉ Finset.univ.filter (fun j : Fin J => 0 < j.1) := by simp
      have hss : Finset.univ.filter (fun j : Fin J => 0 < j.1) ⊆ Finset.univ.erase ⟨0, hJ⟩ := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hj), Finset.mem_univ j⟩
      calc (Finset.univ.filter (fun j : Fin J => 0 < j.1)).card
          ≤ (Finset.univ.erase (⟨0, hJ⟩ : Fin J)).card := Finset.card_le_card hss
        _ = J - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hrem_tot :
        (∑ U ∈ U_all, |rem U|) +
          ((Finset.univ.filter (fun j : Fin J => 0 < j.1)).card : ℝ) * (2 * ∑ U ∈ U_all, |rem U|) ≤
        (2 * (J : ℝ)) * ∑ U ∈ U_all, |rem U| := by
      have hnn : 0 ≤ ∑ U ∈ U_all, |rem U| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hcardR : ((Finset.univ.filter (fun j : Fin J => 0 < j.1)).card : ℝ) ≤ (J : ℝ) - 1 := by
        have h1 : ((Finset.univ.filter (fun j : Fin J => 0 < j.1)).card : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard_lt
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
        exact h1
      nlinarith
    -- Main-term telescoping difference bound.
    have hmain_lo :
        (∏ j : Fin J, a j) -
          (Eminus ⟨0, hJ⟩ - ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) * (1 - Eminus j)) ≤
        eps ⟨0, hJ⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
            (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j) := by
      rw [prod_fin_telescoping hJ a]
      have h0 : a ⟨0, hJ⟩ - Eminus ⟨0, hJ⟩ ≤ eps ⟨0, hJ⟩ := (abs_sub_le_iff.mp (hEm_diff ⟨0, hJ⟩)).2
      have hj_le : ∀ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) * (1 - Eminus j) -
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) * (1 - a j) ≤
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
            (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j) := by
        intro j _
        set Ilt := Finset.univ.filter (fun i : Fin J => i.1 < j.1)
        have hprod_a_nn : 0 ≤ ∏ i ∈ Ilt, a i := Finset.prod_nonneg fun i _ => (ha_pos i).le
        have hsum_Ilt_le : ∑ i ∈ Ilt, eps i / a i ≤ 1 / 2 :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ilt)
            fun i _ _ => div_nonneg (heps_nn i) (ha_pos i).le) hsum_eps
        have hEp_le_fac : ∏ i ∈ Ilt, Eplus i ≤ (∏ i ∈ Ilt, a i) * Real.exp (∑ i ∈ Ilt, eps i / a i) := by
          calc ∏ i ∈ Ilt, Eplus i
              ≤ (∏ i ∈ Ilt, a i) * ∏ i ∈ Ilt, (1 + eps i / a i) := by
                rw [← Finset.prod_mul_distrib]
                gcongr with i _
                · exact fun i _ => hEp_nn i
                · have := (abs_sub_le_iff.mp (hEp_diff i)).1
                  have hpos := ha_pos i
                  have heq : a i * (1 + eps i / a i) = a i + eps i := by field_simp [hpos.ne']
                  linarith
            _ ≤ (∏ i ∈ Ilt, a i) * Real.exp (∑ i ∈ Ilt, eps i / a i) :=
                mul_le_mul_of_nonneg_left
                  (prod_one_add_le_exp_sum Ilt (fun i => eps i / a i)
                    (fun i _ => div_nonneg (heps_nn i) (ha_pos i).le)) hprod_a_nn
        have hexp_sub : Real.exp (∑ i ∈ Ilt, eps i / a i) - 1 ≤ 2 * ∑ i ∈ Ilt, eps i / a i :=
          exp_sub_one_le_two_mul
            (Finset.sum_nonneg fun i _ => div_nonneg (heps_nn i) (ha_pos i).le) hsum_Ilt_le
        have hexp_le2 : Real.exp (∑ i ∈ Ilt, eps i / a i) ≤ 2 := by linarith
        have hEp_le2a : ∏ i ∈ Ilt, Eplus i ≤ 2 * ∏ i ∈ Ilt, a i := by
          have := mul_le_mul_of_nonneg_left hexp_le2 hprod_a_nn
          linarith
        have hEp_sub : (∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i) ≤
            (∏ i ∈ Ilt, a i) * (2 * ∑ i ∈ Ilt, eps i / a i) := by
          have := mul_le_mul_of_nonneg_left hexp_sub hprod_a_nn
          linarith
        have h1_sub_aj_nn : 0 ≤ 1 - a j := by linarith [ha_le1 j]
        have h1_sub_aj_le1 : 1 - a j ≤ 1 := by linarith [ha_pos j]
        have hEm_sub : a j - Eminus j ≤ eps j := (abs_sub_le_iff.mp (hEm_diff j)).2
        have hEp_Ilt_nn : 0 ≤ ∏ i ∈ Ilt, Eplus i := Finset.prod_nonneg fun i _ => hEp_nn i
        have hsplit : (∏ i ∈ Ilt, Eplus i) * (1 - Eminus j) - (∏ i ∈ Ilt, a i) * (1 - a j) =
            ((∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i)) * (1 - a j) +
            (∏ i ∈ Ilt, Eplus i) * (a j - Eminus j) := by ring
        rw [hsplit]
        have hterm1 : ((∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i)) * (1 - a j) ≤
            (∏ i ∈ Ilt, a i) * (2 * ∑ i ∈ Ilt, eps i / a i) := by
          by_cases hsign : 0 ≤ (∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i)
          · calc ((∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i)) * (1 - a j)
                ≤ ((∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i)) * 1 :=
                  mul_le_mul_of_nonneg_left h1_sub_aj_le1 hsign
              _ ≤ (∏ i ∈ Ilt, a i) * (2 * ∑ i ∈ Ilt, eps i / a i) := by linarith
          · push Not at hsign
            have hneg : ((∏ i ∈ Ilt, Eplus i) - (∏ i ∈ Ilt, a i)) * (1 - a j) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hsign.le h1_sub_aj_nn
            have hpos_rhs : 0 ≤ (∏ i ∈ Ilt, a i) * (2 * ∑ i ∈ Ilt, eps i / a i) :=
              mul_nonneg hprod_a_nn (mul_nonneg (by norm_num)
                (Finset.sum_nonneg fun i _ => div_nonneg (heps_nn i) (ha_pos i).le))
            linarith
        have hterm2 : (∏ i ∈ Ilt, Eplus i) * (a j - Eminus j) ≤ (∏ i ∈ Ilt, a i) * (2 * eps j) := by
          calc (∏ i ∈ Ilt, Eplus i) * (a j - Eminus j)
              ≤ (∏ i ∈ Ilt, Eplus i) * eps j := mul_le_mul_of_nonneg_left hEm_sub hEp_Ilt_nn
            _ ≤ (2 * ∏ i ∈ Ilt, a i) * eps j := mul_le_mul_of_nonneg_right hEp_le2a (heps_nn j)
            _ = (∏ i ∈ Ilt, a i) * (2 * eps j) := by ring
        linarith
      have hsum_j := Finset.sum_le_sum hj_le
      rw [Finset.sum_sub_distrib] at hsum_j
      linarith
    have h1_expand :
        (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * (brunMinus (S ⟨0, hJ⟩) (r ⟨0, hJ⟩) n -
            ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
              (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
                (1 - brunMinus (S j) (r j) n))) =
        (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
          w n * brunMinus (S ⟨0, hJ⟩) (r ⟨0, hJ⟩) n) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
            w n * ((∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), brunPlus (S i) (r i) n) *
              (1 - brunMinus (S j) (r j) n)) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => by ring
    rw [h1_expand] at h1
    have hMgd_nn : 0 ≤ M0 * gd := mul_nonneg hM0 hgd
    have hmain_lo' := mul_le_mul_of_nonneg_left hmain_lo hMgd_nn
    linarith [show M0 * gd * ((∏ j : Fin J, a j) -
        (Eminus ⟨0, hJ⟩ - ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) * (1 - Eminus j))) =
      M0 * gd * (∏ j : Fin J, a j) - M0 * gd * Eminus ⟨0, hJ⟩ +
        M0 * gd * (∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), Eplus i) * (1 - Eminus j)) by ring]
  rw [abs_sub_le_iff]
  have hMgd_nn : 0 ≤ M0 * gd := mul_nonneg hM0 hgd
  have hrem_nn : 0 ≤ ∑ U ∈ U_all, |rem U| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2J : (1 : ℝ) ≤ 2 * (J : ℝ) := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  constructor
  · have hmax1 : M0 * gd * (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j)) ≤
        M0 * gd * max (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j))
          (eps ⟨0, hJ⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
              (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hMgd_nn
    nlinarith
  · have hmax2 : M0 * gd * (eps ⟨0, hJ⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
          (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
            (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) ≤
        M0 * gd * max (2 * (∏ j : Fin J, a j) * (∑ j : Fin J, eps j / a j))
          (eps ⟨0, hJ⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin J => 0 < j.1),
            (∏ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), a i) *
              (2 * (∑ i ∈ Finset.univ.filter (fun i : Fin J => i.1 < j.1), eps i / a i) + 2 * eps j)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hMgd_nn
    linarith

end

end HeathBrown2001


