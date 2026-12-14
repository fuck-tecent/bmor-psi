import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtHalaszB2

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology MeasureTheory
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

/-!
# MrtHalaszC: Halász Mean-Value Theorem (`c_H = 1 / 20`)

Completes Halász's Mean-Value Theorem from `MrtHalaszB2.tenenbaum_A1_L2_bound` and
`MrtSieve.primes_in_Ioc_le_brun_titchmarsh`:
1. Elementary bound `‖S(⌊e^v⌋)‖ ≤ ‖A₁(e^v)‖ / v + 5 e^v / v` (no Stirling / calculus).
2. Prime-sum decomposition `‖A₁(log M)‖ ≤ ∑_{p ≤ M} log p * ‖S(M / p)‖ + 96 M`.
3. Short-interval Brun–Titchmarsh averaging in the `v = log u` variable (zero change of variables).
4. AM-GM integral Cauchy–Schwarz + `η`-split giving the odd-supported Halász bound (`c = 1/8 ≥ 1/20`).
5. Peeling powers of `2` (`n = 2^a * m`, `Odd m`) yielding **`halasz_mean_value_bound`** matching
   `L1Interface.HalaszMeanValueHyp` (`c_H = 1 / 20`, `T^(-1/4) + (log M)^(-1/4)`).
-/

/-- Unweighted truncated sum `S(N) = ∑_{n=1}^N g(n)`. -/
def S_sum (g : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, g n

lemma norm_S_sum_le {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) (N : ℕ) :
    ‖S_sum g N‖ ≤ (N : ℝ) := by
  unfold S_sum
  refine (norm_sum_le _ _).trans ?_
  calc
    (∑ n ∈ Finset.Icc 1 N, ‖g n‖) ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn => hg n (Finset.mem_Icc.mp hn).1
    _ = (N : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]; simp

/-! ## Section 1: Elementary Bound `‖S(⌊e^v⌋)‖ ≤ ‖A₁(e^v)‖ / v + 5 e^v / v` -/

private lemma sum_inv_sqrt_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hprod : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by linarith
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by linarith
      rw [div_le_iff₀ hk1_pos]
      nlinarith
    linarith

lemma norm_S_sum_le_A1_div {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {v : ℝ} (hv : Real.log 2 ≤ v) :
    ‖S_sum g ⌊Real.exp v⌋₊‖ ≤ ‖A1_sum g v‖ / v + 5 * Real.exp v / v := by
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.log_pos (by norm_num)) hv
  set N : ℕ := ⌊Real.exp v⌋₊
  have hN2 : 2 ≤ N := by
    refine Nat.le_floor ?_
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hv
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le_exp : (N : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hv_sub_logN : v - Real.log (N : ℝ) ≤ 1 := by
    have hlt : Real.exp v < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp v)
    have h2N : Real.exp v ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hlog := Real.log_le_log (Real.exp_pos v) h2N
    rw [Real.log_exp, Real.log_mul (by norm_num) hN_pos.ne'] at hlog
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    linarith
  have hdiff : ‖(v : ℂ) * S_sum g N - A1_sum g v‖ ≤ 5 * Real.exp v := by
    have hrew : (v : ℂ) * S_sum g N - A1_sum g v =
        ∑ n ∈ Finset.Icc 1 N, g n * (((v - Real.log (n : ℝ) : ℝ) : ℂ)) := by
      unfold S_sum A1_sum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_; push_cast; ring
    rw [hrew]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        ‖g n * (((v - Real.log (n : ℝ) : ℝ) : ℂ))‖ ≤ (v - Real.log (N : ℝ)) + 2 * Real.sqrt (N : ℝ) / Real.sqrt (n : ℝ) := by
      intro n hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast hnN)
      have hlogN_le : Real.log (N : ℝ) ≤ v := by
        simpa [Real.log_exp] using Real.log_le_log hN_pos hN_le_exp
      have hnn : 0 ≤ v - Real.log (n : ℝ) := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      have h1 : ‖g n‖ * (v - Real.log (n : ℝ)) ≤ v - Real.log (n : ℝ) :=
        (mul_le_mul_of_nonneg_right (hg n (by omega)) hnn).trans_eq (one_mul _)
      have hlog_div : Real.log (N : ℝ) - Real.log (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / Real.sqrt (n : ℝ) := by
        rw [← Real.log_div hN_pos.ne' hn_pos.ne']
        have h2 : Real.log ((N : ℝ) / (n : ℝ)) = 2 * Real.log (Real.sqrt ((N : ℝ) / (n : ℝ))) := by
          rw [Real.log_sqrt (by positivity)]; ring
        rw [h2, Real.sqrt_div hN_pos.le, mul_div_assoc]
        have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hN_pos hn_pos))
        rw [Real.sqrt_div hN_pos.le] at h3
        linarith
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hsum2 : (∑ n ∈ Finset.Icc 1 N, 2 * Real.sqrt (N : ℝ) / Real.sqrt (n : ℝ)) ≤ 4 * (N : ℝ) := by
      have hrew2 : (∑ n ∈ Finset.Icc 1 N, 2 * Real.sqrt (N : ℝ) / Real.sqrt (n : ℝ)) =
          (2 * Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew2]
      calc
        (2 * Real.sqrt (N : ℝ)) * _ ≤ (2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (by positivity)
        _ = 4 * (Real.sqrt (N : ℝ) ^ 2) := by ring
        _ = 4 * (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]
    nlinarith
  have htri : v * ‖S_sum g N‖ ≤ ‖A1_sum g v‖ + 5 * Real.exp v := by
    have h1 := norm_add_le ((v : ℂ) * S_sum g N - A1_sum g v) (A1_sum g v)
    rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le] at h1
    linarith
  rw [← add_div, le_div_iff₀ hv_pos]
  linarith

/-! ## Section 2: Prime-Sum Decomposition of `A₁(log M)` -/

lemma norm_A1_sum_le_prime_sum {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (hg1 : g 1 = 1) (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) {M : ℕ} (hM : 2 ≤ M) :
    ‖A1_sum g (Real.log (M : ℝ))‖ ≤
      (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖) + 96 * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hfl : ⌊Real.exp (Real.log (M : ℝ))⌋₊ = M := by
    rw [Real.exp_log hM_pos, Nat.floor_natCast]
  have hconv : A1_sum g (Real.log (M : ℝ)) =
      ∑ d ∈ Finset.Icc 1 M, lambdaG g d * S_sum g (M / d) := by
    unfold A1_sum
    rw [hfl]
    have h1 : (∑ n ∈ Finset.Icc 1 M, g n * (Real.log (n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, if d ∣ n then lambdaG g d * g (n / d) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      rw [← sum_divisors_lambdaG_mul hg_mul hg1 hn1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdn, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), (Nat.le_of_dvd (by omega) hdn).trans hnM⟩, hdn⟩
      · rintro ⟨_, hdn⟩; exact ⟨hdn, by omega⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter]
    unfold S_sum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hnI
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdn) hd_pos, Nat.div_le_div_right hnM⟩
    · intro n₁ h1 n₂ h2 heq
      have hd1 := (Finset.mem_filter.mp h1).2; have hd2 := (Finset.mem_filter.mp h2).2
      calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hd1).symm
        _ = d * (n₂ / d) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd2
    · intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
        (Nat.mul_le_mul_left d hmM).trans (Nat.mul_div_le M d)⟩, dvd_mul_right d m⟩,
        Nat.mul_div_cancel_left m hd_pos⟩
    · intro _ _; rfl
  rw [hconv]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Nat.Prime]
  refine (norm_add_le _ _).trans ?_
  have hP_eq : (Finset.Icc 1 M).filter Nat.Prime = (Finset.Icc 2 M).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
  have hprime_bd : ‖∑ d ∈ (Finset.Icc 1 M).filter Nat.Prime, lambdaG g d * S_sum g (M / d)‖ ≤
      ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖ := by
    rw [hP_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hpp := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [lambdaG_prime g hpp, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    have h1 : ‖g p‖ * Real.log (p : ℝ) ≤ Real.log (p : ℝ) :=
      (mul_le_mul_of_nonneg_right (hg p hpp.pos) hlog_nn).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hcomp_bd : ‖∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d.Prime), lambdaG g d * S_sum g (M / d)‖ ≤
      96 * (M : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ d.Prime),
        ‖lambdaG g d * S_sum g (M / d)‖ ≤ (M : ℝ) * (‖lambdaG g d‖ / (d : ℝ)) := by
      intro d hd
      rw [norm_mul]
      have hS : ‖S_sum g (M / d)‖ ≤ (M : ℝ) / (d : ℝ) :=
        (norm_S_sum_le hg (M / d)).trans Nat.cast_div_le
      calc
        ‖lambdaG g d‖ * ‖S_sum g (M / d)‖ ≤ ‖lambdaG g d‖ * ((M : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hS (norm_nonneg _)
        _ = (M : ℝ) * (‖lambdaG g d‖ / (d : ℝ)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have htail := sum_norm_lambdaG_not_prime_div_le hg hg2 M
    linarith [mul_le_mul_of_nonneg_left htail hM_pos.le]
  linarith

/-! ## Section 3: Short-Interval Brun–Titchmarsh Averaging in the `v = log u` Variable -/

/-- Brun–Titchmarsh prime-log sum bound on geometric block `(⌊M₁(1+δ)^j⌋, ⌊M₁(1+δ)^{j+1}⌋]`. -/
private lemma bt_geom_block_log_le {M₁ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4)
    (hM1_ge_12 : 12 / (δ ^ 2) ≤ (M₁ : ℝ)) (j : ℕ) :
    let R : ℕ → ℝ := fun k => (M₁ : ℝ) * (1 + δ) ^ k
    let P_end : ℕ → ℕ := fun k => ⌊R k⌋₊
    (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) ≤ 160 * δ * R j := by
  intro R P_end
  have h1d_ge1 : (1 : ℝ) ≤ (1 + δ) ^ j := one_le_pow₀ (by linarith)
  have hRj_ge12 : 12 / (δ ^ 2) ≤ R j := by
    dsimp [R]; nlinarith [hM1_ge_12]
  have hRj_ge192 : (192 : ℝ) ≤ R j := by
    have : (192 : ℝ) ≤ 12 / (δ ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hPj_le : (P_end j : ℝ) ≤ R j := Nat.floor_le (by positivity)
  have hPj_gt : R j - 1 < (P_end j : ℝ) := by
    have := Nat.lt_floor_add_one (R j); change R j < (P_end j : ℝ) + 1 at this; linarith
  have hPj1_le : (P_end (j + 1) : ℝ) ≤ R j * (1 + δ) := by
    have h1 : R (j + 1) = R j * (1 + δ) := by dsimp [R]; rw [pow_succ]; ring
    rw [← h1]; exact Nat.floor_le (by positivity)
  have hPj1_gt : R j * (1 + δ) - 1 < (P_end (j + 1) : ℝ) := by
    have h1 : R (j + 1) = R j * (1 + δ) := by dsimp [R]; rw [pow_succ]; ring
    have := Nat.lt_floor_add_one (R (j + 1))
    change R (j + 1) < (P_end (j + 1) : ℝ) + 1 at this
    rw [h1] at this; linarith
  have hδRj_ge48 : (48 : ℝ) ≤ δ * R j := by
    have := mul_le_mul_of_nonneg_left hRj_ge12 hδ0.le
    have hEq : δ * (12 / (δ ^ 2)) = 12 / δ := by field_simp [hδ0.ne']
    have h12 : (48 : ℝ) ≤ 12 / δ := by rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hPj_le_Pj1 : P_end j ≤ P_end (j + 1) := Nat.floor_mono (by
    dsimp [R]; rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (M₁ : ℝ) * (1 + δ) ^ j by positivity])
  set H : ℕ := P_end (j + 1) - P_end j
  have hH_R : (H : ℝ) = (P_end (j + 1) : ℝ) - (P_end j : ℝ) := Nat.cast_sub hPj_le_Pj1
  have hH_ge_half : (1 / 2 : ℝ) * δ * R j ≤ (H : ℝ) := by linarith
  have hH_le_2 : (H : ℝ) ≤ 2 * δ * R j := by linarith
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hH_ge_sqrt : Real.sqrt (R j) ≤ (H : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]
    have hsq : R j ≤ ((1 / 2 : ℝ) * δ * R j) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * δ ^ 2 * R j := by
        have := mul_le_mul_of_nonneg_left hRj_ge12 (show (0 : ℝ) ≤ (1 / 4 : ℝ) * δ ^ 2 by positivity)
        have hEq : (1 / 4 : ℝ) * δ ^ 2 * (12 / (δ ^ 2)) = 3 := by field_simp [hδ0.ne']; norm_num
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ R j by linarith)
      linarith [show ((1 / 2 : ℝ) * δ * R j) ^ 2 = R j * ((1 / 4 : ℝ) * δ ^ 2 * R j) by ring]
    exact hsq.trans (pow_le_pow_left₀ (by positivity) hH_ge_half 2)
  have hlogH_ge : Real.log (R j) / 2 ≤ Real.log (H : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hH_ge_sqrt
    rwa [Real.log_sqrt (by linarith)] at h1
  have hlogR_pos : 0 < Real.log (R j) := Real.log_pos (by linarith)
  have hbt := primes_in_Ioc_le_brun_titchmarsh (P_end j) hH4
  rw [Nat.add_sub_cancel' hPj_le_Pj1] at hbt
  have hmax_log : ∀ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
      Real.log (p : ℝ) ≤ 2 * Real.log (R j) := by
    intro p hp
    have hp_hi : (p : ℝ) ≤ R j * (1 + δ) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ (P_end (j + 1) : ℝ)).trans hPj1_le
    have hp_sq : (p : ℝ) ≤ (R j) ^ 2 := hp_hi.trans (by nlinarith)
    have h1 := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) hp_sq
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  calc
    (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime, Real.log (p : ℝ))
      ≤ ∑ _p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime, (2 * Real.log (R j)) :=
        Finset.sum_le_sum hmax_log
    _ = (((Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime).card : ℝ) * (2 * Real.log (R j)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (20 * (H : ℝ) / Real.log (H : ℝ)) * (2 * Real.log (R j)) :=
        mul_le_mul_of_nonneg_right hbt (by positivity)
    _ ≤ (20 * (2 * δ * R j) / (Real.log (R j) / 2)) * (2 * Real.log (R j)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) hlogH_ge
    _ = 160 * δ * R j := by field_simp [hlogR_pos.ne']; ring

private lemma Icc_one_eq_union_Ioc {a b : ℕ} (h : a ≤ b) :
    Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega

/-- Single interior geometric block averaging bound in the `v = log u` variable. -/
private lemma bt_geom_block_avg_le {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {M M₁ : ℕ} {δ : ℝ} (hM : 256 ≤ M) (hM1_ge1 : 1 ≤ M₁)
    (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) (hM1_ge_12 : 12 / (δ ^ 2) ≤ (M₁ : ℝ))
    (hlog1d_ge : δ / 2 ≤ Real.log (1 + δ))
    (hint_S_v : IntegrableOn (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v))
      (Set.Icc (0 : ℝ) (Real.log (M : ℝ))))
    {j : ℕ} (hRj1_leM : (M₁ : ℝ) * (1 + δ) ^ (j + 1) ≤ (M : ℝ)) :
    let R : ℕ → ℝ := fun k => (M₁ : ℝ) * (1 + δ) ^ k
    let P_end : ℕ → ℕ := fun k => ⌊R k⌋₊
    let IV : Set ℝ := Set.Icc (Real.log ((M : ℝ) / R (j + 1))) (Real.log ((M : ℝ) / R j))
    (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
      Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
    320 * (M : ℝ) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) +
    160 * δ ^ 2 * (M : ℝ) + 160 * δ * R j := by
  intro R P_end IV
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hlog1d_pos : 0 < Real.log (1 + δ) := by linarith
  have hRj_pos : 0 < R j := by dsimp [R]; positivity
  have hRj1_pos : 0 < R (j + 1) := by dsimp [R]; positivity
  have hRj1_eq : R (j + 1) = R j * (1 + δ) := by dsimp [R]; rw [pow_succ]; ring
  have ha_le_b : Real.log ((M : ℝ) / R (j + 1)) ≤ Real.log ((M : ℝ) / R j) :=
    Real.log_le_log (div_pos hM_pos hRj1_pos)
      (div_le_div_of_nonneg_left hM_pos.le hRj_pos (by rw [hRj1_eq]; nlinarith))
  have hlen : Real.log ((M : ℝ) / R j) - Real.log ((M : ℝ) / R (j + 1)) = Real.log (1 + δ) := by
    rw [← Real.log_div (div_pos hM_pos hRj_pos).ne' (div_pos hM_pos hRj1_pos).ne']
    congr 1; rw [hRj1_eq]; field_simp [hM_pos.ne', hRj_pos.ne']
  have hIV_sub : IV ⊆ Set.Icc (0 : ℝ) (Real.log (M : ℝ)) := by
    intro v hv
    obtain ⟨h1, h2⟩ := Set.mem_Icc.mp hv
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · exact (Real.log_nonneg ((one_le_div hRj1_pos).mpr hRj1_leM)).trans h1
    · have hRj1 : (1 : ℝ) ≤ R j := by
        dsimp [R]
        have h1m : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM1_ge1
        have h1d : (1 : ℝ) ≤ (1 + δ) ^ j := one_le_pow₀ (by linarith)
        nlinarith
      exact h2.trans (Real.log_le_log (div_pos hM_pos hRj_pos) (div_le_self hM_pos.le hRj1))
  have hint_S_IV : IntegrableOn (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖) IV := by
    have hmeas : Measurable (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖) :=
      ((measurable_of_countable (S_sum g)).comp
        (Monotone.measurable fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h))).norm
    refine (integrableOn_const (C := (M : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hle : Real.exp v ≤ (M : ℝ) := by
      simpa [Real.exp_log hM_pos] using Real.exp_le_exp.mpr (hIV_sub hv).2
    exact (norm_S_sum_le hg _).trans ((Nat.floor_le (Real.exp_pos v).le).trans hle)
  have hpt_S : ∀ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
      ‖S_sum g (M / p)‖ ≤
        (1 / Real.log (1 + δ)) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖) + (δ * (M : ℝ) / R j + 1) := by
    intro p hp
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp_gt : R j < (p : ℝ) := by
      have h1 : R j < (P_end j : ℝ) + 1 := Nat.lt_floor_add_one (R j)
      have h2 : (P_end j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hI.1
      linarith
    have hp_le : (p : ℝ) ≤ R (j + 1) :=
      (by exact_mod_cast hI.2 : (p : ℝ) ≤ (P_end (j + 1) : ℝ)).trans (Nat.floor_le hRj1_pos.le)
    have hMp_hi : ((M / p : ℕ) : ℝ) ≤ (M : ℝ) / R j :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left hM_pos.le hRj_pos hp_gt.le)
    have hMp_lo : (M : ℝ) / R (j + 1) - 1 ≤ ((M / p : ℕ) : ℝ) := by
      have h1 : (M : ℝ) / R (j + 1) ≤ (M : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_left hM_pos.le (by exact_mod_cast (by omega : 0 < p)) hp_le
      have h2 : (M : ℝ) / (p : ℝ) - 1 < ((M / p : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod M p
        have hmod : M % p < p := Nat.mod_lt M (by omega)
        have hcast : (p : ℝ) * ((M / p : ℕ) : ℝ) + ((M % p : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hdiv
        have hmodR : ((M % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast (by omega : 0 < p))]; linarith
      linarith
    have hdiff_v : ∀ v ∈ IV, ‖S_sum g (M / p)‖ ≤ ‖S_sum g ⌊Real.exp v⌋₊‖ + (δ * (M : ℝ) / R j + 1) := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := Set.mem_Icc.mp hv
      have hexp_lo : (M : ℝ) / R (j + 1) ≤ Real.exp v := by
        simpa [Real.exp_log (div_pos hM_pos hRj1_pos)] using Real.exp_le_exp.mpr hv1
      have hexp_hi : Real.exp v ≤ (M : ℝ) / R j := by
        simpa [Real.exp_log (div_pos hM_pos hRj_pos)] using Real.exp_le_exp.mpr hv2
      have hfl_hi : (⌊Real.exp v⌋₊ : ℝ) ≤ (M : ℝ) / R j := (Nat.floor_le (Real.exp_pos v).le).trans hexp_hi
      have hfl_lo : (M : ℝ) / R (j + 1) - 1 ≤ (⌊Real.exp v⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp v); linarith
      have hS_diff : ‖S_sum g (M / p) - S_sum g ⌊Real.exp v⌋₊‖ ≤ |((M / p : ℕ) : ℝ) - (⌊Real.exp v⌋₊ : ℝ)| := by
        set A : ℕ := M / p
        set B : ℕ := ⌊Real.exp v⌋₊
        rcases le_total A B with hAB | hBA
        · have hsub : S_sum g B - S_sum g A = ∑ n ∈ Finset.Ioc A B, g n := by
            unfold S_sum
            have hsp : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := Icc_one_eq_union_Ioc hAB
            have hdj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
              rw [Finset.disjoint_left]; intro n h1 h2
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
            rw [hsp, Finset.sum_union hdj]; ring
          rw [norm_sub_rev, hsub]
          refine (norm_sum_le _ _).trans ?_
          calc
            (∑ n ∈ Finset.Ioc A B, ‖g n‖) ≤ ∑ _n ∈ Finset.Ioc A B, (1 : ℝ) :=
              Finset.sum_le_sum fun n hn => hg n (Nat.lt_of_le_of_lt (Nat.zero_le A) (Finset.mem_Ioc.mp hn).1)
            _ = ((B - A : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc]; simp
            _ = (B : ℝ) - (A : ℝ) := Nat.cast_sub hAB
            _ ≤ |(A : ℝ) - (B : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
        · have hsub : S_sum g A - S_sum g B = ∑ n ∈ Finset.Ioc B A, g n := by
            unfold S_sum
            have hsp : Finset.Icc 1 A = Finset.Icc 1 B ∪ Finset.Ioc B A := Icc_one_eq_union_Ioc hBA
            have hdj : Disjoint (Finset.Icc 1 B) (Finset.Ioc B A) := by
              rw [Finset.disjoint_left]; intro n h1 h2
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
            rw [hsp, Finset.sum_union hdj]; ring
          rw [hsub]
          refine (norm_sum_le _ _).trans ?_
          calc
            (∑ n ∈ Finset.Ioc B A, ‖g n‖) ≤ ∑ _n ∈ Finset.Ioc B A, (1 : ℝ) :=
              Finset.sum_le_sum fun n hn => hg n (Nat.lt_of_le_of_lt (Nat.zero_le B) (Finset.mem_Ioc.mp hn).1)
            _ = ((A - B : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc]; simp
            _ = (A : ℝ) - (B : ℝ) := Nat.cast_sub hBA
            _ ≤ |(A : ℝ) - (B : ℝ)| := le_abs_self _
      have hgap : (M : ℝ) / R j - (M : ℝ) / R (j + 1) ≤ δ * (M : ℝ) / R j := by
        rw [hRj1_eq]
        have heq : (M : ℝ) / R j - (M : ℝ) / (R j * (1 + δ)) = (δ * (M : ℝ) / R j) / (1 + δ) := by
          field_simp [hRj_pos.ne', (show 1 + δ ≠ 0 by linarith)]; ring
        rw [heq]
        exact div_le_self (by positivity) (by linarith)
      have habs_le : |((M / p : ℕ) : ℝ) - (⌊Real.exp v⌋₊ : ℝ)| ≤ δ * (M : ℝ) / R j + 1 := by
        rw [abs_le]; constructor <;> linarith
      have htri := norm_add_le (S_sum g (M / p) - S_sum g ⌊Real.exp v⌋₊) (S_sum g ⌊Real.exp v⌋₊)
      rw [sub_add_cancel] at htri
      linarith
    have hconst_int1 : IntegrableOn (fun _ : ℝ => ‖S_sum g (M / p)‖) IV :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hconst_int2 : IntegrableOn (fun _ : ℝ => δ * (M : ℝ) / R j + 1) IV :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hint_mono := setIntegral_mono_on hconst_int1 (hint_S_IV.add hconst_int2) measurableSet_Icc hdiff_v
    dsimp only [Pi.add_apply] at hint_mono
    rw [setIntegral_const, integral_add hint_S_IV hconst_int2,
      setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      hlen, smul_eq_mul, smul_eq_mul] at hint_mono
    have hdiv := (le_div_iff₀' hlog1d_pos).mpr hint_mono
    refine hdiv.trans_eq ?_
    field_simp [hlog1d_pos.ne']
  have hsum_le : (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      (160 * δ * R j) *
        ((1 / Real.log (1 + δ)) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖) + (δ * (M : ℝ) / R j + 1)) := by
    refine (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpt_S p hp)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (bt_geom_block_log_le hδ0 hδ14 hM1_ge_12 j) ?_
    have hint_nn : 0 ≤ ∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
    positivity
  have hweight : R j * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖) ≤
      (M : ℝ) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on (hint_S_IV.const_mul _) ((hint_S_v.mono_set hIV_sub).const_mul _)
      measurableSet_Icc fun v hv => ?_
    have hexp_hi : Real.exp v ≤ (M : ℝ) / R j := by
      simpa [Real.exp_log (div_pos hM_pos hRj_pos)] using Real.exp_le_exp.mpr (Set.mem_Icc.mp hv).2
    have hRj_le : R j ≤ (M : ℝ) * Real.exp (-v) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos v)]
      exact (le_div_iff₀' hRj_pos).mp hexp_hi
    have hmul := mul_le_mul_of_nonneg_right hRj_le (norm_nonneg (S_sum g ⌊Real.exp v⌋₊))
    linarith [show (M : ℝ) * (‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) =
        (M : ℝ) * Real.exp (-v) * ‖S_sum g ⌊Real.exp v⌋₊‖ by ring]
  have hcoeff_le : 160 * δ / Real.log (1 + δ) ≤ 320 := by
    rw [div_le_iff₀ hlog1d_pos]; linarith
  have hint_nn : 0 ≤ ∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => norm_nonneg _
  have hterm1 : (160 * δ * R j) * ((1 / Real.log (1 + δ)) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖)) ≤
      320 * (M : ℝ) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) := by
    calc
      (160 * δ * R j) * ((1 / Real.log (1 + δ)) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖))
        = (160 * δ / Real.log (1 + δ)) * (R j * ∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖) := by ring
      _ ≤ 320 * ((M : ℝ) * ∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) :=
          mul_le_mul hcoeff_le hweight (mul_nonneg hRj_pos.le hint_nn) (by norm_num)
      _ = 320 * (M : ℝ) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) := by ring
  have hterm2 : (160 * δ * R j) * (δ * (M : ℝ) / R j + 1) = 160 * δ ^ 2 * (M : ℝ) + 160 * δ * R j := by
    field_simp [hRj_pos.ne']
  linarith [hsum_le, show (160 * δ * R j) * ((1 / Real.log (1 + δ)) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖) +
      (δ * (M : ℝ) / R j + 1)) =
      (160 * δ * R j) * ((1 / Real.log (1 + δ)) * (∫ v in IV, ‖S_sum g ⌊Real.exp v⌋₊‖)) +
      (160 * δ * R j) * (δ * (M : ℝ) / R j + 1) by ring]

/-- Short-interval averaging of `∑_{p ≤ M} log p * ‖S(M / p)‖` into `∫_0^{log M} ‖S(⌊e^v⌋)‖ e^{-v} dv`
using `MrtSieve.primes_in_Ioc_le_brun_titchmarsh`. -/
lemma sum_prime_log_S_le_integral {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {M : ℕ} {δ : ℝ} (hM : 256 ≤ M) (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4)
    (hM_big : 16 / (δ ^ 2) ≤ (M : ℝ)) :
    (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      (M : ℝ) * (2 * Real.log (1 / δ) + Real.log 16 + mertensOneBound + 640 +
        480 * δ * Real.log (M : ℝ) +
        320 * ∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  set M₁ : ℕ := ⌊16 / (δ ^ 2)⌋₊
  have h16_ge : (256 : ℝ) ≤ 16 / (δ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hM1_ge256 : 256 ≤ M₁ := Nat.le_floor h16_ge
  have hM1_leM : M₁ ≤ M := Nat.floor_le_of_le hM_big
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM1_ge_12 : 12 / (δ ^ 2) ≤ (M₁ : ℝ) := by
    have hlt : 16 / (δ ^ 2) < (M₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1 : ℝ) ≤ 4 / (δ ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hsum : 12 / (δ ^ 2) + 4 / (δ ^ 2) = 16 / (δ ^ 2) := by ring
    linarith
  -- Split primes in Icc 2 M into p ≤ M₁ and M₁ < p ≤ M
  have hsplit_P : (Finset.Icc 2 M).filter Nat.Prime =
      (Finset.Icc 2 M₁).filter Nat.Prime ∪ (Finset.Ioc M₁ M).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases hle : p ≤ M₁
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdisj_P : Disjoint ((Finset.Icc 2 M₁).filter Nat.Prime) ((Finset.Ioc M₁ M).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  rw [hsplit_P, Finset.sum_union hdisj_P]
  -- Part A: Small primes p ≤ M₁ -> ≤ M * (2 log(1/δ) + log 16 + mertensOneBound)
  have hsmall_P : (∑ p ∈ (Finset.Icc 2 M₁).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      (M : ℝ) * (2 * Real.log (1 / δ) + Real.log 16 + mertensOneBound) := by
    have hterm : ∀ p ∈ (Finset.Icc 2 M₁).filter Nat.Prime,
        Real.log (p : ℝ) * ‖S_sum g (M / p)‖ ≤ (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hS : ‖S_sum g (M / p)‖ ≤ (M : ℝ) / (p : ℝ) := (norm_S_sum_le hg (M / p)).trans Nat.cast_div_le
      calc
        Real.log (p : ℝ) * ‖S_sum g (M / p)‖ ≤ Real.log (p : ℝ) * ((M : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hS hlog_nn
        _ = (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    refine (sum_log_div_primes_le (by omega : 1 ≤ M₁)).trans ?_
    have hlogM1 : Real.log (M₁ : ℝ) ≤ 2 * Real.log (1 / δ) + Real.log 16 := by
      have hle : (M₁ : ℝ) ≤ 16 / (δ ^ 2) := Nat.floor_le (by positivity)
      have h1 := Real.log_le_log hM1_pos hle
      rw [show 16 / (δ ^ 2) = 16 * (1 / δ) ^ 2 by ring, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow] at h1
      push_cast at h1; linarith
    linarith
  -- Part B: Large primes M₁ < p ≤ M covered by geometric blocks P_j = ⌊M₁ * (1 + δ)^j⌋₊
  have hlog1d_ge : δ / 2 ≤ Real.log (1 + δ) := by
    have h1 : Real.log (1 / (1 + δ)) ≤ 1 / (1 + δ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at h1
    have h2 : δ / 2 ≤ 1 - 1 / (1 + δ) := by
      have hdiff : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp [show 1 + δ ≠ 0 by linarith]; ring
      rw [hdiff]
      exact div_le_div_of_nonneg_left hδ0.le (by linarith) (by linarith)
    linarith
  have hlog1d_pos : 0 < Real.log (1 + δ) := by linarith
  let R : ℕ → ℝ := fun j => (M₁ : ℝ) * (1 + δ) ^ j
  let P_end : ℕ → ℕ := fun j => ⌊R j⌋₊
  let J : ℕ := ⌈Real.log ((M : ℝ) / (M₁ : ℝ)) / Real.log (1 + δ)⌉₊
  have hRJ_ge : (M : ℝ) ≤ R J := by
    have h1 : Real.log ((M : ℝ) / (M₁ : ℝ)) / Real.log (1 + δ) ≤ (J : ℝ) := Nat.le_ceil _
    have h2 : Real.log ((M : ℝ) / (M₁ : ℝ)) ≤ (J : ℝ) * Real.log (1 + δ) :=
      (div_le_iff₀ hlog1d_pos).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (div_pos hM_pos hM1_pos), mul_comm, Real.exp_mul, Real.exp_log (by linarith),
      Real.rpow_natCast] at h3
    exact (div_le_iff₀ hM1_pos).mp h3 |>.trans_eq (mul_comm _ _)
  -- Helper: Brun–Titchmarsh prime-log sum on each block (P_end j, P_end (j + 1)] ≤ 160 * δ * R j
  have hblock_log : ∀ j : ℕ,
      (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) ≤ 160 * δ * R j :=
    fun j => bt_geom_block_log_le hδ0 hδ14 hM1_ge_12 j
  -- Cover (Ioc M₁ M).filter Nat.Prime by blocks j ∈ range J
  have hcover_L : (Finset.Ioc M₁ M).filter Nat.Prime ⊆
      (Finset.range J).biUnion (fun j => (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_gt, hp_le⟩ := Finset.mem_Ioc.mp hI
    have hpR_gt : (M₁ : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    have hpR_le : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_le
    -- Pick j := ⌊log(p / M₁) / log(1 + δ)⌋₊? Even simpler: let j be the largest with P_end j < p!
    have hex : ∃ j ∈ Finset.range J, P_end j < p ∧ p ≤ P_end (j + 1) := by
      have hP0 : P_end 0 = M₁ := by simp [P_end, R]
      have hPJ : M ≤ P_end J := Nat.le_floor hRJ_ge
      have hne : ((Finset.range J).filter (fun j => P_end j < p)).Nonempty := by
        by_cases hJ0 : J = 0
        · exfalso
          have : M ≤ M₁ := by rw [hJ0] at hPJ; simpa [hP0] using hPJ
          omega
        · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [hP0]⟩⟩
      let S_j := (Finset.range J).filter (fun k => P_end k < p)
      let j := S_j.max' hne
      have hj_mem := Finset.max'_mem S_j hne
      obtain ⟨hj_rng, hj_lt⟩ := Finset.mem_filter.mp hj_mem
      refine ⟨j, hj_rng, hj_lt, ?_⟩
      by_contra hgt
      push Not at hgt
      by_cases hj1_lt : j + 1 < J
      · have hle_max := Finset.le_max' S_j (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt, hgt⟩)
        omega
      · have hj1_eq : j + 1 = J := by have := Finset.mem_range.mp hj_rng; omega
        rw [hj1_eq] at hgt; omega
    obtain ⟨j, hj_rng, hlo, hhi⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨j, hj_rng, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hpp⟩⟩
  have hL_step1 : (∑ p ∈ (Finset.Ioc M₁ M).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      ∑ j ∈ Finset.range J,
        ∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖ := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover_L (fun p hp _ => by
      obtain ⟨_, _, hm⟩ := Finset.mem_biUnion.mp hp
      have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hm).2.one_lt.le)
      positivity)).trans ?_
    exact sum_biUnion_le_of_nonneg fun (p : ℕ) => by
      rcases Nat.eq_zero_or_pos p with rfl | hp1
      · simp
      · have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1); positivity
  -- Split j ∈ range J into interior blocks (R (j + 1) ≤ M) and boundary blocks (M < R (j + 1))
  -- Note: for any j ∈ range J, R j < M (by definition of J = ⌈...⌉₊)!
  have hRj_lt_M : ∀ j ∈ Finset.range J, R j ≤ (M : ℝ) := by
    intro j hj
    have hj_lt : j < J := Finset.mem_range.mp hj
    have hle_j : (j : ℝ) ≤ Real.log ((M : ℝ) / (M₁ : ℝ)) / Real.log (1 + δ) := by
      by_contra hgt
      push Not at hgt
      have : J ≤ j := Nat.ceil_le.mpr hgt.le
      omega
    have hmul : (j : ℝ) * Real.log (1 + δ) ≤ Real.log ((M : ℝ) / (M₁ : ℝ)) :=
      (le_div_iff₀ hlog1d_pos).mp hle_j
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (div_pos hM_pos hM1_pos), mul_comm, Real.exp_mul, Real.exp_log (by linarith),
      Real.rpow_natCast, le_div_iff₀ hM1_pos, mul_comm] at hexp
    exact hexp
  let J_int := (Finset.range J).filter (fun j => R (j + 1) ≤ (M : ℝ))
  let J_bnd := (Finset.range J).filter (fun j => ¬ R (j + 1) ≤ (M : ℝ))
  -- At most 1 boundary block (since R is strictly increasing and R j ≤ M < R (j + 1) uniquely determines j)!
  have hJbnd_card : J_bnd.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => ?_
    obtain ⟨hr1, hgt1⟩ := Finset.mem_filter.mp h1
    obtain ⟨hr2, hgt2⟩ := Finset.mem_filter.mp h2
    have hle1 := hRj_lt_M j₁ hr1
    have hle2 := hRj_lt_M j₂ hr2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h12 : R (j₁ + 1) ≤ R j₂ := by
        dsimp [R]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hM1_pos.le
      linarith
    · have h21 : R (j₂ + 1) ≤ R j₁ := by
        dsimp [R]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hM1_pos.le
      linarith
  have hJbnd_sum : (∑ j ∈ J_bnd, ∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤ 160 * δ * (M : ℝ) := by
    have heach : ∀ j ∈ J_bnd,
        (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
          Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤ 160 * δ * (M : ℝ) := by
      intro j _
      have hterm : ∀ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
          Real.log (p : ℝ) * ‖S_sum g (M / p)‖ ≤ Real.log (p : ℝ) * ((M : ℝ) / R j) := by
        intro p hp
        obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
        have hp_gt : R j < (p : ℝ) := by
          have h1 : P_end j + 1 ≤ p := (Finset.mem_Ioc.mp hI).1
          have h2 : R j < (P_end j : ℝ) + 1 := Nat.lt_floor_add_one (R j)
          have h3 : (P_end j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
          linarith
        have hS : ‖S_sum g (M / p)‖ ≤ (M : ℝ) / R j :=
          (norm_S_sum_le hg (M / p)).trans ((Nat.cast_div_le).trans
            (div_le_div_of_nonneg_left hM_pos.le (by positivity) hp_gt.le))
        exact mul_le_mul_of_nonneg_left hS hlog_nn
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      calc
        _ ≤ (160 * δ * R j) * ((M : ℝ) / R j) := mul_le_mul_of_nonneg_right (hblock_log j) (by positivity)
        _ = 160 * δ * (M : ℝ) := by field_simp [(show R j ≠ 0 by positivity)]
    calc
      _ ≤ ∑ _j ∈ J_bnd, (160 * δ * (M : ℝ)) := Finset.sum_le_sum heach
      _ = (J_bnd.card : ℝ) * (160 * δ * (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (160 * δ * (M : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJbnd_card) (by positivity)
      _ = 160 * δ * (M : ℝ) := one_mul _
  -- Interior blocks j ∈ J_int: average over v ∈ Icc (log(M / R(j+1))) (log(M / R j))
  let IV : ℕ → Set ℝ := fun j => Set.Icc (Real.log ((M : ℝ) / R (j + 1))) (Real.log ((M : ℝ) / R j))
  have hint_S_v : IntegrableOn (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v))
      (Set.Icc (0 : ℝ) (Real.log (M : ℝ))) := by
    have hmeas : Measurable (fun v : ℝ => ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) :=
      (((measurable_of_countable (S_sum g)).comp
        (Monotone.measurable fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h))).norm).mul (by fun_prop)
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v _
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖S_sum g ⌊Real.exp v⌋₊‖ ≤ Real.exp v :=
      (norm_S_sum_le hg _).trans (Nat.floor_le (Real.exp_pos v).le)
    calc
      ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hJint_each : ∀ j ∈ J_int,
      (∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      320 * (M : ℝ) * (∫ v in IV j, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) +
      160 * δ ^ 2 * (M : ℝ) + 160 * δ * R j := fun j hj =>
    bt_geom_block_avg_le hg hM (by omega : 1 ≤ M₁) hδ0 hδ14 hM1_ge_12 hlog1d_ge hint_S_v (Finset.mem_filter.mp hj).2
  -- Sum hJint_each over j ∈ J_int!
  have hJint_sum : (∑ j ∈ J_int, ∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      320 * (M : ℝ) * (∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) +
      320 * δ * (M : ℝ) * Real.log (M : ℝ) + 640 * (M : ℝ) := by
    refine (Finset.sum_le_sum hJint_each).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- 1. Sum of integrals over disjoint open intervals Ioo ⊆ Icc 0 (log M)
    have hsum_int : (∑ j ∈ J_int, ∫ v in IV j, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) ≤
        ∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) := by
      let IVo : ℕ → Set ℝ := fun j => Set.Ioo (Real.log ((M : ℝ) / R (j + 1))) (Real.log ((M : ℝ) / R j))
      have heq_o : ∀ j ∈ J_int,
          (∫ v in IV j, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) =
          ∫ v in IVo j, ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v) := fun j _ =>
        MeasureTheory.integral_Icc_eq_integral_Ioo
      rw [Finset.sum_congr rfl heq_o]
      have hdisj_o : Set.PairwiseDisjoint (↑J_int : Set ℕ) IVo := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        intro v hv1 hv2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h12 : R (j₁ + 1) ≤ R j₂ := by
            dsimp [R]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hM1_pos.le
          have hlog : Real.log ((M : ℝ) / R j₂) ≤ Real.log ((M : ℝ) / R (j₁ + 1)) :=
            Real.log_le_log (div_pos hM_pos (by dsimp [R]; positivity))
              (div_le_div_of_nonneg_left hM_pos.le (by dsimp [R]; positivity) h12)
          linarith [(Set.mem_Ioo.mp hv1).1, (Set.mem_Ioo.mp hv2).2]
        · have h21 : R (j₂ + 1) ≤ R j₁ := by
            dsimp [R]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hM1_pos.le
          have hlog : Real.log ((M : ℝ) / R j₁) ≤ Real.log ((M : ℝ) / R (j₂ + 1)) :=
            Real.log_le_log (div_pos hM_pos (by dsimp [R]; positivity))
              (div_le_div_of_nonneg_left hM_pos.le (by dsimp [R]; positivity) h21)
          linarith [(Set.mem_Ioo.mp hv2).1, (Set.mem_Ioo.mp hv1).2]
      have hsub_u : (⋃ j ∈ J_int, IVo j) ⊆ Set.Icc (0 : ℝ) (Real.log (M : ℝ)) := by
        intro v hv
        obtain ⟨j, hj, hvj⟩ := Set.mem_iUnion₂.mp hv
        have hRj1_leM : R (j + 1) ≤ (M : ℝ) := (Finset.mem_filter.mp hj).2
        have hRj_ge1 : (1 : ℝ) ≤ R j := by
          dsimp [R]
          have h1m : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
          have h1d : (1 : ℝ) ≤ (1 + δ) ^ j := one_le_pow₀ (by linarith)
          nlinarith
        refine Set.mem_Icc.mpr ⟨(Real.log_nonneg ((one_le_div (by dsimp [R]; positivity)).mpr hRj1_leM)).trans (Set.mem_Ioo.mp hvj).1.le,
          (Set.mem_Ioo.mp hvj).2.le.trans (Real.log_le_log (div_pos hM_pos (by dsimp [R]; positivity))
            (div_le_self hM_pos.le hRj_ge1))⟩
      rw [← MeasureTheory.integral_biUnion_finset J_int (fun _ _ => measurableSet_Ioo) hdisj_o
        (fun j hj => hint_S_v.mono_set (fun v hv => hsub_u (Set.mem_iUnion₂.mpr ⟨j, hj, hv⟩)))]
      exact setIntegral_mono_set hint_S_v (Filter.Eventually.of_forall fun _ => by positivity)
        (Filter.Eventually.of_forall fun _ h => hsub_u h)
    -- 2. Sum of 160 * δ^2 * M over j ∈ J_int (note J_int.card ≤ 2 * log M / δ + 1)
    have hcard_Jint : (J_int.card : ℝ) ≤ 2 * Real.log (M : ℝ) / δ := by
      have hle_J : J_int.card ≤ J := (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)
      by_cases hJint0 : J_int.card = 0
      · rw [hJint0, Nat.cast_zero]; positivity
      · -- Every j ∈ J_int has R (j + 1) ≤ M ⇒ (j + 1) * log(1 + δ) ≤ log(M / M₁) ≤ log M ⇒ J_int.card ≤ log M / log(1 + δ)
        have hne : J_int.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hJint0)
        let jmax := J_int.max' hne
        have hjmax := Finset.max'_mem J_int hne
        have hRmax : R (jmax + 1) ≤ (M : ℝ) := (Finset.mem_filter.mp hjmax).2
        have hcard_le : J_int.card ≤ jmax + 1 := by
          have hsub : J_int ⊆ Finset.range (jmax + 1) := fun j hj =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J_int j hj))
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        have hlog_bd : ((jmax + 1 : ℕ) : ℝ) * Real.log (1 + δ) ≤ Real.log (M : ℝ) := by
          have h1 : (1 + δ) ^ (jmax + 1) ≤ (M : ℝ) := by
            have hM1ge1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ M₁)
            dsimp [R] at hRmax
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + δ) (jmax + 1)]
          have h2 := Real.log_le_log (by positivity) h1
          rwa [Real.log_pow] at h2
        have h1 : (J_int.card : ℝ) * (δ / 2) ≤ Real.log (M : ℝ) :=
          (mul_le_mul (by exact_mod_cast hcard_le) hlog1d_ge (by positivity) (by positivity)).trans hlog_bd
        rw [le_div_iff₀ hδ0]; linarith
    have hsum_d2 : (∑ _j ∈ J_int, 160 * δ ^ 2 * (M : ℝ)) ≤ 320 * δ * (M : ℝ) * Real.log (M : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        (J_int.card : ℝ) * (160 * δ ^ 2 * (M : ℝ))
          ≤ (2 * Real.log (M : ℝ) / δ) * (160 * δ ^ 2 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_Jint (by positivity)
        _ = 320 * δ * (M : ℝ) * Real.log (M : ℝ) := by field_simp [hδ0.ne']; ring
    -- 3. Sum of 160 * δ * R j over j ∈ J_int (geometric series ≤ 640 M)
    have hsum_R : (∑ j ∈ J_int, 160 * δ * R j) ≤ 640 * (M : ℝ) := by
      by_cases hJint0 : J_int = ∅
      · rw [hJint0, Finset.sum_empty]; positivity
      · have hne : J_int.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJint0
        let jmax := J_int.max' hne
        have hjmax := Finset.max'_mem J_int hne
        have hRmax : R (jmax + 1) ≤ (M : ℝ) := (Finset.mem_filter.mp hjmax).2
        have hsub : J_int ⊆ Finset.range (jmax + 1) := fun j hj =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J_int j hj))
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [R]; positivity)).trans ?_
        have hrew : (∑ j ∈ Finset.range (jmax + 1), 160 * δ * R j) =
            (160 * δ * (M₁ : ℝ)) * ∑ j ∈ Finset.range (jmax + 1), (1 + δ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp [R]; ring
        rw [hrew, geom_sum_eq (by linarith : 1 + δ ≠ 1)]
        have hden : (1 + δ) - 1 = δ := by ring
        rw [hden]
        have heq : 160 * δ * (M₁ : ℝ) * (((1 + δ) ^ (jmax + 1) - 1) / δ) =
            160 * (R (jmax + 1) - (M₁ : ℝ)) := by
          dsimp [R]; field_simp [hδ0.ne']
        rw [heq]; linarith
    have hmul_int := mul_le_mul_of_nonneg_left hsum_int (show (0 : ℝ) ≤ 320 * (M : ℝ) by positivity)
    linarith
  have hL_tot : (∑ p ∈ (Finset.Ioc M₁ M).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖) ≤
      320 * (M : ℝ) * (∫ v in Set.Icc (0 : ℝ) (Real.log (M : ℝ)), ‖S_sum g ⌊Real.exp v⌋₊‖ * Real.exp (-v)) +
      480 * δ * (M : ℝ) * Real.log (M : ℝ) + 640 * (M : ℝ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun j => R (j + 1) ≤ (M : ℝ))
      (fun j => ∑ p ∈ (Finset.Ioc (P_end j) (P_end (j + 1))).filter Nat.Prime, Real.log (p : ℝ) * ‖S_sum g (M / p)‖)).symm
    have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
      have he256 : Real.exp 1 ≤ (256 : ℝ) :=
        (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 256)).le
      have : Real.exp 1 ≤ (M : ℝ) := he256.trans (by exact_mod_cast hM)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have h160 : 160 * δ * (M : ℝ) ≤ 160 * δ * (M : ℝ) * Real.log (M : ℝ) := by
      nlinarith [show 0 ≤ 160 * δ * (M : ℝ) by positivity]
    linarith [hL_step1, hsp, hJint_sum, hJbnd_sum]
  nlinarith [hsmall_P, hL_tot]


end

end Conjectures.Goldbach.Ogp07.Mrt
