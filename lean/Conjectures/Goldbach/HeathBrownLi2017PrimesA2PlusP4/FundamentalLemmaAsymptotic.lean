import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.FundamentalLemmaSieve

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-!
# Quantitative Fundamental Lemma & Buchstab Identity

1. `sum_inv_oddPrimesLt_le`: elementary Mertens-type upper bound
   `sum_{p in oddPrimesLt z} 2 / p <= C_M * (log (log z) + 1)`.
2. `fundamental_lemma_sift_comparison`: explicit `z₀(X)` with
   `z₀(X) >= (log X)^20` and `|S(A, z₀) - S(B, z₀)| <= X^(3/4) / (log X)^4`.
3. `buchstab_identity`: exact Buchstab identity for any weight `f : ℕ → ℝ`
   on `siftSet X z₂` vs `siftSet X z₁`.
-/

/-- Elementary Stirling-type lower bound: `r^r / r! <= exp(r)` for all `r : ℕ`. -/
lemma pow_div_factorial_le_exp (r : ℕ) :
    ((r : ℝ) ^ r) / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
  have hmem : r ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_self r)
  have hterm : ((r : ℝ) ^ r) / (r.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (r : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  exact hterm.trans hsum

/-- Elementary upper bound `liMain N <= 20 * N / log N` for all `N >= 2`. -/
private lemma liMain_le_twenty_div_log {N : ℕ} (hN : 2 ≤ N) :
    liMain N ≤ 20 * (N : ℝ) / Real.log (N : ℝ) := by
  unfold liMain
  rw [if_neg (by omega : ¬ N < 2)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlogN_ge : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  -- Term bound: n * (1 / log n - 1 / log (n + 1)) <= 1 / (log n)^2
  have hterm : ∀ n ∈ Finset.Icc 2 (N - 1),
      (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        1 / (Real.log (n : ℝ)) ^ 2 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
    have hdiff_le : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by push_cast; field_simp; ring
      linarith
    have hrew : (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
          (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp
    rw [hrew]
    have hnum_le : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
      calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
          ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hdiff_le hn_pos.le
        _ = 1 := mul_one_div_cancel hn_pos.ne'
    have hden_ge : (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hlog_le hlogn.le
    exact div_le_div₀ zero_le_one hnum_le (sq_pos_of_pos hlogn) hden_ge
  -- Split Icc 2 (N - 1) at Nat.sqrt N
  set M := Nat.sqrt N
  have hsum_le : ∑ n ∈ Finset.Icc 2 (N - 1),
        (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      4 * Real.sqrt (N : ℝ) + 8 * (N : ℝ) / Real.log (N : ℝ) := by
    set S1 := (Finset.Icc 2 (N - 1)).filter (fun n => n ≤ M)
    set S2 := (Finset.Icc 2 (N - 1)).filter (fun n => ¬ n ≤ M)
    have hsplit : ∑ n ∈ Finset.Icc 2 (N - 1), (1 / (Real.log (n : ℝ)) ^ 2) =
        (∑ n ∈ S1, (1 / (Real.log (n : ℝ)) ^ 2)) + (∑ n ∈ S2, (1 / (Real.log (n : ℝ)) ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hS1 : ∑ n ∈ S1, (1 / (Real.log (n : ℝ)) ^ 2) ≤ 4 * Real.sqrt (N : ℝ) := by
      have hterm1 : ∀ n ∈ S1, 1 / (Real.log (n : ℝ)) ^ 2 ≤ 4 := by
        intro n hn
        simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hn
        have hln : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
          hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn.1.1))
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
        nlinarith
      have hcard1 : (S1.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hsub : S1 ⊆ Finset.Icc 1 M := fun n hn => by
          simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
        have hc : S1.card ≤ M := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        have hM_le : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hN_pos.le, sq]; exact_mod_cast Nat.sqrt_le N
        exact (by exact_mod_cast hc : (S1.card : ℝ) ≤ (M : ℝ)).trans hM_le
      calc ∑ n ∈ S1, (1 / (Real.log (n : ℝ)) ^ 2)
          ≤ ∑ _n ∈ S1, (4 : ℝ) := Finset.sum_le_sum hterm1
        _ = (S1.card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.sqrt (N : ℝ) * 4 := mul_le_mul_of_nonneg_right hcard1 (by norm_num)
        _ = 4 * Real.sqrt (N : ℝ) := by ring
    have hS2 : ∑ n ∈ S2, (1 / (Real.log (n : ℝ)) ^ 2) ≤ 8 * (N : ℝ) / Real.log (N : ℝ) := by
      have hterm2 : ∀ n ∈ S2, 1 / (Real.log (n : ℝ)) ^ 2 ≤ 4 / (Real.log (N : ℝ)) ^ 2 := by
        intro n hn
        simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hn
        have hgt : M < n := by omega
        have hnsq : N < n ^ 2 := by
          have h1 : N < (M + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
          have h2 : (M + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        have hlog_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
          have h1 : Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ (2 : ℕ)) :=
            Real.log_le_log hN_pos (by exact_mod_cast hnsq.le)
          rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith
        have hsq_ge : (Real.log (N : ℝ)) ^ 2 / 4 ≤ (Real.log (n : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log (N : ℝ) / 2) hlog_ge 2
          linarith
        have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogn_pos) (sq_pos_of_pos hlogN_pos)]
        linarith
      have hcard2 : (S2.card : ℝ) ≤ (N : ℝ) := by
        have hsub : S2 ⊆ Finset.Icc 1 N := fun n hn => by
          simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
        have hc : S2.card ≤ N := by
          have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
        exact_mod_cast hc
      calc ∑ n ∈ S2, (1 / (Real.log (n : ℝ)) ^ 2)
          ≤ ∑ _n ∈ S2, (4 / (Real.log (N : ℝ)) ^ 2) := Finset.sum_le_sum hterm2
        _ = (S2.card : ℝ) * (4 / (Real.log (N : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (4 / (Real.log (N : ℝ)) ^ 2) := mul_le_mul_of_nonneg_right hcard2 (by positivity)
        _ ≤ 8 * (N : ℝ) / Real.log (N : ℝ) := by
            rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hlogN_pos) hlogN_pos]
            have h1 : (N : ℝ) * 4 * Real.log (N : ℝ) ≤ 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
              have : 4 * (1 / 2 : ℝ) ≤ 4 * Real.log (N : ℝ) := by linarith
              nlinarith [mul_pos hN_pos hlogN_pos]
            linarith
    calc ∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Icc 2 (N - 1), (1 / (Real.log (n : ℝ)) ^ 2) := Finset.sum_le_sum hterm
      _ = (∑ n ∈ S1, (1 / (Real.log (n : ℝ)) ^ 2)) + (∑ n ∈ S2, (1 / (Real.log (n : ℝ)) ^ 2)) := hsplit
      _ ≤ 4 * Real.sqrt (N : ℝ) + 8 * (N : ℝ) / Real.log (N : ℝ) := add_le_add hS1 hS2
  have hsqrt_le : 4 * Real.sqrt (N : ℝ) ≤ 8 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN_pos]
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos] at h1
      rw [Real.sqrt_eq_rpow]
      linarith
    calc 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        ≤ 4 * Real.sqrt (N : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 8 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = 8 * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
  have hcomb : (N : ℝ) / Real.log (N : ℝ) + 8 * (N : ℝ) / Real.log (N : ℝ) +
      8 * (N : ℝ) / Real.log (N : ℝ) ≤ 20 * (N : ℝ) / Real.log (N : ℝ) := by
    have h1 : (N : ℝ) / Real.log (N : ℝ) + 8 * (N : ℝ) / Real.log (N : ℝ) +
        8 * (N : ℝ) / Real.log (N : ℝ) = 17 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    have h2 : 20 * (N : ℝ) / Real.log (N : ℝ) = 20 * ((N : ℝ) / Real.log (N : ℝ)) := by ring
    have hpos : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
    linarith
  linarith

/-- Mertens-type upper bound on `sum_{p in oddPrimesLt z} 2 / p`. -/
theorem sum_inv_oddPrimesLt_le :
    ∃ C_M : ℝ, 1 ≤ C_M ∧ ∀ z : ℕ, 16 ≤ z →
      ∑ p ∈ oddPrimesLt z, (2 : ℝ) / (p : ℝ) ≤ C_M * (Real.log (Real.log (z : ℝ)) + 1) := by
  obtain ⟨C_pi, hCpi_pos, hpi⟩ := primeCountAP_grh_bound
  set C1 : ℝ := 20 + 16 * C_pi
  have hC1_pos : 0 < C1 := by positivity
  -- First show pi(N) <= C1 * N / log N for all N >= 2
  have hpi_ub : ∀ N : ℕ, 2 ≤ N →
      (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) ≤ C1 * (N : ℝ) / Real.log (N : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hgrh := hpi 1 1 N (by omega) (by decide) hN
    have hcard_eq : primeCountAP 1 1 (N : ℝ) = ((Finset.Icc 1 N).filter Nat.Prime).card := by
      unfold primeCountAP; rw [Nat.floor_natCast]; congr 1; ext p; simp [Nat.mod_one]
    rw [hcard_eq] at hgrh
    have htot1 : (Nat.totient 1 : ℝ) = 1 := by norm_num
    rw [htot1, div_one, Nat.cast_one, Real.log_one, zero_add, mul_one] at hgrh
    have hub := (abs_le.mp hgrh).2
    have hli := liMain_le_twenty_div_log hN
    have hpow_le : (N : ℝ) ^ ((25 : ℝ) / 32) ≤ 16 * (N : ℝ) / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]
      have hlog_le : Real.log (N : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 16))
        rw [Real.log_rpow hN_pos] at h1; linarith
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hcomb : (N : ℝ) ^ ((25 : ℝ) / 32) * (N : ℝ) ^ ((1 : ℝ) / 16) ≤ (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]
        calc (N : ℝ) ^ ((25 : ℝ) / 32 + (1 : ℝ) / 16)
            ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      calc (N : ℝ) ^ ((25 : ℝ) / 32) * Real.log (N : ℝ)
          ≤ (N : ℝ) ^ ((25 : ℝ) / 32) * (16 * (N : ℝ) ^ ((1 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 16 * ((N : ℝ) ^ ((25 : ℝ) / 32) * (N : ℝ) ^ ((1 : ℝ) / 16)) := by ring
        _ ≤ 16 * (N : ℝ) := mul_le_mul_of_nonneg_left hcomb (by norm_num)
    have hmul : C_pi * (N : ℝ) ^ ((25 : ℝ) / 32) ≤ (16 * C_pi) * (N : ℝ) / Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpow_le hCpi_pos.le
      calc C_pi * (N : ℝ) ^ ((25 : ℝ) / 32)
          ≤ C_pi * (16 * (N : ℝ) / Real.log (N : ℝ)) := this
        _ = (16 * C_pi) * (N : ℝ) / Real.log (N : ℝ) := by ring
    have hadd : 20 * (N : ℝ) / Real.log (N : ℝ) + (16 * C_pi) * (N : ℝ) / Real.log (N : ℝ) =
        C1 * (N : ℝ) / Real.log (N : ℝ) := by dsimp only [C1]; ring
    linarith
  -- Dyadic summation over oddPrimesLt z
  refine ⟨max 1 (40 * C1), le_max_left _ _, fun z hz => ?_⟩
  set J : ℕ := Nat.log 2 z
  have hJ_ge4 : 4 ≤ J := by
    have : 2 ^ 4 ≤ z := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hcover : oddPrimesLt z ⊆
      (Finset.Icc 1 J).biUnion (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp
    set j := Nat.log 2 p
    have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
    have hjJ : j ≤ J := Nat.log_mono_right (by omega : p ≤ z)
    have hp_ge : 2 ^ j + 1 ≤ p := by
      have hle : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
      have hne : p ≠ 2 ^ j := by
        intro heq
        have h2dvd : 2 ∣ p := by rw [heq]; exact dvd_pow_self 2 (by omega : j ≠ 0)
        have hp2 := (hp.2.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by norm_num)
        omega
      omega
    have hp_lt : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    exact ⟨j, ⟨hj1, hjJ⟩, ⟨hp_ge, hp_lt.le⟩, hp.2⟩
  have hblock : ∀ j ∈ Finset.Icc 1 J,
      ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ≤
        (8 * C1) / (j : ℝ) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hterm_le : ∀ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime,
        (2 : ℝ) / (p : ℝ) ≤ 2 / ((2 ^ j : ℕ) : ℝ) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      exact div_le_div_of_nonneg_left (by norm_num) h2j_pos (by exact_mod_cast (by omega : 2 ^ j ≤ p))
    have hcard_le : (((Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
        C1 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
      have hsub : (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime ⊆
          (Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime := fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      have hc : (((Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
          (((Finset.Icc 1 (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2j1_ge2 : 2 ≤ 2 ^ (j + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ j + 1); omega
      exact hc.trans (hpi_ub (2 ^ (j + 1)) h2j1_ge2)
    have hlog_ge : ((j : ℝ) / 2) ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2 := Real.log_two_gt_d9
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      push_cast; nlinarith
    have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; ring
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    calc ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (2 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (2 / ((2 ^ j : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (((Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (2 / ((2 ^ j : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C1 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) * (2 / ((2 ^ j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (C1 * ((2 ^ (j + 1) : ℕ) : ℝ) / ((j : ℝ) / 2)) * (2 / ((2 ^ j : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_ge
      _ = (8 * C1) / (j : ℝ) := by
          rw [h2j1_eq]; field_simp; ring
  have hharm : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ≤ Real.log (J : ℝ) + 1 :=
    harmonic_sum_le_log_add_one (by omega : 1 ≤ J)
  have hlogJ_le : Real.log (J : ℝ) + 1 ≤ 5 * (Real.log (Real.log (z : ℝ)) + 1) := by
    have h2J_le : ((2 ^ J : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
    have hJ_le : (J : ℝ) * Real.log 2 ≤ Real.log (z : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ)) h2J_le
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
      exact h1
    have hJ_le2 : (J : ℝ) ≤ 2 * Real.log (z : ℝ) := by
      have hlog2 := Real.log_two_gt_d9
      nlinarith
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlogJ_bound : Real.log (J : ℝ) ≤ Real.log (Real.log (z : ℝ)) + 1 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) hJ_le2
      rw [Real.log_mul (by norm_num) hlogz_pos.ne'] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have hloglogz_nn : 0 ≤ Real.log (Real.log (z : ℝ)) := by
      apply Real.log_nonneg
      have h16 : (16 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hlog16 : Real.log 16 ≤ Real.log (z : ℝ) := Real.log_le_log (by norm_num) h16
      have h16_eq : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [h16_eq, Real.log_pow] at hlog16
      have hlog2 := Real.log_two_gt_d9
      push_cast at hlog16; linarith
    linarith
  have hsum_biUnion : ∑ p ∈ oddPrimesLt z, (2 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 J,
        ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (2 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ oddPrimesLt z, (2 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 J).biUnion (fun j => (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime),
            (2 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc 1 J,
            ∑ p ∈ (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))).filter Nat.Prime, (2 : ℝ) / (p : ℝ) := by
          apply Finset.sum_biUnion
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
  calc ∑ p ∈ oddPrimesLt z, (2 : ℝ) / (p : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 J, (8 * C1) / (j : ℝ) :=
        hsum_biUnion.trans (Finset.sum_le_sum hblock)
    _ = (8 * C1) * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ (8 * C1) * (Real.log (J : ℝ) + 1) := mul_le_mul_of_nonneg_left hharm (by positivity)
    _ ≤ (8 * C1) * (5 * (Real.log (Real.log (z : ℝ)) + 1)) :=
        mul_le_mul_of_nonneg_left hlogJ_le (by positivity)
    _ = (40 * C1) * (Real.log (Real.log (z : ℝ)) + 1) := by ring
    _ ≤ max 1 (40 * C1) * (Real.log (Real.log (z : ℝ)) + 1) := by
        have hnn : 0 ≤ Real.log (Real.log (z : ℝ)) + 1 := by
          have : 0 ≤ Real.log (J : ℝ) + 1 := by
            have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ J) : (1 : ℝ) ≤ (J : ℝ)); linarith
          linarith
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn

/-- Integers in `[1, M]` having no prime factor strictly less than `p`. -/
noncomputable def roughSet (M p : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 1 M).filter (fun m => ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ m)

lemma mem_roughSet_iff {M p m : ℕ} :
    m ∈ roughSet M p ↔ m ∈ Finset.Icc 1 M ∧ ∀ q : ℕ, Nat.Prime q → q < p → ¬ q ∣ m := by
  unfold roughSet; simp only [Finset.mem_filter]

/-- Exact Buchstab identity for any real-valued weight `f : ℕ → ℝ` and `2 <= z₁ <= z₂`:
sifting up to `z₂` equals sifting up to `z₁` minus the sum over primes `p in [z₁, z₂ - 1]`
of `f(p * m)` over `m in roughSet (X / p) p`. -/
theorem buchstab_identity (X z₁ z₂ : ℕ) (hz₁ : 2 ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (f : ℕ → ℝ) :
    (∑ n ∈ siftSet X z₂, f n) =
      (∑ n ∈ siftSet X z₁, f n) -
      ∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, f (p * m) := by
  have hmem_sift : ∀ (z n : ℕ), n ∈ siftSet X z ↔
      n ∈ Finset.Icc 2 X ∧ ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ n := by
    intro z n; unfold siftSet; simp only [Finset.mem_filter]
  have hsub : siftSet X z₂ ⊆ siftSet X z₁ := by
    intro n hn
    rw [hmem_sift] at hn ⊢
    exact ⟨hn.1, fun q hq hqz => hn.2 q hq (lt_of_lt_of_le hqz hz₁₂)⟩
  have hdiff_eq : (∑ n ∈ siftSet X z₁, f n) - (∑ n ∈ siftSet X z₂, f n) =
      ∑ n ∈ siftSet X z₁ \ siftSet X z₂, f n := by
    rw [← Finset.sum_sdiff hsub]; ring
  suffices hsdiff : ∑ n ∈ siftSet X z₁ \ siftSet X z₂, f n =
      ∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ m ∈ roughSet (X / p) p, f (p * m) by
    linarith
  -- Fiberwise partition of siftSet X z₁ \ siftSet X z₂ by n.minFac
  have hmap : ∀ n ∈ siftSet X z₁ \ siftSet X z₂,
      n.minFac ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime := by
    intro n hn
    rw [Finset.mem_sdiff, hmem_sift, hmem_sift] at hn
    rcases hn with ⟨⟨hnIcc, hno_z1⟩, hnot_z2⟩
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hmf_pr : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_ge : z₁ ≤ n.minFac := by
      by_contra hlt
      exact hno_z1 n.minFac hmf_pr (by omega) hmf_dvd
    have hmf_lt : n.minFac < z₂ := by
      by_contra hge
      apply hnot_z2
      refine ⟨hnIcc, fun q hq hqz hqn => ?_⟩
      have hle := Nat.minFac_le_of_dvd hq.two_le hqn
      omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hmf_ge, by omega⟩, hmf_pr⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  have hp_pos : 0 < p := hp.2.pos
  -- Bijection n |-> n / p between {n in siftSet X z₁ \ siftSet X z₂ | n.minFac = p}
  -- and roughSet (X / p) p
  refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hn
    rcases hn with ⟨⟨hn1, _⟩, hmf⟩
    rw [hmem_sift] at hn1
    have hnIcc := Finset.mem_Icc.mp hn1.1
    have hp_dvd : p ∣ n := hmf ▸ Nat.minFac_dvd n
    have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pos
    have hdiv_le : n / p ≤ X / p := Nat.div_le_div_right hnIcc.2
    rw [mem_roughSet_iff, Finset.mem_Icc]
    refine ⟨⟨hdiv_pos, hdiv_le⟩, fun q hq hqp hqm => ?_⟩
    have hqn : q ∣ n := by
      have : n / p ∣ n := Nat.div_dvd_of_dvd hp_dvd
      exact hqm.trans this
    have hle := Nat.minFac_le_of_dvd hq.two_le hqn
    omega
  · intro n₁ hn₁ n₂ hn₂ hdiv
    simp only [Finset.mem_filter] at hn₁ hn₂
    have h1 : p ∣ n₁ := hn₁.2 ▸ Nat.minFac_dvd n₁
    have h2 : p ∣ n₂ := hn₂.2 ▸ Nat.minFac_dvd n₂
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
  · intro m hm
    rw [mem_roughSet_iff, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmXp⟩, hno_lt⟩
    refine ⟨p * m, ?_, Nat.mul_div_right m hp_pos⟩
    have hpm_le : p * m ≤ X := by
      have := (Nat.le_div_iff_mul_le hp_pos).mp hmXp; linarith
    have hpm_ge2 : 2 ≤ p * m := by have := hp.2.two_le; nlinarith
    have hpm_mf : (p * m).minFac = p := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd hp.2.two_le (dvd_mul_right p m)
      · by_contra hlt
        have hmf_pr : Nat.Prime (p * m).minFac := Nat.minFac_prime (by omega)
        have hmf_dvd : (p * m).minFac ∣ p * m := Nat.minFac_dvd (p * m)
        rcases hmf_pr.dvd_mul.mp hmf_dvd with hdp | hdm
        · have h1 := (hp.2.eq_one_or_self_of_dvd _ hdp).resolve_left hmf_pr.ne_one
          omega
        · exact hno_lt (p * m).minFac hmf_pr (by omega) hdm
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hpm_mf⟩
    · rw [hmem_sift]
      refine ⟨Finset.mem_Icc.mpr ⟨hpm_ge2, hpm_le⟩, fun q hq hqz hqpm => ?_⟩
      have hle := Nat.minFac_le_of_dvd hq.two_le hqpm
      omega
    · rw [hmem_sift]
      rintro ⟨_, hall⟩
      exact hall p hp.2 (by omega) (dvd_mul_right p m)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    have hp_dvd : p ∣ n := hn.2 ▸ Nat.minFac_dvd n
    rw [Nat.mul_div_cancel' hp_dvd]

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
