import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.BrunAffineSieve
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.AsymptoticThresholds

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/PrimeRoughExceptionalSieve.lean
-/

open scoped BigOperators Classical

namespace ZArith

noncomputable def prQ1 (ε : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))⌋₊
    ⌊Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))⌋₊).filter (fun q => Nat.Prime q ∧ ¬ q ∣ H)

noncomputable def prPj (ε : ℝ) (H j : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8))⌋₊
    ⌊Real.exp (2 * ((2 : ℝ) ^ j * (Real.log (H : ℝ)) ^ (ε / 8)))⌋₊).filter
    (fun q => Nat.Prime q ∧ ¬ q ∣ H)

noncomputable def prPS (ε : ℝ) (H B : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((Finset.range B) \ S).biUnion (prPj ε H)

lemma prQ1_harmonic_bounds {ε : ℝ} {k H : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : PRThresholds ε k H) :
    let L := Real.log (H : ℝ)
    (3 / 4 - ε / 8) * Real.log L - 4 ≤ (∑ q ∈ prQ1 ε H, (1 : ℝ) / (q : ℝ)) ∧
    (∑ q ∈ prQ1 ε H, (1 : ℝ) / (q : ℝ)) ≤ (3 / 4 - ε / 8) * Real.log L + 4 := by
  intro L
  set u := L ^ (ε / 8)
  set v := L ^ ((3 : ℝ) / 4)
  set N₁ := ⌊Real.exp u⌋₊
  set N₂ := ⌊Real.exp v⌋₊
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hu100 : 100 ≤ u := ht.hu100
  have hv_ge : 2 * u ≤ v := by
    have h2B1 : (1 : ℝ) ≤ (2 : ℝ) ^ ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ :=
      one_le_pow₀ (by norm_num)
    have hps := ht.hPS_sub_Q1
    dsimp only [L, u, v] at *
    nlinarith
  have hv100 : 200 ≤ v := by linarith
  have hexpu_ge : 100 ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have hexpv_ge : Real.exp u * Real.exp u ≤ Real.exp v := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hN1_le : (N₁ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hN1_gt : Real.exp u - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor (Real.exp u)
  have hN2_le : (N₂ : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hN2_gt : Real.exp v - 1 < (N₂ : ℝ) := Nat.sub_one_lt_floor (Real.exp v)
  have hN1_ge3 : 3 ≤ N₁ := Nat.le_floor (show ((3 : ℕ) : ℝ) ≤ Real.exp u by norm_num; linarith)
  have hN1_lt_N2 : N₁ < N₂ := by
    have h1 : ((N₁ + 1 : ℕ) : ℝ) ≤ Real.exp v := by push_cast; nlinarith
    have h2 : N₁ + 1 ≤ N₂ := Nat.le_floor h1
    omega
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlogN1_le : Real.log (N₁ : ℝ) ≤ u := by
    calc Real.log (N₁ : ℝ) ≤ Real.log (Real.exp u) := Real.log_le_log (by linarith) hN1_le
      _ = u := Real.log_exp u
  have hlogN1_ge : u - 1 ≤ Real.log (N₁ : ℝ) := by
    have h1 : Real.exp u / 2 ≤ (N₁ : ℝ) := by linarith
    have h2 : u - Real.log 2 ≤ Real.log (N₁ : ℝ) := by
      calc u - Real.log 2 = Real.log (Real.exp u / 2) := by
            rw [Real.log_div (Real.exp_pos u).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (by positivity) h1
    linarith
  have hlogN2_le : Real.log (N₂ : ℝ) ≤ v := by
    calc Real.log (N₂ : ℝ) ≤ Real.log (Real.exp v) := Real.log_le_log (by nlinarith) hN2_le
      _ = v := Real.log_exp v
  have hlogN2_ge : v - 1 ≤ Real.log (N₂ : ℝ) := by
    have h1 : Real.exp v / 2 ≤ (N₂ : ℝ) := by nlinarith
    have h2 : v - Real.log 2 ≤ Real.log (N₂ : ℝ) := by
      calc v - Real.log 2 = Real.log (Real.exp v / 2) := by
            rw [Real.log_div (Real.exp_pos v).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₂ : ℝ) := Real.log_le_log (by positivity) h1
    linarith
  have hrec := reciprocal_prime_sum_interval N₁ N₂ hN1_ge3 hN1_lt_N2
  have h25 : 25 / Real.log (N₁ : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hlog_uv : Real.log v - Real.log u = (3 / 4 - ε / 8) * Real.log L := by
    dsimp only [u, v]
    rw [Real.log_rpow hLpos, Real.log_rpow hLpos]
    ring
  have hll_up : Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      (3 / 4 - ε / 8) * Real.log L + 1 := by
    have h1 : Real.log (Real.log (N₂ : ℝ)) ≤ Real.log v := Real.log_le_log (by linarith) hlogN2_le
    have h2 : Real.log (u - 1) ≤ Real.log (Real.log (N₁ : ℝ)) := Real.log_le_log (by linarith) hlogN1_ge
    have h3 : Real.log u - Real.log (u - 1) ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) (by linarith : 0 < u - 1))
      have hb : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp [(show u - 1 ≠ 0 by linarith)]; ring
      have hc : 1 / (u - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    linarith
  have hll_lo : (3 / 4 - ε / 8) * Real.log L - 1 ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) := by
    have h1 : Real.log (v - 1) ≤ Real.log (Real.log (N₂ : ℝ)) := Real.log_le_log (by linarith) hlogN2_ge
    have h2 : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log u := Real.log_le_log (by linarith) hlogN1_le
    have h3 : Real.log v - Real.log (v - 1) ≤ 1 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < v) (by linarith : 0 < v - 1))
      have hb : v / (v - 1) - 1 = 1 / (v - 1) := by field_simp [(show v - 1 ≠ 0 by linarith)]; ring
      have hc : 1 / (v - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    linarith

  set AllP := (Finset.Ioc N₁ N₂).filter Nat.Prime
  set ExcP := AllP.filter (fun q => q ∣ H)
  have hsplit : (∑ q ∈ AllP, (1 : ℝ) / (q : ℝ)) =
      (∑ q ∈ prQ1 ε H, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ ExcP, (1 : ℝ) / (q : ℝ)) := by
    have h1 : prQ1 ε H = AllP.filter (fun q => ¬ q ∣ H) := by
      ext q; simp [prQ1, AllP, N₁, N₂, u, v, L, and_assoc]
    rw [h1, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not AllP (fun q => q ∣ H) (fun q => (1 : ℝ) / (q : ℝ))).symm
  have hexc_sub : ExcP ⊆ (Finset.Icc 1 H).filter (fun q => Nat.Prime q ∧ q ∣ H ∧ Real.exp u < (q : ℝ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqAll, hqdvd⟩
    rcases Finset.mem_filter.mp hqAll with ⟨hqIoc, hqP⟩
    have hq_le_H : q ≤ H := Nat.le_of_dvd (by have := ht.hH4; omega) hqdvd
    have hq_gt : Real.exp u < (q : ℝ) := (Nat.floor_lt (Real.exp_pos u).le).mp (Finset.mem_Ioc.mp hqIoc).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, hq_le_H⟩, hqP, hqdvd, hq_gt⟩
  have hexc_le : (∑ q ∈ ExcP, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hexc_sub (fun q _ _ => (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ)))
    have h2 := excised_primes_sum_le H ht.hH4 u (by linarith)
    exact (h1.trans h2).trans ht.hexc
  have hexc_nn : 0 ≤ (∑ q ∈ ExcP, (1 : ℝ) / (q : ℝ)) := Finset.sum_nonneg (fun _ _ => by positivity)
  constructor <;> linarith

lemma prPS_subset_prQ1 {ε : ℝ} {k H : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : PRThresholds ε k H) (S : Finset ℕ) :
    let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
    prPS ε H B S ⊆ prQ1 ε H := by
  intro B q hq
  rcases Finset.mem_biUnion.mp hq with ⟨j, hj, hqj⟩
  rcases Finset.mem_sdiff.mp hj with ⟨hjB, _⟩
  have hj_lt : j < B := Finset.mem_range.mp hjB
  rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, hndvd⟩
  rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
  set L := Real.log (H : ℝ)
  set u := L ^ (ε / 8)
  have hu_nn : 0 ≤ u := by linarith [ht.hu100]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hlo' : ⌊Real.exp u⌋₊ < q :=
    lt_of_le_of_lt (Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))) hlo
  have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hj_lt.le
  have hhi_exp : 2 * ((2 : ℝ) ^ j * u) ≤ L ^ ((3 : ℝ) / 4) := by
    have hps := ht.hPS_sub_Q1
    dsimp only [L, u, B] at *
    nlinarith
  have hhi' : q ≤ ⌊Real.exp (L ^ ((3 : ℝ) / 4))⌋₊ :=
    hhi.trans (Nat.floor_mono (Real.exp_le_exp.mpr hhi_exp))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo', hhi'⟩, hqP, hndvd⟩

lemma prPS_harmonic_bounds {ε : ℝ} {k H : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : PRThresholds ε k H) (S : Finset ℕ) (hS_sub : S ⊆ Finset.range
      ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hS_card : S.card < 3 * k) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    (1 / 2 - ε / 4) * Real.log L - (3 * (k : ℝ) + 4) ≤ (∑ q ∈ prPS ε H B S, (1 : ℝ) / (q : ℝ)) ∧
    (∑ q ∈ prPS ε H B S, (1 : ℝ) / (q : ℝ)) ≤ (1 / 2 - ε / 4) * Real.log L + 3 := by
  intro L B
  set u := L ^ (ε / 8)
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hu100 : 100 ≤ u := ht.hu100
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith

  have hdisj : Set.PairwiseDisjoint ((((Finset.range B) \ S : Finset ℕ)) : Set ℕ) (prPj ε H) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hqi).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hqj).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ i * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [u, L] at hle
      omega
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hgt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ i * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      dsimp only [u, L] at hle
      omega
  rw [prPS, Finset.sum_biUnion hdisj]

  let rawP : ℕ → Finset ℕ := fun j =>
    (Finset.Ioc ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊).filter Nat.Prime
  let excP : ℕ → Finset ℕ := fun j => (rawP j).filter (fun q => q ∣ H)
  have hraw_split : ∀ j, (∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) =
      (∑ q ∈ prPj ε H j, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) := by
    intro j
    have h1 : prPj ε H j = (rawP j).filter (fun q => ¬ q ∣ H) := by
      ext q; simp [prPj, rawP, u, L, and_assoc]
    rw [h1, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (rawP j) (fun q => q ∣ H) (fun q => (1 : ℝ) / (q : ℝ))).symm
  have hdisj_exc : Set.PairwiseDisjoint ((((Finset.range B) \ S : Finset ℕ)) : Set ℕ) excP := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro q hqi hqj
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqi).1).1 with ⟨hi1, hi2⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqj).1).1 with ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ i * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ j * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      omega
    · have h2pow : (2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ i := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hgt
      have hle : ⌊Real.exp (2 * ((2 : ℝ) ^ j * u))⌋₊ ≤ ⌊Real.exp ((2 : ℝ) ^ i * u)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by nlinarith))
      omega
  have hexc_tot_le : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
    rw [← Finset.sum_biUnion hdisj_exc]
    have hsub : ((Finset.range B) \ S).biUnion excP ⊆
        (Finset.Icc 1 H).filter (fun q => Nat.Prime q ∧ q ∣ H ∧ Real.exp u < (q : ℝ)) := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
      rcases Finset.mem_filter.mp hqj with ⟨hqraw, hqdvd⟩
      rcases Finset.mem_filter.mp hqraw with ⟨hqIoc, hqP⟩
      have hq_le_H : q ≤ H := Nat.le_of_dvd (by have := ht.hH4; omega) hqdvd
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hq_gt : Real.exp u < (q : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith))
          ((Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hqIoc).1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqP.pos, hq_le_H⟩, hqP, hqdvd, hq_gt⟩
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (excised_primes_sum_le H ht.hH4 u (by linarith))).trans ht.hexc
  have hexc_tot_nn : 0 ≤ (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hgeom : (∑ j ∈ Finset.range B, (55 : ℝ) / ((2 : ℝ) ^ j * u)) ≤ 2 := by
    have hsum_half : (∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ B := by positivity
      have heq : (((1 : ℝ) / 2) ^ B - 1) / ((1 : ℝ) / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ B := by ring
      linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hrew : (∑ j ∈ Finset.range B, (55 : ℝ) / ((2 : ℝ) ^ j * u)) =
        (55 / u) * ∑ j ∈ Finset.range B, ((1 : ℝ) / 2) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_div_pow]; ring
    rw [hrew]
    have h55u : 55 / u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hgeom_sub : (∑ j ∈ (Finset.range B) \ S, (55 : ℝ) / ((2 : ℝ) ^ j * u)) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)).trans hgeom
  have hraw_lo : (((Finset.range B) \ S).card : ℝ) * Real.log 2 - 2 ≤
      ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) := by
    have h1 : ∑ j ∈ (Finset.range B) \ S, (Real.log 2 - 55 / ((2 : ℝ) ^ j * u)) ≤
        ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hlam : 100 ≤ (2 : ℝ) ^ j * u := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      exact (interval_reciprocal_prime_bounds ((2 : ℝ) ^ j * u) hlam).1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hraw_up : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) ≤
      (((Finset.range B) \ S).card : ℝ) * Real.log 2 + 2 := by
    have h1 : ∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ) ≤
        ∑ j ∈ (Finset.range B) \ S, (Real.log 2 + 55 / ((2 : ℝ) ^ j * u)) := by
      apply Finset.sum_le_sum
      intro j _
      have hlam : 100 ≤ (2 : ℝ) ^ j * u := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
      exact (interval_reciprocal_prime_bounds ((2 : ℝ) ^ j * u) hlam).2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have hsum_eq : (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ rawP j, (1 : ℝ) / (q : ℝ)) =
      (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ prPj ε H j, (1 : ℝ) / (q : ℝ)) +
      (∑ j ∈ (Finset.range B) \ S, ∑ q ∈ excP j, (1 : ℝ) / (q : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hraw_split j)
  have hcard_sdiff : ((Finset.range B) \ S).card = B - S.card := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_range]
  have hB_le : (B : ℝ) * Real.log 2 ≤ (1 / 2 - ε / 4) * Real.log L := by
    have hf := Nat.floor_le (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε / 4)
      (by linarith [ht.hll10] : (0 : ℝ) ≤ Real.log L)) hlog2_pos.le)
    have h1 := mul_le_mul_of_nonneg_right hf hlog2_pos.le
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at h1
  have hB_ge : (1 / 2 - ε / 4) * Real.log L - Real.log 2 ≤ (B : ℝ) * Real.log 2 := by
    have hf := Nat.sub_one_lt_floor ((1 / 2 - ε / 4) * Real.log L / Real.log 2)
    have h1 := mul_le_mul_of_nonneg_right hf.le hlog2_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at h1
    linarith
  have hcard_lo : (B : ℝ) - 3 * (k : ℝ) ≤ (((Finset.range B) \ S).card : ℝ) := by
    rw [hcard_sdiff]
    have hBge : 3 * k + 1 ≤ B := ht.hB_ge
    have hB3k : S.card ≤ B := by omega
    rw [Nat.cast_sub hB3k]
    have hSk : (S.card : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hS_card.le
    linarith
  have hcard_up : (((Finset.range B) \ S).card : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range B)
  constructor
  · have hmul : ((B : ℝ) - 3 * (k : ℝ)) * Real.log 2 ≤ (((Finset.range B) \ S).card : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcard_lo hlog2_pos.le
    have h3k_le : 3 * (k : ℝ) * Real.log 2 ≤ 3 * (k : ℝ) := by nlinarith
    linarith
  · have hmul : (((Finset.range B) \ S).card : ℝ) * Real.log 2 ≤ (B : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hcard_up hlog2_pos.le
    linarith

lemma inner_affine_exceptional_bound {ε : ℝ} {k H M₂ a : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : PRThresholds ε k H)
    (_hM2_lo : ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 ≤ M₂)
    (hM2_hi : 4 * M₂ * ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 ≤ H)
    (ha_lo : M₂ < a) (ha_hi : a ≤ 2 * M₂)
    (ha_cop : ∀ q ∈ prQ1 ε H, ¬ q ∣ a) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
    let hit := fun j n : ℕ =>
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
        p ∣ n
    let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
    (((Finset.Ioo (W ^ 2) H).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * a < H ∧ ¬ typ (H - m * a))).card : ℝ) ≤
      (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - ε / 2)) := by
  classical
  intro L B z W hit typ
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by have := ht.hH4; omega : 0 < H)
  have hW2_pos : 0 < W ^ 2 := by
    have hzW : z < ((W ^ 2 : ℕ) : ℝ) := ht.hz_lt_W2
    have h1 : (1 : ℝ) < ((W ^ 2 : ℕ) : ℝ) := lt_trans (Real.one_lt_exp_iff.mpr (by positivity)) hzW
    have h2 : (1 : ℕ) < W ^ 2 := by exact_mod_cast h1
    omega
  have ha_pos : 0 < a := by omega
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  set X := (H - 1) / a + 1
  have hX_lt : ∀ m ∈ Finset.Ioo 0 X, a * m < H := by
    intro m hm
    have hm_le : m ≤ (H - 1) / a := by
      have := (Finset.mem_Ioo.mp hm).2; omega
    have h1 : a * m ≤ a * ((H - 1) / a) := Nat.mul_le_mul_left a hm_le
    have h2 : a * ((H - 1) / a) ≤ H - 1 := Nat.mul_div_le (H - 1) a
    have hH4 := ht.hH4
    omega
  have hX_ge_W2 : W ^ 2 ≤ X := by
    have hM2_hi' : 4 * M₂ * W ^ 2 ≤ H := hM2_hi
    have h1 : a * W ^ 2 ≤ H - 1 := by
      have h2 : a * W ^ 2 ≤ 2 * M₂ * W ^ 2 := Nat.mul_le_mul_right (W ^ 2) ha_hi
      have h3 : 2 * M₂ * W ^ 2 + 2 * M₂ * W ^ 2 = 4 * M₂ * W ^ 2 := by ring
      have h4 : 0 < 2 * M₂ * W ^ 2 := by nlinarith
      omega
    have h2 : W ^ 2 ≤ (H - 1) / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by linarith)
    omega
  have hX_ge_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) :=
    ht.hW2_ge.trans (by exact_mod_cast hX_ge_W2)
  have hX_le : (X : ℝ) ≤ 2 * (H : ℝ) / (a : ℝ) := by
    have hdiv : (((H - 1) / a : ℕ) : ℝ) ≤ (H : ℝ) / (a : ℝ) := by
      have h1 : (((H - 1) / a : ℕ) : ℝ) ≤ ((H - 1 : ℕ) : ℝ) / (a : ℝ) := Nat.cast_div_le
      have h2 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
      exact h1.trans (div_le_div_of_nonneg_right h2 ha_posR.le)
    have h1le : (1 : ℝ) ≤ (H : ℝ) / (a : ℝ) := by
      rw [one_le_div ha_posR]
      have hM2_hi' : 4 * M₂ * W ^ 2 ≤ H := hM2_hi
      have : a ≤ H := by nlinarith
      exact_mod_cast this
    have h2eq : 2 * (H : ℝ) / (a : ℝ) = (H : ℝ) / (a : ℝ) + (H : ℝ) / (a : ℝ) := by ring
    dsimp only [X]
    push_cast
    linarith
  let goodSubsets := (Finset.range B).powerset.filter (fun S => S.card < 3 * k)
  let Q₁ := prQ1 ε H
  have hcover : (Finset.Ioo (W ^ 2) H).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * a < H ∧ ¬ typ (H - m * a)) ⊆
      goodSubsets.biUnion (fun S =>
        (Finset.Ioo 0 X).filter (fun m =>
          ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ prPS ε H B S ∧ q ∣ (H - a * m))))) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIoo, hrough, hma_lt, hntyp⟩
    rcases Finset.mem_Ioo.mp hmIoo with ⟨hm_gt, _⟩
    let S := (Finset.range B).filter (fun j => hit j (H - m * a))
    have hS_lt : S.card < 3 * k := Nat.lt_of_not_ge hntyp
    have hS_mem : S ∈ goodSubsets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hS_lt⟩
    refine Finset.mem_biUnion.mpr ⟨S, hS_mem, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_Ioo.mpr ⟨by omega, ?_⟩
      have hm_le : m ≤ (H - 1) / a := (Nat.le_div_iff_mul_le ha_pos).mpr (by omega)
      omega
    · intro q hq hbad
      rcases hbad with hqm | ⟨hqPS, hqsub⟩
      · have hq_le_z : (q : ℝ) ≤ z := by
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
          exact (Nat.le_floor_iff (Real.exp_pos _).le).mp h1
        have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
        rcases hrough with rfl | hmin
        · have := hqP.two_le; have := Nat.le_of_dvd (by omega) hqm; omega
        · have hmf : (m.minFac : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast Nat.minFac_le_of_dvd hqP.two_le hqm
          linarith
      · rcases Finset.mem_biUnion.mp hqPS with ⟨j, hj, hqj⟩
        rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjnotS⟩
        rcases Finset.mem_filter.mp hqj with ⟨hIoc, hqP, hndvd⟩
        have hlo : Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (q : ℝ) :=
          (Nat.floor_lt (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).1
        have hhi : (q : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) :=
          (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp hIoc).2
        have hdiv' : q ∣ (H - m * a) := by rwa [mul_comm m a]
        have : j ∈ S := Finset.mem_filter.mpr ⟨hjB, ⟨q, hqP, hndvd, hlo, hhi, hdiv'⟩⟩
        exact hjnotS this
  set r := ⌈6 * Real.log L⌉₊
  have hQ1_harm := prQ1_harmonic_bounds hε0 hε1 ht
  have hbound_S : ∀ S ∈ goodSubsets,
      (((Finset.Ioo 0 X).filter (fun m =>
        ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ prPS ε H B S ∧ q ∣ (H - a * m))))).card : ℝ) ≤
      (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - 3 * ε / 8)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hS_lt⟩
    have hS_sub : S ⊆ Finset.range B := Finset.mem_powerset.mp hSpow
    set P₂ := prPS ε H B S
    have hPS_sub : P₂ ⊆ Q₁ := prPS_subset_prQ1 hε0 hε1 ht S
    have hPS_harm := prPS_harmonic_bounds hε0 hε1 ht S hS_sub hS_lt
    have hQ_cond : ∀ q ∈ Q₁, Nat.Prime q ∧ (q ∈ P₂ → ¬ q ∣ H ∧ ¬ q ∣ a) := fun q hq =>
      ⟨(Finset.mem_filter.mp hq).2.1, fun _ => ⟨(Finset.mem_filter.mp hq).2.2, ha_cop q hq⟩⟩
    have hbrun := brun_pure_sieve_affine X H a r hX_lt Q₁ P₂ hQ_cond
    set ν : ℕ → ℝ := fun q => if q ∈ P₂ then 2 else 1
    set Λ : ℝ := ∑ q ∈ Q₁, ν q / (q : ℝ)
    have hΛ_eq : Λ = (∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ P₂, (1 : ℝ) / (q : ℝ)) := by
      have hrew : ∀ q ∈ Q₁, ν q / (q : ℝ) = (1 : ℝ) / (q : ℝ) + (if q ∈ P₂ then (1 : ℝ) / (q : ℝ) else 0) := by
        intro q _; dsimp only [ν]; split_ifs <;> ring
      rw [show Λ = ∑ q ∈ Q₁, ν q / (q : ℝ) from rfl, Finset.sum_congr rfl hrew,
        Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hPS_sub]
    have hΛ_lo : (5 / 4 - 3 * ε / 8) * Real.log L - (3 * (k : ℝ) + 8) ≤ Λ := by
      have hq1 : (3 / 4 - ε / 8) * Real.log L - 4 ≤ ∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ) := hQ1_harm.1
      have hps : (1 / 2 - ε / 4) * Real.log L - (3 * (k : ℝ) + 4) ≤ ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) := hPS_harm.1
      linarith
    have hΛ_up : Λ ≤ 2 * Real.log L := by
      have hq1 : ∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ) ≤ (3 / 4 - ε / 8) * Real.log L + 4 := hQ1_harm.2
      have hps : ∑ q ∈ P₂, (1 : ℝ) / (q : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L + 3 := hPS_harm.2
      have hll10 : 10 ≤ Real.log L := ht.hll10
      nlinarith
    have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun q hq => by
      dsimp only [ν]
      have hqp : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
      split_ifs <;> positivity
    have h5Λ : 5 * Λ ≤ (2 * r : ℝ) := by
      have hr_ge : 6 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
      linarith
    have htail : (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (6 : ℕ) :=
      (tail_series_bound Λ r Q₁.card hΛ_nn h5Λ).trans ht.hbrun_tail
    have hQ1_card_le : (Q₁.card : ℝ) ≤ z := by
      have hsub1 : Q₁ ⊆ Finset.Icc 1 ⌊z⌋₊ := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hIoc, hqP, _⟩
        exact Finset.mem_Icc.mpr ⟨hqP.pos, (Finset.mem_Ioc.mp hIoc).2⟩
      have hc : Q₁.card ≤ ⌊z⌋₊ := (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
    have herr_geom : 2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
        (X : ℝ) / L ^ (6 : ℕ) := by
      have hbase1 : 1 ≤ 2 * z := by have := Real.one_le_exp (show 0 ≤ L ^ ((3 : ℝ) / 4) by positivity); linarith
      have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
          ((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r) := by
        calc
          (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j)
              ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z) ^ (2 * r) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
                calc
                  (2 * (Q₁.card : ℝ)) ^ j ≤ (2 * z) ^ j :=
                    pow_le_pow_left₀ (by positivity) (by linarith) j
                  _ ≤ (2 * z) ^ (2 * r) := pow_le_pow_right₀ hbase1 hjle
          _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbe : 2 * (((2 * (r : ℝ) + 1) * (2 * z) ^ (2 * r))) ≤
          (H : ℝ) ^ ((1 : ℝ) / 100) / L ^ (6 : ℕ) := ht.hbrun_err
      push_cast at hsum_le
      have h1 : 2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
          (H : ℝ) ^ ((1 : ℝ) / 100) / L ^ (6 : ℕ) := by linarith
      exact h1.trans (div_le_div_of_nonneg_right hX_ge_H100 (by positivity))
    have hexp_main : Real.exp (-Λ) ≤ Real.exp (3 * (k : ℝ) + 8) / L ^ (5 / 4 - 3 * ε / 8) := by
      have h1 : -Λ ≤ (3 * (k : ℝ) + 8) - (5 / 4 - 3 * ε / 8) * Real.log L := by linarith
      calc
        Real.exp (-Λ) ≤ Real.exp ((3 * (k : ℝ) + 8) - (5 / 4 - 3 * ε / 8) * Real.log L) :=
          Real.exp_le_exp.mpr h1
        _ = Real.exp (3 * (k : ℝ) + 8) / Real.exp ((5 / 4 - 3 * ε / 8) * Real.log L) :=
          Real.exp_sub _ _
        _ = Real.exp (3 * (k : ℝ) + 8) / L ^ (5 / 4 - 3 * ε / 8) := by
          rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
    have hL6_le : L ^ (5 / 4 - 3 * ε / 8) ≤ L ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
    have h4_le : (4 : ℝ) / L ^ (6 : ℕ) ≤ 4 / L ^ (5 / 4 - 3 * ε / 8) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos _) hL6_le
    have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
    have hcomb : (X : ℝ) * Real.exp (-Λ) +
        (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
        2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
        (X : ℝ) * ((Real.exp (3 * (k : ℝ) + 8) + 4) / L ^ (5 / 4 - 3 * ε / 8)) := by
      have h1 : (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) ≤
          (X : ℝ) * (3 / L ^ (6 : ℕ)) := mul_le_mul_of_nonneg_left htail hX_nn
      have h2 : (X : ℝ) * Real.exp (-Λ) ≤
          (X : ℝ) * (Real.exp (3 * (k : ℝ) + 8) / L ^ (5 / 4 - 3 * ε / 8)) :=
        mul_le_mul_of_nonneg_left hexp_main hX_nn
      have h3 : (X : ℝ) * (3 / L ^ (6 : ℕ)) + (X : ℝ) / L ^ (6 : ℕ) = (X : ℝ) * (4 / L ^ (6 : ℕ)) := by ring
      have h4 : (X : ℝ) * (4 / L ^ (6 : ℕ)) ≤ (X : ℝ) * (4 / L ^ (5 / 4 - 3 * ε / 8)) :=
        mul_le_mul_of_nonneg_left h4_le hX_nn
      have h5 : (X : ℝ) * (Real.exp (3 * (k : ℝ) + 8) / L ^ (5 / 4 - 3 * ε / 8)) +
          (X : ℝ) * (4 / L ^ (5 / 4 - 3 * ε / 8)) =
          (X : ℝ) * ((Real.exp (3 * (k : ℝ) + 8) + 4) / L ^ (5 / 4 - 3 * ε / 8)) := by ring
      linarith
    have hfinal : (X : ℝ) * ((Real.exp (3 * (k : ℝ) + 8) + 4) / L ^ (5 / 4 - 3 * ε / 8)) ≤
        (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - 3 * ε / 8)) := by
      have hpos_fac : 0 ≤ (Real.exp (3 * (k : ℝ) + 8) + 4) / L ^ (5 / 4 - 3 * ε / 8) := by positivity
      calc
        (X : ℝ) * ((Real.exp (3 * (k : ℝ) + 8) + 4) / L ^ (5 / 4 - 3 * ε / 8))
            ≤ (2 * (H : ℝ) / (a : ℝ)) * ((Real.exp (3 * (k : ℝ) + 8) + 4) / L ^ (5 / 4 - 3 * ε / 8)) :=
              mul_le_mul_of_nonneg_right hX_le hpos_fac
        _ = (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - 3 * ε / 8)) := by ring
    exact hbrun.trans (hcomb.trans hfinal)
  have hunion_nat : ((Finset.Ioo (W ^ 2) H).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * a < H ∧ ¬ typ (H - m * a))).card ≤
      ∑ S ∈ goodSubsets, ((Finset.Ioo 0 X).filter (fun m =>
        ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ prPS ε H B S ∧ q ∣ (H - a * m))))).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hunion : (((Finset.Ioo (W ^ 2) H).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * a < H ∧ ¬ typ (H - m * a))).card : ℝ) ≤
      (goodSubsets.card : ℝ) *
        ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - 3 * ε / 8))) := by
    have h1 : (((Finset.Ioo (W ^ 2) H).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * a < H ∧ ¬ typ (H - m * a))).card : ℝ) ≤
        ∑ S ∈ goodSubsets, (((Finset.Ioo 0 X).filter (fun m =>
          ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ prPS ε H B S ∧ q ∣ (H - a * m))))).card : ℝ) := by
      exact_mod_cast hunion_nat
    exact h1.trans ((Finset.sum_le_sum hbound_S).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hcard_good : (goodSubsets.card : ℝ) ≤ L ^ (ε / 8) := by
    have hc : (goodSubsets.card : ℝ) ≤ (3 * k : ℝ) * ((B : ℝ) + 1) ^ (3 * k) := by
      exact_mod_cast card_subsets_lt B (3 * k)
    exact hc.trans ht.hsub_cnt
  have hpow_merge : L ^ (ε / 8) *
      ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - 3 * ε / 8))) =
      (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - ε / 2)) := by
    have hmul : L ^ (ε / 8) * L ^ (5 / 4 - ε / 2) = L ^ (5 / 4 - 3 * ε / 8) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have hp1 : L ^ (ε / 8) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    have hp2 : L ^ (5 / 4 - ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    have hrew : (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - 3 * ε / 8)) =
        ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((a : ℝ) * L ^ (5 / 4 - ε / 2))) / L ^ (ε / 8) := by
      rw [← hmul]; field_simp [hp1, hp2, ha_posR.ne']
    rw [hrew, mul_div_cancel₀ _ hp1]
  exact hunion.trans ((mul_le_mul_of_nonneg_right hcard_good (by positivity)).trans_eq hpow_merge)

lemma rough_dyadic_card_le {ε : ℝ} {k H M₂ : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : PRThresholds ε k H)
    (hM2_lo : ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 ≤ M₂) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    (((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))).card : ℝ) ≤
      (3 * Real.exp 4 + 12) * (M₂ : ℝ) / L ^ (3 / 4 - ε / 8) := by
  classical
  intro L z
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hM2_ge_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (M₂ : ℝ) :=
    ht.hW2_ge.trans (by exact_mod_cast hM2_lo)
  have hM2_pos : 0 < M₂ := by
    have : (1 : ℝ) < (M₂ : ℝ) := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity))
      (ht.hz_lt_W2.le.trans (by exact_mod_cast hM2_lo))
    exact_mod_cast (by linarith : (0 : ℝ) < (M₂ : ℝ))
  set X := 2 * M₂ + 1
  set Q₁ := prQ1 ε H
  set r := ⌈6 * Real.log L⌉₊
  have hsub : (Finset.Ioc M₂ (2 * M₂)).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ)) ⊆
      (Finset.Ioo 0 X).filter (fun m => ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ (∅ : Finset ℕ) ∧ q ∣ ((X + 1) - 1 * m)))) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hIoc, hrough⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    intro q hq hbad
    rcases hbad with hqm | ⟨hqE, _⟩
    · have hq_le_z : (q : ℝ) ≤ z :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
      rcases hrough with rfl | hmin
      · have := hqP.two_le; have := Nat.le_of_dvd (by omega) hqm; omega
      · have hmf : (m.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hqP.two_le hqm
        linarith
    · exact absurd hqE (Finset.notMem_empty q)
  have hX_lt : ∀ m ∈ Finset.Ioo 0 X, 1 * m < X + 1 := fun m hm => by
    have := (Finset.mem_Ioo.mp hm).2; omega
  have hQ_cond : ∀ q ∈ Q₁, Nat.Prime q ∧ (q ∈ (∅ : Finset ℕ) → ¬ q ∣ (X + 1) ∧ ¬ q ∣ 1) :=
    fun q hq => ⟨(Finset.mem_filter.mp hq).2.1, fun h => absurd h (Finset.notMem_empty q)⟩
  have hbrun := brun_pure_sieve_affine X (X + 1) 1 r hX_lt Q₁ ∅ hQ_cond
  set Λ : ℝ := ∑ q ∈ Q₁, (if q ∈ (∅ : Finset ℕ) then (2 : ℝ) else 1) / (q : ℝ)
  have hΛ_eq : Λ = ∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ) := by
    apply Finset.sum_congr rfl; intro q _; simp
  have hQ1_harm := prQ1_harmonic_bounds hε0 hε1 ht
  have hΛ_lo : (3 / 4 - ε / 8) * Real.log L - 4 ≤ Λ := by rw [hΛ_eq]; exact hQ1_harm.1
  have hΛ_up : Λ ≤ 2 * Real.log L := by
    rw [hΛ_eq]
    have hq1 : ∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ) ≤ (3 / 4 - ε / 8) * Real.log L + 4 := hQ1_harm.2
    have hll10 : 10 ≤ Real.log L := ht.hll10
    nlinarith
  have hΛ_nn : 0 ≤ Λ := by rw [hΛ_eq]; exact Finset.sum_nonneg (fun _ _ => by positivity)
  have h5Λ : 5 * Λ ≤ (2 * r : ℝ) := by have := Nat.le_ceil (6 * Real.log L); linarith
  have htail : (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) ≤ 3 / L ^ (6 : ℕ) :=
    (tail_series_bound Λ r Q₁.card hΛ_nn h5Λ).trans ht.hbrun_tail
  have hQ1_card_le : (Q₁.card : ℝ) ≤ z := by
    have hsub1 : Q₁ ⊆ Finset.Icc 1 ⌊z⌋₊ := fun q hq =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hq).2.1.pos, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2⟩
    have hc : Q₁.card ≤ ⌊z⌋₊ := (Finset.card_le_card hsub1).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
  have hX_ge_H100 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) := by
    have : (M₂ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : M₂ ≤ X)
    linarith
  have herr_geom : 2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
      (X : ℝ) / L ^ (6 : ℕ) := by
    have hbase1 : 1 ≤ 2 * z := by have := Real.one_le_exp (show 0 ≤ L ^ ((3 : ℝ) / 4) by positivity); linarith
    have hsum_le : (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
        ((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r) := by
      calc (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j)
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (2 * z) ^ (2 * r) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjle : j ≤ 2 * r := by have := Finset.mem_range.mp hj; omega
            exact (pow_le_pow_left₀ (by positivity) (by linarith) j).trans (pow_le_pow_right₀ hbase1 hjle)
        _ = ((2 * r + 1 : ℕ) : ℝ) * (2 * z) ^ (2 * r) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast at hsum_le
    exact (by linarith [ht.hbrun_err] : 2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
      (H : ℝ) ^ ((1 : ℝ) / 100) / L ^ (6 : ℕ)).trans (div_le_div_of_nonneg_right hX_ge_H100 (by positivity))
  have hexp_main : Real.exp (-Λ) ≤ Real.exp 4 / L ^ (3 / 4 - ε / 8) := by
    calc Real.exp (-Λ) ≤ Real.exp (4 - (3 / 4 - ε / 8) * Real.log L) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 4 / Real.exp ((3 / 4 - ε / 8) * Real.log L) := Real.exp_sub _ _
      _ = Real.exp 4 / L ^ (3 / 4 - ε / 8) := by rw [Real.rpow_def_of_pos hLpos, mul_comm]
  have hL6_le : L ^ (3 / 4 - ε / 8) ≤ L ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by norm_num; linarith)
  have h4_le : (4 : ℝ) / L ^ (6 : ℕ) ≤ 4 / L ^ (3 / 4 - ε / 8) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hLpos _) hL6_le
  have hX_le_3M : (X : ℝ) ≤ 3 * (M₂ : ℝ) := by
    have : X ≤ 3 * M₂ := by omega
    exact_mod_cast this
  have hcard_le : (((Finset.Ioc M₂ (2 * M₂)).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).card : ℝ) ≤
      (((Finset.Ioo 0 X).filter (fun m =>
        ∀ q ∈ Q₁, ¬ (q ∣ m ∨ (q ∈ (∅ : Finset ℕ) ∧ q ∣ ((X + 1) - 1 * m))))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hcomb : (X : ℝ) * Real.exp (-Λ) +
      (X : ℝ) * (∑ j ∈ Finset.Ioc (2 * r) Q₁.card, Λ ^ j / (j.factorial : ℝ)) +
      2 * (∑ j ∈ Finset.range (2 * r + 1), (2 * (Q₁.card : ℝ)) ^ j) ≤
      (X : ℝ) * ((Real.exp 4 + 4) / L ^ (3 / 4 - ε / 8)) := by
    have h1 := mul_le_mul_of_nonneg_left htail hX_nn
    have h2 := mul_le_mul_of_nonneg_left hexp_main hX_nn
    have h3 : (X : ℝ) * (3 / L ^ (6 : ℕ)) + (X : ℝ) / L ^ (6 : ℕ) = (X : ℝ) * (4 / L ^ (6 : ℕ)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h4_le hX_nn
    have h5 : (X : ℝ) * (Real.exp 4 / L ^ (3 / 4 - ε / 8)) + (X : ℝ) * (4 / L ^ (3 / 4 - ε / 8)) =
        (X : ℝ) * ((Real.exp 4 + 4) / L ^ (3 / 4 - ε / 8)) := by ring
    linarith
  have hfinal : (X : ℝ) * ((Real.exp 4 + 4) / L ^ (3 / 4 - ε / 8)) ≤
      (3 * Real.exp 4 + 12) * (M₂ : ℝ) / L ^ (3 / 4 - ε / 8) := by
    calc (X : ℝ) * ((Real.exp 4 + 4) / L ^ (3 / 4 - ε / 8))
        ≤ (3 * (M₂ : ℝ)) * ((Real.exp 4 + 4) / L ^ (3 / 4 - ε / 8)) :=
          mul_le_mul_of_nonneg_right hX_le_3M (by positivity)
      _ = (3 * Real.exp 4 + 12) * (M₂ : ℝ) / L ^ (3 / 4 - ε / 8) := by ring
  exact hcard_le.trans (hbrun.trans (hcomb.trans hfinal))

theorem prime_rough_exceptional_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      let hit := fun j n : ℕ =>
        ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
          p ∣ n
      let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
      ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
        ((((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime ×ˢ
            (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
              (fun pm => pm.2 * pm.1 < H ∧ ¬ typ (H - pm.2 * pm.1))).card : ℝ) ≤
          C * (H : ℝ) / L ^ (9 / 4 - ε) := by
  classical
  obtain ⟨H₀, hH₀4, hH₀⟩ := eventually_pr_bounds ε hε0 hε1 k hk
  refine ⟨400 * (2 * Real.exp (3 * (k : ℝ) + 8) + 8), by positivity, H₀, hH₀4, ?_⟩
  intro H hH _ L B z W hit typ M₂ hM2_lo hM2_hi
  have ht := hH₀ H hH
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hM2_ge2 : 2 ≤ M₂ := by
    have hzW : z < ((W ^ 2 : ℕ) : ℝ) := ht.hz_lt_W2
    have h1 : (2 : ℝ) ≤ ((W ^ 2 : ℕ) : ℝ) := by
      have := Real.add_one_le_exp (L ^ ((3 : ℝ) / 4))
      have : 1 ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith [ht.hL100]) (by norm_num)
      linarith
    have h2 : (2 : ℕ) ≤ W ^ 2 := by exact_mod_cast h1
    omega

  set Pband := (Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime
  set Rset := (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))
  have hfiber : ((Pband ×ˢ Rset).filter (fun pm => pm.2 * pm.1 < H ∧ ¬ typ (H - pm.2 * pm.1))).card =
      ∑ p ∈ Pband, ((Finset.Ioo (W ^ 2) H).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * p < H ∧ ¬ typ (H - m * p))).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.card_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
  rw [hfiber, Nat.cast_sum]
  have hsum_bd : (∑ p ∈ Pband, (((Finset.Ioo (W ^ 2) H).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * p < H ∧ ¬ typ (H - m * p))).card : ℝ)) ≤
      ∑ p ∈ Pband, (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((p : ℝ) * L ^ (5 / 4 - ε / 2)) := by
    apply Finset.sum_le_sum
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpPrime⟩
    rcases Finset.mem_Ioc.mp hpIoc with ⟨hp_lo, hp_hi⟩
    have hp_cop : ∀ q ∈ prQ1 ε H, ¬ q ∣ p := by
      intro q hq hqp
      have hqP := (Finset.mem_filter.mp hq).2.1
      have hq_le_z : (q : ℝ) ≤ z :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hq_lt_p : (q : ℝ) < (p : ℝ) := lt_of_le_of_lt hq_le_z
        (lt_of_lt_of_le ht.hz_lt_W2 (by exact_mod_cast (by omega : W ^ 2 ≤ p)))
      have hq_eq_p : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpPrime).mp hqp
      subst hq_eq_p; linarith
    exact inner_affine_exceptional_bound hε0 hε1 ht hM2_lo hM2_hi hp_lo hp_hi hp_cop
  have hfactor : (∑ p ∈ Pband, (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((p : ℝ) * L ^ (5 / 4 - ε / 2))) =
      ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (5 / 4 - ε / 2)) *
        (∑ p ∈ Pband, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  have hrecip : (∑ p ∈ Pband, (1 : ℝ) / (p : ℝ)) ≤ 400 / L := by
    have h1 := prime_reciprocal_dyadic_le M₂ hM2_ge2
    have hW2_posR : (0 : ℝ) < ((W ^ 2 : ℕ) : ℝ) := lt_trans (Real.exp_pos _) ht.hz_lt_W2
    have hlogM2 : L / 100 ≤ Real.log (M₂ : ℝ) :=
      ht.hlogW2_ge.trans (Real.log_le_log hW2_posR (by exact_mod_cast hM2_lo))
    have h2 : 4 / Real.log (M₂ : ℝ) ≤ 4 / (L / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogM2
    linarith [h1.trans h2, show 4 / (L / 100) = 400 / L by ring]
  have hpow_le : L ^ (9 / 4 - ε) ≤ L ^ (9 / 4 - ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by linarith)
  have hmul_pow : L ^ (5 / 4 - ε / 2) * L = L ^ (9 / 4 - ε / 2) := by
    conv_rhs => rw [show (9 / 4 - ε / 2 : ℝ) = (5 / 4 - ε / 2) + 1 by ring]
    rw [Real.rpow_add hLpos, Real.rpow_one]
  calc
    (∑ p ∈ Pband, (((Finset.Ioo (W ^ 2) H).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * p < H ∧ ¬ typ (H - m * p))).card : ℝ))
        ≤ ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (5 / 4 - ε / 2)) *
            (∑ p ∈ Pband, (1 : ℝ) / (p : ℝ)) := hsum_bd.trans_eq hfactor
    _ ≤ ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (5 / 4 - ε / 2)) * (400 / L) :=
          mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = 400 * (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (9 / 4 - ε / 2) := by
          rw [← hmul_pow]; ring
    _ ≤ 400 * (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (9 / 4 - ε) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) hpow_le

theorem rough_rough_exceptional_bound (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      let L := Real.log (H : ℝ)
      let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      let hit := fun j n : ℕ =>
        ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
          p ∣ n
      let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
      ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
        ((((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ)) ×ˢ
            (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
              (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card : ℝ) ≤
          C * (H : ℝ) / L ^ (2 - ε) := by
  classical
  obtain ⟨H₀, hH₀4, hH₀⟩ := eventually_pr_bounds ε hε0 hε1 k hk
  refine ⟨(3 * Real.exp 4 + 12) * (2 * Real.exp (3 * (k : ℝ) + 8) + 8), by positivity, H₀, hH₀4, ?_⟩
  intro H hH _ L B z W hit typ M₂ hM2_lo hM2_hi
  have ht := hH₀ H hH
  have hLpos : 0 < L := by linarith [ht.hL100]
  have hM2_posR : (0 : ℝ) < (M₂ : ℝ) := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (by exact_mod_cast (by have := ht.hH4; omega : 0 < H)) _)
    (ht.hW2_ge.trans (by exact_mod_cast hM2_lo))
  set Rband := (Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ))
  set Rset := (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))
  have hfiber : ((Rband ×ˢ Rset).filter (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card =
      ∑ r ∈ Rband, ((Finset.Ioo (W ^ 2) H).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * r < H ∧ ¬ typ (H - m * r))).card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.card_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp_all
  rw [hfiber, Nat.cast_sum]
  have hsum_bd : (∑ r ∈ Rband, (((Finset.Ioo (W ^ 2) H).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * r < H ∧ ¬ typ (H - m * r))).card : ℝ)) ≤
      ∑ r ∈ Rband, (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((M₂ : ℝ) * L ^ (5 / 4 - ε / 2)) := by
    apply Finset.sum_le_sum
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrIoc, hrough⟩
    rcases Finset.mem_Ioc.mp hrIoc with ⟨hr_lo, hr_hi⟩
    have hr_cop : ∀ q ∈ prQ1 ε H, ¬ q ∣ r := by
      intro q hq hqr
      have hqP := (Finset.mem_filter.mp hq).2.1
      have hq_le_z : (q : ℝ) ≤ z :=
        (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      rcases hrough with rfl | hmin
      · have := hqP.two_le; have := Nat.le_of_dvd (by omega) hqr; omega
      · have hmf : (r.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.minFac_le_of_dvd hqP.two_le hqr
        linarith
    have h1 := inner_affine_exceptional_bound hε0 hε1 ht hM2_lo hM2_hi hr_lo hr_hi hr_cop
    have hr_ge : (M₂ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo.le
    refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact mul_le_mul_of_nonneg_right hr_ge (Real.rpow_pos_of_pos hLpos _).le
  have hrough_card := rough_dyadic_card_le hε0 hε1 ht hM2_lo
  have hpow_le : L ^ (2 - ε) ≤ L ^ (2 - 5 * ε / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [ht.hL100]) (by linarith)
  have hmul_pow : L ^ (3 / 4 - ε / 8) * L ^ (5 / 4 - ε / 2) = L ^ (2 - 5 * ε / 8) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  calc
    (∑ r ∈ Rband, (((Finset.Ioo (W ^ 2) H).filter
        (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ m * r < H ∧ ¬ typ (H - m * r))).card : ℝ))
        ≤ (Rband.card : ℝ) *
            ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((M₂ : ℝ) * L ^ (5 / 4 - ε / 2))) :=
          hsum_bd.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((3 * Real.exp 4 + 12) * (M₂ : ℝ) / L ^ (3 / 4 - ε / 8)) *
            ((2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / ((M₂ : ℝ) * L ^ (5 / 4 - ε / 2))) :=
          mul_le_mul_of_nonneg_right hrough_card (by positivity)
    _ = (3 * Real.exp 4 + 12) * (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (2 - 5 * ε / 8) := by
          rw [← hmul_pow]; field_simp [hM2_posR.ne', (Real.rpow_pos_of_pos hLpos _).ne']
    _ ≤ (3 * Real.exp 4 + 12) * (2 * Real.exp (3 * (k : ℝ) + 8) + 8) * (H : ℝ) / L ^ (2 - ε) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) hpow_le

end ZArith
