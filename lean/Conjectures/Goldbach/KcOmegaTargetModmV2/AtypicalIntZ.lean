import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaTargetMobiusRate.MertensPnt
import Conjectures.Goldbach.KcOmegaTargetMobiusRate.AtypicalPrimes
import Conjectures.Goldbach.KcOmegaTargetModmV2.MainTermZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough

/-!
# Atypical-Integer `S0`-Weighted Bound and Exact Main-Term Factorization

Proves:
1. `sum_S0_eq_two_C2_rho_sum_rfun`: exact identity
   `∑_{u ∈ Icc 1 N, u ⊥ N, Even (N * u)} S0 (N * u) * z_c^{Ω(u)} = 2 * C2 * rho N * ∑_{u ∈ Icc 1 N} rfun N u * z_c^{Ω(u)}`.
2. `atypical_integers_card_bound`: the number of integers `u ∈ Icc 1 N` hitting fewer than `3 * k`
   dyadic prime pools at `ε = 1 / 8` is `O_k(N / (log N)^(3 / 8))`.
3. `atypical_and_tail_S0_o_N`: both the atypical integer `S0 (N * u)` sum and the top tail
   `u ∈ Ioc (N - W - 1) N` are `o(N)`.
-/

namespace KcOmegaTargetModmV2.AtypicalIntZ

open Finset ArithmeticFunction KcOmegaTargetMobiusRate.MertensPnt
  KcOmegaTargetMobiusRate.AtypicalPrimes
open KcOmegaTargetModmV2.MainTermZ
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped BigOperators Classical

noncomputable section

/-- Exact factorization `S0 (N * u) = 2 * C2 * rho N * rfun (N : ℤ) u` when `u ⊥ N` and `Even (N * u)`. -/
lemma S0_mul_eq_two_C2_rho_rfun {N u : ℕ} (hN : 1 ≤ N) (hu : 1 ≤ u) (hcop : u.Coprime N)
    (hEv : Even (N * u)) :
    S0 (N * u) = 2 * C2 * KcOmegaSD.rho N * KcOmegaSD.rfun (N : ℤ) u := by
  have hEvZ : Even ((N : ℤ) * (u : ℤ)) := by
    rcases hEv with ⟨k, hk⟩
    exact ⟨(k : ℤ), by exact_mod_cast hk⟩
  have hrf : KcOmegaSD.rfun (N : ℤ) u = KcOmegaSD.rho u := by
    unfold KcOmegaSD.rfun
    simp only [Int.natAbs_natCast]
    exact ite_eq_left ⟨hcop, hEvZ⟩
  rw [hrf]
  unfold S0 KcOmegaSD.rho
  have hpf : (N * u).primeFactors.filter (fun p => 2 < p) =
      N.primeFactors.filter (fun p => 2 < p) ∪ u.primeFactors.filter (fun p => 2 < p) := by
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union]
  have hdisj : Disjoint (N.primeFactors.filter (fun p => 2 < p)) (u.primeFactors.filter (fun p => 2 < p)) := by
    rw [Finset.disjoint_left]
    intro p hpN hpu
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
    have h1 : p ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpN).1
    have h2 : p ∣ u := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpu).1
    have h3 : p ∣ 1 := hcop ▸ Nat.dvd_gcd h2 h1
    exact hpr.not_dvd_one h3
  rw [hpf, Finset.prod_union hdisj]; ring

/-- Exact identity connecting the filtered `S0 (N * u)` main term to the Selberg–Delange `rfun` sum. -/
lemma sum_S0_eq_two_C2_rho_sum_rfun {N : ℕ} (hN : 1 ≤ N) (z_c : ℂ) :
    (∑ u ∈ (Finset.Icc 1 N).filter (fun u => u.Coprime N ∧ Even (N * u)),
        (S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u) =
      ((2 * C2 * KcOmegaSD.rho N : ℝ) : ℂ) *
        ∑ u ∈ Finset.Icc 1 N, (KcOmegaSD.rfun (N : ℤ) u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  by_cases h : u.Coprime N ∧ Even (N * u)
  · rw [ite_eq_left h, S0_mul_eq_two_C2_rho_rfun hN hu1 h.1 h.2]; push_cast; ring
  · rw [ite_eq_right h]
    have hrf0 : KcOmegaSD.rfun (N : ℤ) u = 0 := by
      unfold KcOmegaSD.rfun
      simp only [Int.natAbs_natCast]
      refine ite_eq_right fun hc => h ⟨hc.1, ?_⟩
      rcases hc.2 with ⟨k, hk⟩
      have hk_nn : 0 ≤ k := by
        have hpos : (0 : ℤ) ≤ (N : ℤ) * (u : ℤ) := by positivity
        linarith
      refine ⟨k.toNat, ?_⟩
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nn
      exact_mod_cast (show (N : ℤ) * (u : ℤ) = (k.toNat : ℤ) + (k.toNat : ℤ) by rw [hk_eq]; exact hk)
    rw [hrf0]; simp

/-- Elementary upper bound `∏ p ∈ U, (1 - 1 / p) ≤ exp (- ∑ p ∈ U, 1 / p)` for sets of primes. -/
private lemma prod_one_sub_inv_le_exp_neg {U : Finset ℕ} (hU : ∀ p ∈ U, 2 ≤ p) :
    ∏ p ∈ U, (1 - (1 : ℝ) / (p : ℝ)) ≤ Real.exp (-∑ p ∈ U, (1 : ℝ) / (p : ℝ)) := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) →
      ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ s, Real.exp (-(1 : ℝ) / (p : ℝ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a u)
      have h1 : 1 - (1 : ℝ) / (a : ℝ) ≤ Real.exp (-(1 : ℝ) / (a : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 : ℝ) / (a : ℝ))
        linarith [show -(1 : ℝ) / (a : ℝ) + 1 = 1 - (1 : ℝ) / (a : ℝ) by ring]
      have hu_nn : 0 ≤ ∏ p ∈ u, (1 - (1 : ℝ) / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs p (Finset.mem_insert_of_mem hp)
          have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
      exact mul_le_mul h1 (ih fun p hp => hs p (Finset.mem_insert_of_mem hp)) hu_nn (Real.exp_nonneg _)
  calc ∏ p ∈ U, (1 - (1 : ℝ) / (p : ℝ))
      ≤ ∏ p ∈ U, Real.exp (-(1 : ℝ) / (p : ℝ)) := hgen U hU
    _ = Real.exp (∑ p ∈ U, -(1 : ℝ) / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-∑ p ∈ U, (1 : ℝ) / (p : ℝ)) := by
        congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring

/-- Count of atypical integers `u ∈ Icc 1 N` hitting fewer than `3 * k` dyadic pools at `ε = 1 / 8`. -/
theorem atypical_integers_card_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let B : ℕ := ChowlaPoolTypeI.poolB (1 / 8 : ℝ) N
      let typ : ℕ → Prop := fun v =>
        3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)).card
      (((Finset.Icc 1 N).filter (fun u => ¬ typ u)).card : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (3 / 8 : ℝ) := by
  obtain ⟨Cs, hCs, hSieve⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  obtain ⟨N_m, hNm100, hMpool⟩ := mertens_poolH_sdiff_lower (ε := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨L_exp1, _, hL_exp1⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 1) (α := 2) (c := 3 / 4) (β := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L_poly, _, hL_poly⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := (2 : ℝ) ^ (3 * k)) (α := ((3 * k : ℕ) : ℝ)) (c := 1 / 32) (β := 1)
    (by positivity) (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max 1000 L_exp1) (max (Real.exp L_poly) ((4 : ℝ) ^ (64 : ℝ)))
  let N₀ : ℕ := max (max 100 N_m) (⌈Real.exp L₀⌉₊ + 1)
  let C_V : ℝ := 2 * Real.exp 4 * (2 : ℝ) ^ (3 * k)
  let C_tot : ℝ := (3 * (k : ℝ)) * (2 * (1 + Cs) * C_V + Cs) + 1
  refine ⟨C_tot, by positivity, N₀, le_trans (le_max_left _ _) (le_max_left _ _), fun N hN => ?_⟩
  intro B typ
  have hN100 : 100 ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN_m : N_m ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_max_right (max 100 N_m) _).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hL1000 : 1000 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hN_eq_exp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  set z0 : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
  set y : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have hz0_eq : z0 = Real.exp (L / 10) := by dsimp [z0, L]; rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hy_eq : y = Real.exp (L / 4) := by dsimp [y, L]; rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hz0_ge4 : 4 ≤ z0 := by
    rw [hz0_eq]
    have h1 : (2.71 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    rw [← Real.exp_nat_mul] at h1; norm_num at h1
    exact (by linarith : (4 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr (by linarith))
  have hz0_lt_y : z0 < y := by rw [hz0_eq, hy_eq]; exact Real.exp_lt_exp.mpr (by linarith)
  have hpool_le_z0 : ∀ j < B, ∀ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, p.Prime ∧ (p : ℝ) ≤ z0 := by
    intro j hj p hp
    have hmb := ChowlaPoolTypeI.poolH_mem_bounds (ε := 1 / 8) (by norm_num) (by norm_num) (by omega) hj hp
    refine ⟨hmb.1, hmb.2.2.2.trans ?_⟩
    rw [hz0_eq]
    refine Real.exp_le_exp.mpr ?_
    have h10 : (10 : ℝ) ≤ L ^ (1 / 2 + (1 / 8 : ℝ) / 8) := by
      have hsq : (10 : ℝ) ^ 2 ≤ L := by linarith
      have h1 := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg hLpos.le (1 / 2 - (1 / 8 : ℝ) / 8))
    rw [← Real.rpow_add hLpos, show (1 / 2 - (1 / 8 : ℝ) / 8) + (1 / 2 + (1 / 8 : ℝ) / 8) = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have h2negB : Real.exp (-(B : ℝ) * Real.log 2) ≤ 2 * L ^ (-(15 / 32 : ℝ)) := by
    have hB_gt : (15 / 32 : ℝ) * Real.log L / Real.log 2 - 1 < (B : ℝ) := by
      unfold B ChowlaPoolTypeI.poolB
      rw [show (1 / 2 - (1 / 8 : ℝ) / 4 : ℝ) = 15 / 32 by norm_num]
      linarith [Nat.lt_floor_add_one ((15 / 32 : ℝ) * Real.log L / Real.log 2)]
    have hlog2 : 0 < Real.log 2 := by linarith [log_two_gt_half]
    have h1 : (15 / 32 : ℝ) * Real.log L - Real.log 2 ≤ (B : ℝ) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hB_gt.le hlog2.le
      rw [sub_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at hmul; exact hmul
    calc Real.exp (-(B : ℝ) * Real.log 2)
        ≤ Real.exp (Real.log 2 - (15 / 32 : ℝ) * Real.log L) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log 2) * Real.exp (-(15 / 32 : ℝ) * Real.log L) := by rw [← Real.exp_add]; congr 1; ring
      _ = 2 * L ^ (-(15 / 32 : ℝ)) := by rw [Real.exp_log (by norm_num), Real.rpow_def_of_pos hLpos]; congr 2; ring
  set SmallSets := (Finset.range B).powerset.filter (fun S => S.card < 3 * k)
  have hSmall_card : (SmallSets.card : ℝ) ≤ (3 * (k : ℝ)) * L ^ (1 / 32 : ℝ) := by
    have h1 := card_powerset_lt_le B (3 * k)
    have hB_le : (B : ℝ) + 1 ≤ 2 * Real.log L := by
      unfold B ChowlaPoolTypeI.poolB
      have hlogL : 1 ≤ Real.log L := by rw [Real.le_log_iff_exp_le hLpos]; linarith [Real.exp_one_lt_d9]
      have hlog2 := log_two_gt_half
      have h2 : (1 / 2 - (1 / 8 : ℝ) / 4) * Real.log L / Real.log 2 ≤ Real.log L := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hfl : (⌊(1 / 2 - (1 / 8 : ℝ) / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤ Real.log L :=
        (Nat.floor_le (by positivity)).trans h2
      linarith
    have hlogL_ge : L_poly ≤ Real.log L := by
      have h2 : Real.exp L_poly ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      calc L_poly = Real.log (Real.exp L_poly) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h2
    have hpow_le : ((B + 1 : ℕ) : ℝ) ^ (3 * k) ≤ L ^ (1 / 32 : ℝ) := by
      have h2 := hL_poly (Real.log L) hlogL_ge
      rw [Real.rpow_one, Real.rpow_natCast] at h2
      have h3 : ((B + 1 : ℕ) : ℝ) ^ (3 * k) ≤ (2 : ℝ) ^ (3 * k) * (Real.log L) ^ (3 * k) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) (3 * k)
      have h4 : Real.exp ((1 / 32 : ℝ) * Real.log L) = L ^ (1 / 32 : ℝ) := by
        rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
      linarith [h3.trans h2]
    calc (SmallSets.card : ℝ) ≤ ((3 * k : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) ^ (3 * k) := h1
      _ ≤ ((3 * k : ℕ) : ℝ) * L ^ (1 / 32 : ℝ) := mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ = (3 * (k : ℝ)) * L ^ (1 / 32 : ℝ) := by push_cast; ring
  have hylog_small : y * Real.log y ≤ (N : ℝ) * L ^ (-(15 / 32 : ℝ)) := by
    have hlog_y : Real.log y = L / 4 := by rw [hy_eq, Real.log_exp]
    have h1 := hL_exp1 L (((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge)
    rw [one_mul, Real.rpow_one] at h1
    have h2 : L ^ (2 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * L) := h1
    have h3 : y * (L / 4) * L ^ (15 / 32 : ℝ) ≤ (N : ℝ) := by
      rw [hy_eq, hN_eq_exp]
      have hpow : (L / 4) * L ^ (15 / 32 : ℝ) ≤ L ^ (2 : ℝ) := by
        have h15 : L ^ (15 / 32 : ℝ) ≤ L := (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans (Real.rpow_one L).le
        have hsq : L * L = L ^ (2 : ℝ) := by rw [← sq, ← Real.rpow_natCast]; norm_num
        calc (L / 4) * L ^ (15 / 32 : ℝ) ≤ L * L := mul_le_mul (by linarith) h15 (by positivity) hLpos.le
          _ = L ^ (2 : ℝ) := hsq
      calc Real.exp (L / 4) * (L / 4) * L ^ (15 / 32 : ℝ)
          = Real.exp (L / 4) * ((L / 4) * L ^ (15 / 32 : ℝ)) := by ring
        _ ≤ Real.exp (L / 4) * L ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
        _ ≤ Real.exp (L / 4) * Real.exp ((3 / 4 : ℝ) * L) := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
        _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    rw [hlog_y, Real.rpow_neg hLpos.le, ← one_div, mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    exact h3
  have hper_S : ∀ S ∈ SmallSets,
      (((Finset.Icc 1 N).filter (fun u => ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)).card : ℝ) ≤
        (2 * (1 + Cs) * C_V + Cs) * (N : ℝ) * L ^ (-(15 / 32 : ℝ)) := by
    intro S hS
    have hS_sub : S ⊆ Finset.range B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hS_card : S.card < 3 * k := (Finset.mem_filter.mp hS).2
    let U_S : Finset ℕ := (Finset.range B \ S).biUnion (fun j => ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j)
    let Cls : ℕ → Finset ℕ := fun l => if l ∈ U_S then {0} else ∅
    let ρ : ℕ → ℕ := fun l => if l ∈ U_S then 1 else 0
    have hCls_ok : ∀ l : ℕ, Nat.Prime l → (l : ℝ) ≤ z0 →
        (Cls l).card = ρ l ∧ ρ l ≤ min 2 (l - 1) ∧ ∀ c ∈ Cls l, c < l := by
      intro l hl _
      dsimp only [Cls, ρ]
      split_ifs
      · refine ⟨by simp, ?_, fun c hc => by rw [Finset.mem_singleton.mp hc]; exact hl.pos⟩
        have := hl.two_le; omega
      · exact ⟨by simp, by omega, fun c hc => absurd hc (Finset.notMem_empty c)⟩
    have hLev : ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, (p : ℝ) ≤ z0) → (d : ℝ) < y →
        ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧
          ((((Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ)).filter
              (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)).card : ℝ) =
            ((N + 1 : ℕ) : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) + rd) :=
      fun d hd hpz _ => ico_sieve_level (N + 1) d hd Cls ρ fun p hp =>
        ⟨(hCls_ok p (Nat.prime_of_mem_primeFactors hp) (hpz p hp)).1,
         (hCls_ok p (Nat.prime_of_mem_primeFactors hp) (hpz p hp)).2.2⟩
    have hSv := hSieve z0 y ρ Cls (Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℝ)
      (by linarith) hz0_lt_y (by positivity) hCls_ok hLev
    dsimp only at hSv
    set P0 := (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime
    set V := ∏ l ∈ P0, (1 - (ρ l : ℝ) / (l : ℝ))
    have hUS_sub : U_S ⊆ P0 := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
      have hjb := hpool_le_z0 j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1) p hpj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hjb.2)), hjb.1⟩
    have hcard_le : ((Finset.Icc 1 N).filter (fun u => ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)).card ≤
        ((Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ)).filter
          (fun m => ∀ l ∈ P0, Int.toNat (m % (l : ℤ)) ∉ Cls l)).card := by
      refine Finset.card_le_card_of_injOn (fun u : ℕ => (u : ℤ)) ?_ (fun u₁ _ u₂ _ h => by dsimp only at h; exact_mod_cast h)
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, huv⟩
      rcases Finset.mem_Icc.mp huI with ⟨hu1, huN⟩
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Int.natCast_nonneg u, by exact_mod_cast (by omega : u < N + 1)⟩, fun l _ => ?_⟩
      dsimp only [Cls]
      by_cases hl : l ∈ U_S
      · rw [ite_eq_left hl, Finset.mem_singleton]
        have hmod : Int.toNat ((u : ℤ) % (l : ℤ)) = u % l := by norm_cast
        rw [hmod]
        intro h0
        rcases Finset.mem_biUnion.mp hl with ⟨j, hj, hlj⟩
        exact huv j hj ((ChowlaPoolTypeI.hitH_iff_exists_poolH (1 / 8) N j u).mpr ⟨l, hlj, Nat.dvd_of_mod_eq_zero h0⟩)
      · rw [ite_eq_right hl]; exact Finset.notMem_empty _
    have hV_le : V ≤ C_V * L ^ (-(15 / 32 : ℝ)) := by
      have hV_eq : V = ∏ l ∈ U_S, (1 - (1 : ℝ) / (l : ℝ)) := by
        dsimp only [V]
        rw [← Finset.prod_subset hUS_sub]
        · refine Finset.prod_congr rfl fun l hl => by dsimp only [ρ]; rw [ite_eq_left hl]; simp
        · intro l _ hlnot; dsimp only [ρ]; rw [ite_eq_right hlnot]; simp
      rw [hV_eq]
      have hUS_ge2 : ∀ l ∈ U_S, 2 ≤ l := fun l hl => (Finset.mem_filter.mp (hUS_sub hl)).2.two_le
      have hsum_US : ∑ p ∈ U_S, (1 : ℝ) / (p : ℝ) =
          ∑ j ∈ Finset.range B \ S, ∑ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_biUnion fun j₁ _ j₂ _ hne => ChowlaPoolTypeI.poolH_disjoint (by omega) hne
      have hM := hMpool N hN_m S hS_sub
      have hsub_ge : (B : ℝ) - (3 * (k : ℝ)) ≤ ((B - S.card : ℕ) : ℝ) := by
        by_cases hSB : S.card ≤ B
        · rw [Nat.cast_sub hSB]
          have h1 : (S.card : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by exact_mod_cast hS_card.le
          push_cast at h1; linarith
        · have hB_le_3k : (B : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ 3 * k)
          push_cast at hB_le_3k; linarith [Nat.cast_nonneg (α := ℝ) (B - S.card)]
      have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
      have hexp_le : Real.exp (-∑ p ∈ U_S, (1 : ℝ) / (p : ℝ)) ≤ C_V * L ^ (-(15 / 32 : ℝ)) := by
        calc Real.exp (-∑ p ∈ U_S, (1 : ℝ) / (p : ℝ))
            ≤ Real.exp (4 - ((B - S.card : ℕ) : ℝ) * Real.log 2) :=
              Real.exp_le_exp.mpr (by rw [hsum_US]; linarith)
          _ ≤ Real.exp (4 + (3 * (k : ℝ)) * Real.log 2 - (B : ℝ) * Real.log 2) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp 4 * (2 : ℝ) ^ (3 * k) * Real.exp (-(B : ℝ) * Real.log 2) := by
              rw [show 4 + (3 * (k : ℝ)) * Real.log 2 - (B : ℝ) * Real.log 2 =
                4 + ((3 * k : ℕ) : ℝ) * Real.log 2 + (-(B : ℝ) * Real.log 2) by push_cast; ring,
                Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ Real.exp 4 * (2 : ℝ) ^ (3 * k) * (2 * L ^ (-(15 / 32 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2negB (by positivity)
          _ = C_V * L ^ (-(15 / 32 : ℝ)) := by dsimp only [C_V]; ring
      exact (prod_one_sub_inv_le_exp_neg hUS_ge2).trans hexp_le
    have hV_nn : 0 ≤ V := Finset.prod_nonneg fun l hl => by
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
      have hρ1 : (ρ l : ℝ) ≤ 1 := by dsimp only [ρ]; split_ifs <;> norm_num
      have : (ρ l : ℝ) / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hSv_hi : (((Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ)).filter
          (fun m => ∀ l ∈ P0, Int.toNat (m % (l : ℤ)) ∉ Cls l)).card : ℝ) ≤
        (1 + Cs) * (((N + 1 : ℕ) : ℝ) * V) + Cs * (y * Real.log y) := by
      have h1 := (abs_le.mp hSv).2
      have hexp_le1 : Real.exp (-(Real.log y / Real.log z0)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ?_ ?_))
        · exact Real.log_nonneg (by linarith)
        · exact Real.log_nonneg (by linarith)
      have h2 : ((N + 1 : ℕ) : ℝ) * V * Real.exp (-(Real.log y / Real.log z0)) ≤ ((N + 1 : ℕ) : ℝ) * V :=
        mul_le_of_le_one_right (by positivity) hexp_le1
      nlinarith
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      push_cast; linarith
    have h1 : (((Finset.Icc 1 N).filter (fun u => ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)).card : ℝ) ≤
        (1 + Cs) * (2 * (N : ℝ) * (C_V * L ^ (-(15 / 32 : ℝ)))) + Cs * ((N : ℝ) * L ^ (-(15 / 32 : ℝ))) := by
      have hca : (((Finset.Icc 1 N).filter (fun u => ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)).card : ℝ) ≤
          (((Finset.Ico (0 : ℤ) ((N + 1 : ℕ) : ℤ)).filter
            (fun m => ∀ l ∈ P0, Int.toNat (m % (l : ℤ)) ∉ Cls l)).card : ℝ) := by exact_mod_cast hcard_le
      have hNV : ((N + 1 : ℕ) : ℝ) * V ≤ (2 * (N : ℝ)) * (C_V * L ^ (-(15 / 32 : ℝ))) :=
        mul_le_mul hN1_le hV_le hV_nn (by positivity)
      exact hca.trans (hSv_hi.trans (add_le_add (mul_le_mul_of_nonneg_left hNV (by linarith))
        (mul_le_mul_of_nonneg_left hylog_small hCs.le)))
    linarith [show (1 + Cs) * (2 * (N : ℝ) * (C_V * L ^ (-(15 / 32 : ℝ)))) + Cs * ((N : ℝ) * L ^ (-(15 / 32 : ℝ))) =
      (2 * (1 + Cs) * C_V + Cs) * (N : ℝ) * L ^ (-(15 / 32 : ℝ)) by ring]
  -- Cover atypical `u ∈ Icc 1 N` by `SmallSets`
  have hcover : (Finset.Icc 1 N).filter (fun u => ¬ typ u) ⊆
      SmallSets.biUnion (fun S => (Finset.Icc 1 N).filter (fun u =>
        ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huI, hnt⟩
    let S_u := (Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)
    refine Finset.mem_biUnion.mpr ⟨S_u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), by
      dsimp only [typ, S_u] at hnt ⊢; omega⟩, Finset.mem_filter.mpr ⟨huI, fun j hj => ?_⟩⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjB, hjnot⟩
    intro hhit; exact hjnot (Finset.mem_filter.mpr ⟨hjB, hhit⟩)
  have htot : (((Finset.Icc 1 N).filter (fun u => ¬ typ u)).card : ℝ) ≤
      (SmallSets.card : ℝ) * ((2 * (1 + Cs) * C_V + Cs) * (N : ℝ) * L ^ (-(15 / 32 : ℝ))) := by
    have hnat : ((Finset.Icc 1 N).filter (fun u => ¬ typ u)).card ≤
        ∑ S ∈ SmallSets, ((Finset.Icc 1 N).filter (fun u =>
          ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    calc (((Finset.Icc 1 N).filter (fun u => ¬ typ u)).card : ℝ)
        ≤ ∑ S ∈ SmallSets, (((Finset.Icc 1 N).filter (fun u =>
            ∀ j ∈ Finset.range B \ S, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)).card : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast hnat
      _ ≤ ∑ _S ∈ SmallSets, ((2 * (1 + Cs) * C_V + Cs) * (N : ℝ) * L ^ (-(15 / 32 : ℝ))) :=
          Finset.sum_le_sum hper_S
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpow_comb : L ^ (1 / 32 : ℝ) * L ^ (-(15 / 32 : ℝ)) ≤ 1 / L ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hLpos, show (1 : ℝ) / L ^ (3 / 8 : ℝ) = L ^ (-(3 / 8 : ℝ)) by rw [Real.rpow_neg hLpos.le, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  calc (((Finset.Icc 1 N).filter (fun u => ¬ typ u)).card : ℝ)
      ≤ ((3 * (k : ℝ)) * L ^ (1 / 32 : ℝ)) * ((2 * (1 + Cs) * C_V + Cs) * (N : ℝ) * L ^ (-(15 / 32 : ℝ))) :=
        htot.trans (mul_le_mul_of_nonneg_right hSmall_card (by positivity))
    _ = ((3 * (k : ℝ)) * (2 * (1 + Cs) * C_V + Cs)) * (N : ℝ) * (L ^ (1 / 32 : ℝ) * L ^ (-(15 / 32 : ℝ))) := by ring
    _ ≤ C_tot * (N : ℝ) * (1 / L ^ (3 / 8 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) hNpos.le)
          hpow_comb (by positivity) (by positivity)
    _ = C_tot * (N : ℝ) / L ^ (3 / 8 : ℝ) := by ring

/-- Both the atypical integer `S0 (N * u)` sum and the top tail `u ∈ Ioc (N - W - 1) N` are `o(N)`. -/
theorem atypical_and_tail_S0_o_N (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let B : ℕ := ChowlaPoolTypeI.poolB (1 / 8 : ℝ) N
      let W : ℕ := ⌊(N : ℝ) ^ (1 / 40 : ℝ)⌋₊
      let typ : ℕ → Prop := fun v =>
        3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)).card
      (∑ u ∈ (Finset.Icc 1 N).filter (fun u => ¬ typ u), S0 (N * u)) ≤ δ * (N : ℝ) ∧
      (∑ u ∈ Finset.Ioc (N - W - 1) N, S0 (N * u)) ≤ δ * (N : ℝ) := by
  obtain ⟨C_at, hCat, N_at, hNat100, hAt⟩ := atypical_integers_card_bound k hk
  obtain ⟨C_rho, hCrho, hRho⟩ := rho_le_log_log_pow
  have hC2_pos : 0 < C2 := PrincipalMuPhiRough.C2_pos
  let C_s : ℝ := 2 * C2 * C_rho
  have hCs_pos : 0 < C_s := by dsimp only [C_s]; positivity
  obtain ⟨U_1, _, hU1⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := C_s * C_at / δ) (α := 9) (c := 3 / 8) (β := 1) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_2, _, hL2⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 2 * C_s / δ) (α := 9) (c := 39 / 40) (β := 1) (by positivity) (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max 1000 (Real.exp 4)) (max (Real.exp U_1) L_2)
  let N₀ : ℕ := max N_at (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨N₀, le_trans hNat100 (le_max_left _ _), fun N hN => ?_⟩
  intro B W typ
  have hN_at : N_at ≤ N := (le_max_left _ _).trans hN
  have hN100 : 100 ≤ N := hNat100.trans hN_at
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_max_right N_at _).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hL1000 : 1000 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hN_ee4 : Real.exp (Real.exp 4) ≤ (N : ℝ) := by
    have h1 : Real.exp 4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
    rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.mpr h1
  have hS0_bd : ∀ u ∈ Finset.Icc 1 N, S0 (N * u) ≤ C_s * (Real.log L) ^ (9 : ℝ) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huN⟩
    have hNu_le : ((N * u : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by rw [sq]; exact_mod_cast (Nat.mul_le_mul_left N huN)
    have hrho := hRho N (N * u) hN_ee4 (Nat.mul_pos (by omega) hu1) hNu_le
    have hS0_eq : S0 (N * u) = 2 * C2 * KcOmegaSD.rho (N * u) := by unfold S0 KcOmegaSD.rho; ring
    rw [hS0_eq]
    calc 2 * C2 * KcOmegaSD.rho (N * u) ≤ 2 * C2 * (C_rho * (Real.log L) ^ (9 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrho (by positivity)
      _ = C_s * (Real.log L) ^ (9 : ℝ) := by dsimp only [C_s]; ring
  constructor
  · have hlogL_ge : U_1 ≤ Real.log L := by
      have h1 : Real.exp U_1 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      calc U_1 = Real.log (Real.exp U_1) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
    have h1 := hU1 (Real.log L) hlogL_ge
    rw [Real.rpow_one] at h1
    have hexp_eq : Real.exp ((3 / 8 : ℝ) * Real.log L) = L ^ (3 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
    rw [hexp_eq] at h1
    have hdec : C_s * (Real.log L) ^ (9 : ℝ) * (C_at / L ^ (3 / 8 : ℝ)) ≤ δ := by
      have h2 : (C_s * C_at / δ) * (Real.log L) ^ (9 : ℝ) * δ ≤ L ^ (3 / 8 : ℝ) * δ :=
        mul_le_mul_of_nonneg_right h1 hδ.le
      have h3 : C_s * (Real.log L) ^ (9 : ℝ) * C_at ≤ δ * L ^ (3 / 8 : ℝ) := by
        have heq : (C_s * C_at / δ) * (Real.log L) ^ (9 : ℝ) * δ = C_s * (Real.log L) ^ (9 : ℝ) * C_at := by
          field_simp [hδ.ne']
        linarith
      rw [← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      exact h3
    calc ∑ u ∈ (Finset.Icc 1 N).filter (fun u => ¬ typ u), S0 (N * u)
        ≤ ∑ _u ∈ (Finset.Icc 1 N).filter (fun u => ¬ typ u), (C_s * (Real.log L) ^ (9 : ℝ)) :=
          Finset.sum_le_sum fun u hu => hS0_bd u (Finset.mem_filter.mp hu).1
      _ = (((Finset.Icc 1 N).filter (fun u => ¬ typ u)).card : ℝ) * (C_s * (Real.log L) ^ (9 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_at * (N : ℝ) / L ^ (3 / 8 : ℝ)) * (C_s * (Real.log L) ^ (9 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hAt N hN_at) (by
            have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L); positivity)
      _ = (C_s * (Real.log L) ^ (9 : ℝ) * (C_at / L ^ (3 / 8 : ℝ))) * (N : ℝ) := by ring
      _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_right hdec hNpos.le
  · have hW_le : (W : ℝ) ≤ Real.exp (L / 40) := by
      have h1 : (N : ℝ) ^ (1 / 40 : ℝ) = Real.exp (L / 40) := by rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
      rw [← h1]; exact Nat.floor_le (by positivity)
    have hW1_le : ((W + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (L / 40) := by
      have h1 : (1 : ℝ) ≤ Real.exp (L / 40) := Real.one_le_exp (by linarith)
      push_cast; linarith
    have hcard : ((Finset.Ioc (N - W - 1) N).card : ℝ) ≤ 2 * Real.exp (L / 40) := by
      rw [Nat.card_Ioc]
      exact (show ((N - (N - W - 1) : ℕ) : ℝ) ≤ ((W + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : N - (N - W - 1) ≤ W + 1)).trans hW1_le
    have hL2_bd := hL2 L (((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge)
    rw [Real.rpow_one] at hL2_bd
    have hlogL_le : (Real.log L) ^ (9 : ℝ) ≤ L ^ (9 : ℝ) := by
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have hle : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
      exact Real.rpow_le_rpow hlogL_nn hle (by norm_num)
    have hsub_Icc : Finset.Ioc (N - W - 1) N ⊆ Finset.Icc 1 N := by
      intro u hu; rcases Finset.mem_Ioc.mp hu with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have hN_eq : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
    calc ∑ u ∈ Finset.Ioc (N - W - 1) N, S0 (N * u)
        ≤ ∑ _u ∈ Finset.Ioc (N - W - 1) N, (C_s * (Real.log L) ^ (9 : ℝ)) :=
          Finset.sum_le_sum fun u hu => hS0_bd u (hsub_Icc hu)
      _ = ((Finset.Ioc (N - W - 1) N).card : ℝ) * (C_s * (Real.log L) ^ (9 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.exp (L / 40)) * (C_s * L ^ (9 : ℝ)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hlogL_le hCs_pos.le) (by
            have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L); positivity) (by positivity)
      _ = δ * (((2 * C_s / δ) * L ^ (9 : ℝ)) * Real.exp (L / 40)) := by field_simp [hδ.ne']
      _ ≤ δ * (Real.exp ((39 / 40 : ℝ) * L) * Real.exp (L / 40)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2_bd (Real.exp_nonneg _)) hδ.le
      _ = δ * (N : ℝ) := by rw [← Real.exp_add, show (39 / 40 : ℝ) * L + L / 40 = L by ring, ← hN_eq]

end

end KcOmegaTargetModmV2.AtypicalIntZ
