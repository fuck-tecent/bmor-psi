import Mathlib
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaParityExceptionalIntervalV2.MertensPnt

/-!
# Prime-sum reduction and z-rough Vaughan identity

Reduces `∑_{p < N} f (N - p)` for any `1`-bounded `f : ℕ → ℤ` to the atypical prime count
plus `(1 / log N) * ∑_{n ∈ Ioo W N, n ⊥ N, rough_z n, typ (N - n)} Λ(n) * f (N - n)`,
and establishes the exact `z`-rough Vaughan decomposition into Type I and Type II sums.
-/

namespace KcOmegaParityExceptionalIntervalV2.VaughanSplit

open Finset ArithmeticFunction KcOmegaParityExceptionalIntervalV2.MertensPnt
open scoped BigOperators Classical

/-- Multiplicativity of `ChowlaCore.isRough z` on positive integers. -/
lemma isRough_mul_iff {z a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ChowlaCore.isRough z (a * b) ↔ ChowlaCore.isRough z a ∧ ChowlaCore.isRough z b := by
  unfold ChowlaCore.isRough
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨⟨ha, fun p hp => hall p (Finset.mem_union_left _ hp)⟩,
      ⟨hb, fun p hp => hall p (Finset.mem_union_right _ hp)⟩⟩
  · rintro ⟨⟨_, ha_r⟩, ⟨_, hb_r⟩⟩
    refine ⟨Nat.mul_pos ha hb, fun p hp => ?_⟩
    rcases Finset.mem_union.mp hp with hpa | hpb
    · exact ha_r p hpa
    · exact hb_r p hpb

/-- Equivalence between `ChowlaCore.isRough z c` and avoiding primes in `P₁` when `c.Coprime h`. -/
lemma isRough_iff_not_dvd_P1 {z h c : ℕ} (hc : 1 ≤ c) (hcop : c.Coprime h) :
    ChowlaCore.isRough z c ↔
      ∀ p ∈ (Finset.Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h), ¬ p ∣ c := by
  unfold ChowlaCore.isRough
  constructor
  · rintro ⟨_, hr⟩ p hp hpdvd
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    have hmem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hpdvd, by omega⟩
    have hgt : z < p := hr p hmem
    have hle : p ≤ z := (Finset.mem_Icc.mp hI).2
    omega
  · intro hall
    refine ⟨hc, fun p hp => ?_⟩
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
    have hpcop : p.Coprime h := hcop.coprime_dvd_left hpdvd
    by_contra hle
    push_neg at hle
    exact hall p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr, hpcop⟩) hpdvd

/-- Reduction from a prime sum `∑_{p < N} f (N - p)` to the atypical prime count and
the `z`-rough coprime typical von Mangoldt sum. -/
lemma prime_sum_to_vonMangoldt_typical
    {N W z : ℕ} (hN : 100 ≤ N) (hL16 : 16 ≤ Real.log (N : ℝ))
    (typ : ℕ → Prop) [DecidablePred typ]
    (f : ℕ → ℤ) (hf : ∀ v, |(f v : ℝ)| ≤ 1) :
    let L : ℝ := Real.log (N : ℝ)
    |∑ p ∈ (Finset.range N).filter Nat.Prime, (f (N - p) : ℝ)| ≤
      (((Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))).card : ℝ) +
      (12 * (N : ℝ) / L ^ 2 + (piNat N : ℝ) * (Real.log L / L)) +
      (2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ)) +
      |∑ n ∈ (Finset.Ioo W N).filter (fun n =>
          n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)),
        ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)| / L := by
  intro L
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set P := (Finset.range N).filter Nat.Prime
  set P_typ := (Finset.range N).filter (fun p => p.Prime ∧ typ (N - p))
  set P_atyp := (Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))
  -- Step 1: Split prime sum into typical and atypical primes
  have hsplit_typ :
      ∑ p ∈ P, (f (N - p) : ℝ) =
      (∑ p ∈ P_atyp, (f (N - p) : ℝ)) + (∑ p ∈ P_typ, (f (N - p) : ℝ)) := by
    have h1 := Finset.sum_filter_add_sum_filter_not P (fun p => ¬ typ (N - p)) (fun p => (f (N - p) : ℝ))
    have hA : P.filter (fun p => ¬ typ (N - p)) = P_atyp := by
      ext p; simp [P, P_atyp, and_assoc]
    have hT : P.filter (fun p => ¬ ¬ typ (N - p)) = P_typ := by
      ext p; simp [P, P_typ, and_assoc]
    rw [hA, hT] at h1
    exact h1.symm
  have hatyp_bd : |∑ p ∈ P_atyp, (f (N - p) : ℝ)| ≤ (P_atyp.card : ℝ) := by
    calc |∑ p ∈ P_atyp, (f (N - p) : ℝ)|
        ≤ ∑ p ∈ P_atyp, |(f (N - p) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_atyp, (1 : ℝ) := Finset.sum_le_sum fun p _ => hf (N - p)
      _ = (P_atyp.card : ℝ) := by simp
  -- Step 2: Replace weight 1 by (log p) / L on P_typ
  have hweight_diff :
      |(∑ p ∈ P_typ, (f (N - p) : ℝ)) -
       (∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L| ≤
      12 * (N : ℝ) / L ^ 2 + (piNat N : ℝ) * (Real.log L / L) := by
    have heq : (∑ p ∈ P_typ, (f (N - p) : ℝ)) -
        (∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L =
        ∑ p ∈ P_typ, (1 - Real.log (p : ℝ) / L) * (f (N - p) : ℝ) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [heq]
    have hterm_le : ∀ p ∈ P_typ,
        |(1 - Real.log (p : ℝ) / L) * (f (N - p) : ℝ)| ≤ 1 - Real.log (p : ℝ) / L := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, _⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hp_le_N : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hpN).le
      have hlog_le : Real.log (p : ℝ) ≤ L := Real.log_le_log hp_pos hp_le_N
      have hnn : 0 ≤ 1 - Real.log (p : ℝ) / L := by
        have : Real.log (p : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr hlog_le
        linarith
      rw [abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf (N - p))
    set M : ℕ := ⌊(N : ℝ) / L⌋₊
    have hsub_P : P_typ ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpN; omega), hpr⟩
    have hsum1 : |∑ p ∈ P_typ, (1 - Real.log (p : ℝ) / L) * (f (N - p) : ℝ)| ≤
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - Real.log (p : ℝ) / L) := by
      calc _ ≤ ∑ p ∈ P_typ, |(1 - Real.log (p : ℝ) / L) * (f (N - p) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_typ, (1 - Real.log (p : ℝ) / L) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - Real.log (p : ℝ) / L) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun p hp _ => ?_
            rcases Finset.mem_filter.mp hp with ⟨hpN, hpr⟩
            have hp_le : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hpN)
            have : Real.log (p : ℝ) / L ≤ 1 := (div_le_one hLpos).mpr (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le)
            linarith
    set PN := (Finset.range (N + 1)).filter Nat.Prime
    rw [← Finset.sum_filter_add_sum_filter_not PN (fun p => p ≤ M)] at hsum1
    -- Bound small part (p ≤ M)
    have hM_ge4 : 4 ≤ M := by
      have hL_le_N : 4 * L ≤ (N : ℝ) := by
        have hN_eq : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
        have h16 : (16 : ℝ) ≤ Real.exp (L / 2) := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by linarith)
        have hL_le_exp : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
        have hsq_exp : Real.exp L = Real.exp (L / 2) * Real.exp (L / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hN_eq, hsq_exp]
        nlinarith
      exact Nat.le_floor ((le_div_iff₀ hLpos).mpr hL_le_N)
    have hlogM_ge : L / 2 ≤ Real.log (M : ℝ) := by
      have hM_ge_half : (N : ℝ) / (2 * L) ≤ (M : ℝ) := by
        have hfl : (N : ℝ) / L - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one ((N : ℝ) / L)]
        have hge2 : (2 : ℝ) ≤ (N : ℝ) / L := by
          have : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
          have : (M : ℝ) ≤ (N : ℝ) / L := Nat.floor_le (by positivity)
          linarith
        linarith [show (N : ℝ) / (2 * L) = (N : ℝ) / L / 2 by ring]
      have hlog_2L : Real.log (2 * L) ≤ L / 2 := by
        have h1 : Real.log (2 * L) = Real.log 2 + Real.log L := Real.log_mul (by norm_num) hLpos.ne'
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogL : Real.log L ≤ L / 4 + 2 := by
          have h2 : Real.log (L / 4) ≤ L / 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 4 by linarith)]
          rw [Real.log_div hLpos.ne' (by norm_num)] at h2
          linarith [log_four_le_two]
        linarith
      have h1 : Real.log ((N : ℝ) / (2 * L)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) hM_ge_half
      rw [Real.log_div hNpos.ne' (by positivity)] at h1
      linarith
    have hsm_part : ∑ p ∈ PN.filter (fun p => p ≤ M), (1 - Real.log (p : ℝ) / L) ≤
        12 * (N : ℝ) / L ^ 2 := by
      have hsub : PN.filter (fun p => p ≤ M) ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpPN, hpM⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hpPN).2⟩
      calc ∑ p ∈ PN.filter (fun p => p ≤ M), (1 - Real.log (p : ℝ) / L)
          ≤ ∑ _p ∈ PN.filter (fun p => p ≤ M), (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le)
            have : 0 ≤ Real.log (p : ℝ) / L := div_nonneg hlog_nn hLpos.le
            linarith
        _ = ((PN.filter (fun p => p ≤ M)).card : ℝ) := by simp
        _ ≤ (piNat M : ℝ) := by unfold piNat; exact_mod_cast Finset.card_le_card hsub
        _ ≤ 6 * (M : ℝ) / Real.log (M : ℝ) := piNat_upper_bound M hM_ge4
        _ ≤ 6 * ((N : ℝ) / L) / (L / 2) := by
            refine div_le_div₀ (by positivity) ?_ (by linarith) hlogM_ge
            exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
        _ = 12 * (N : ℝ) / L ^ 2 := by field_simp [hLpos.ne']; ring
    -- Bound large part (M < p ≤ N)
    have hlg_part : ∑ p ∈ PN.filter (fun p => ¬ p ≤ M), (1 - Real.log (p : ℝ) / L) ≤
        (piNat N : ℝ) * (Real.log L / L) := by
      calc ∑ p ∈ PN.filter (fun p => ¬ p ≤ M), (1 - Real.log (p : ℝ) / L)
          ≤ ∑ _p ∈ PN.filter (fun p => ¬ p ≤ M), (Real.log L / L) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpM : M < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
            have hp_ge : (N : ℝ) / L ≤ (p : ℝ) := by
              have h1 : (N : ℝ) / L < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) / L)
              have h2 : ((M + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpM
              linarith
            have hlog_ge : L - Real.log L ≤ Real.log (p : ℝ) := by
              have h1 := Real.log_le_log (by positivity) hp_ge
              rwa [Real.log_div hNpos.ne' hLpos.ne'] at h1
            have hdiv : (L - Real.log L) / L ≤ Real.log (p : ℝ) / L :=
              div_le_div_of_nonneg_right hlog_ge hLpos.le
            have hsub_eq : (L - Real.log L) / L = 1 - Real.log L / L := by
              rw [sub_div, div_self hLpos.ne']
            linarith
        _ = ((PN.filter (fun p => ¬ p ≤ M)).card : ℝ) * (Real.log L / L) := by simp
        _ ≤ (piNat N : ℝ) * (Real.log L / L) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_nonneg (by linarith)) hLpos.le)
            unfold piNat
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  -- Step 3: Compare ∑_{p ∈ P_typ} log p * f(N-p) with ∑_{n ∈ T_good} Λ(n) * f(N-n)
  set T_good := (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n))
  set P_good := (Finset.range N).filter (fun p => p.Prime ∧ typ (N - p) ∧ W < p ∧ z < p ∧ p.Coprime N)
  have hPgood_sub_Ptyp : P_good ⊆ P_typ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, htyp, _⟩
    exact Finset.mem_filter.mpr ⟨hpN, hpr, htyp⟩
  have hPgood_sub_Tgood : P_good ⊆ T_good := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, htyp, hWp, hzp, hcop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hWp, Finset.mem_range.mp hpN⟩, hcop, ?_, htyp⟩
    refine ⟨hpr.one_le, fun q hq => ?_⟩
    rw [hpr.primeFactors, Finset.mem_singleton] at hq
    rwa [hq]
  have hagree : ∑ p ∈ P_good, Real.log (p : ℝ) * (f (N - p) : ℝ) =
      ∑ p ∈ P_good, ArithmeticFunction.vonMangoldt p * (f (N - p) : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1]
  have hdiff_P :
      |(∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) -
       (∑ p ∈ P_good, Real.log (p : ℝ) * (f (N - p) : ℝ))| ≤
      2 * (max W z : ℝ) + 2 * L ^ 2 := by
    rw [← Finset.sum_sdiff hPgood_sub_Ptyp, add_sub_cancel_right]
    have hsub_union : P_typ \ P_good ⊆
        ((Finset.range (max W z + 1)).filter Nat.Prime) ∪ N.primeFactors := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpT, hpnotG⟩
      rcases Finset.mem_filter.mp hpT with ⟨hpN, hpr, htyp⟩
      by_cases hle : p ≤ max W z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      · refine Finset.mem_union_right _ ?_
        have hnotcop : ¬ p.Coprime N := by
          intro hcop
          exact hpnotG (Finset.mem_filter.mpr ⟨hpN, hpr, htyp, by omega, by omega, hcop⟩)
        have hpdvd : p ∣ N := by
          by_contra hnd
          exact hnotcop (hpr.coprime_iff_not_dvd.mpr hnd)
        exact Nat.mem_primeFactors.mpr ⟨hpr, hpdvd, by omega⟩
    have hpf_card : (N.primeFactors.card : ℝ) ≤ 2 * L := by
      have h2pow : 2 ^ N.primeFactors.card ≤ N := by
        calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ N.primeFactors, p :=
              Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
      have hlog : Real.log ((2 : ℝ) ^ N.primeFactors.card) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
      rw [Real.log_pow] at hlog
      have h2 := log_two_gt_half
      nlinarith [Nat.cast_nonneg (α := ℝ) N.primeFactors.card]
    have hpf_sum : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ 2 * L ^ 2 := by
      calc ∑ p ∈ N.primeFactors, Real.log (p : ℝ)
          ≤ ∑ _p ∈ N.primeFactors, L := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hle : p ≤ N := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
            exact Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (by exact_mod_cast hle)
        _ = (N.primeFactors.card : ℝ) * L := by simp
        _ ≤ (2 * L) * L := mul_le_mul_of_nonneg_right hpf_card hLpos.le
        _ = 2 * L ^ 2 := by ring
    calc |∑ p ∈ P_typ \ P_good, Real.log (p : ℝ) * (f (N - p) : ℝ)|
        ≤ ∑ p ∈ P_typ \ P_good, |Real.log (p : ℝ) * (f (N - p) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_typ \ P_good, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          rw [abs_mul, abs_of_nonneg hlog_nn]
          exact mul_le_of_le_one_right hlog_nn (hf (N - p))
      _ ≤ ∑ p ∈ ((Finset.range (max W z + 1)).filter Nat.Prime) ∪ N.primeFactors, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun p hp _ => ?_
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp h1).2.one_le)
          · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h2).one_le)
      _ ≤ thetaNat (max W z) + ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
          unfold thetaNat
          have hu := Finset.sum_union_inter
            (s₁ := (Finset.range (max W z + 1)).filter Nat.Prime)
            (s₂ := N.primeFactors) (f := fun p => Real.log (p : ℝ))
          have hnn : 0 ≤ ∑ p ∈ ((Finset.range (max W z + 1)).filter Nat.Prime) ∩ N.primeFactors,
              Real.log (p : ℝ) :=
            Finset.sum_nonneg fun p hp =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.one_le)
          linarith
      _ ≤ 2 * (max W z : ℝ) + 2 * L ^ 2 := by
          have hth := thetaNat_le_two_mul (max W z)
          rw [Nat.cast_max] at hth
          exact add_le_add hth hpf_sum
  have hdiff_T :
      |(∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) -
       (∑ p ∈ P_good, ArithmeticFunction.vonMangoldt p * (f (N - p) : ℝ))| ≤
      4 * Real.sqrt (N : ℝ) * L := by
    rw [← Finset.sum_sdiff hPgood_sub_Tgood, add_sub_cancel_right]
    have hsub_np : T_good \ P_good ⊆ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime) := by
      intro n hn
      rcases Finset.mem_sdiff.mp hn with ⟨hnT, hnnotG⟩
      rcases Finset.mem_filter.mp hnT with ⟨hnI, hcop, hrough, htyp⟩
      rcases Finset.mem_Ioo.mp hnI with ⟨hWn, hnN⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hpr => ?_⟩
      have hzn : z < n := hrough.2 n (by rw [hpr.primeFactors]; simp)
      exact hnnotG (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnN, hpr, htyp, hWn, hzn, hcop⟩)
    have hpsi_sub : ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n = psiNat N - thetaNat N := by
      have h1 : psiNat N =
          (∑ k ∈ (Finset.range (N + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k) +
          (∑ k ∈ (Finset.range (N + 1)).filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) := by
        unfold psiNat
        exact (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Nat.Prime _).symm
      have h2 : ∑ k ∈ (Finset.range (N + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k = thetaNat N := by
        unfold thetaNat
        refine Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      linarith
    calc |∑ n ∈ T_good \ P_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)|
        ≤ ∑ n ∈ T_good \ P_good, |ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ T_good \ P_good, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf (N - n))
      _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_np fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = psiNat N - thetaNat N := hpsi_sub
      _ ≤ 4 * Real.sqrt (N : ℝ) * L := (psiNat_sub_thetaNat_bound N (by omega)).2
  -- Combine all triangle inequalities
  have hP_T_diff :
      |(∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L -
       (∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) / L| ≤
      2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hLpos]
    have htri :
        |(∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) -
         (∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ))| ≤
        |(∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) -
         (∑ p ∈ P_good, Real.log (p : ℝ) * (f (N - p) : ℝ))| +
        |(∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) -
         (∑ p ∈ P_good, ArithmeticFunction.vonMangoldt p * (f (N - p) : ℝ))| := by
      have heq : (∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) -
          (∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) =
          ((∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) -
           (∑ p ∈ P_good, Real.log (p : ℝ) * (f (N - p) : ℝ))) -
          ((∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) -
           (∑ p ∈ P_good, ArithmeticFunction.vonMangoldt p * (f (N - p) : ℝ))) := by
        rw [← hagree]; ring
      rw [heq]; exact abs_sub _ _
    have hsum_num : |(∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) -
        (∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ))| ≤
        2 * (max W z : ℝ) + 2 * L ^ 2 + 4 * Real.sqrt (N : ℝ) * L := by
      linarith
    calc _ ≤ (2 * (max W z : ℝ) + 2 * L ^ 2 + 4 * Real.sqrt (N : ℝ) * L) / L :=
          div_le_div_of_nonneg_right hsum_num hLpos.le
      _ = 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) := by
          field_simp [hLpos.ne']
  -- Final triangle inequality
  rw [hsplit_typ]
  have h1 := abs_add_le (∑ p ∈ P_atyp, (f (N - p) : ℝ)) (∑ p ∈ P_typ, (f (N - p) : ℝ))
  have h2 : |∑ p ∈ P_typ, (f (N - p) : ℝ)| ≤
      |(∑ p ∈ P_typ, (f (N - p) : ℝ)) -
       (∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L| +
      |(∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L -
       (∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) / L| +
      |(∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) / L| := by
    have h2a := abs_add_le
      ((∑ p ∈ P_typ, (f (N - p) : ℝ)) - (∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L)
      ((∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L)
    rw [sub_add_cancel] at h2a
    have h2b := abs_add_le
      ((∑ p ∈ P_typ, Real.log (p : ℝ) * (f (N - p) : ℝ)) / L -
       (∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) / L)
      ((∑ n ∈ T_good, ArithmeticFunction.vonMangoldt n * (f (N - n) : ℝ)) / L)
    rw [sub_add_cancel] at h2b
    linarith
  rw [abs_div, abs_of_pos hLpos] at h2
  linarith

/-- Pointwise exact Vaughan identity for `Λ(n)` when `W < n` (for any `1 ≤ W`). -/
lemma vonMangoldt_vaughan_pointwise {W n : ℕ} (hW : 1 ≤ W) (hn : W < n) :
    ArithmeticFunction.vonMangoldt n =
      (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
        ∑ r ∈ (n / d).divisors.filter (fun r => r ≤ W),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r) +
      (∑ m ∈ n.divisors.filter (fun m => W < m ∧ W < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          (∑ r ∈ (n / m).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r)) := by
  have hn_pos : 0 < n := by omega
  -- Step 1: For each d ∈ n.divisors with d ≤ W, split log(n/d) = ∑_{r ∣ n/d} Λ(r) at W
  have hterm12 :
      (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
        ∑ r ∈ (n / d).divisors.filter (fun r => r ≤ W),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r) =
      ∑ d ∈ n.divisors.filter (fun d => d ≤ W),
        (ArithmeticFunction.moebius d : ℝ) *
          (∑ r ∈ (n / d).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn_pos)
    have hlog_eq : Real.log ((n / d : ℕ) : ℝ) =
        ∑ r ∈ (n / d).divisors, ArithmeticFunction.vonMangoldt r :=
      (ArithmeticFunction.vonMangoldt_sum (n := n / d)).symm
    rw [hlog_eq, ← Finset.sum_filter_add_sum_filter_not (n / d).divisors (fun r => r ≤ W),
      mul_add, Finset.mul_sum, add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [Finset.mem_filter, not_le]
  -- Step 2: Drop the redundant condition `W < n / m` in Term 3
  have hterm3 :
      ∑ m ∈ n.divisors.filter (fun m => W < m ∧ W < n / m),
        (ArithmeticFunction.moebius m : ℝ) *
          (∑ r ∈ (n / m).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) =
      ∑ m ∈ n.divisors.filter (fun m => ¬ m ≤ W),
        (ArithmeticFunction.moebius m : ℝ) *
          (∑ r ∈ (n / m).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) := by
    refine Finset.sum_subset (by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm1, hWm, _⟩
      exact Finset.mem_filter.mpr ⟨hm1, by omega⟩) ?_
    intro m hm hmnot
    rcases Finset.mem_filter.mp hm with ⟨hm1, hmgt⟩
    have hle : n / m ≤ W := by
      by_contra hgt
      exact hmnot (Finset.mem_filter.mpr ⟨hm1, by omega, by omega⟩)
    have hempty : (n / m).divisors.filter (fun r => W < r) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hr hWr
      have hrle : r ≤ n / m := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)
        (Nat.mem_divisors.mp hr).1
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
  -- Step 3: Recombine d ≤ W and d > W into all d ∈ n.divisors
  rw [hterm12, hterm3, Finset.sum_filter_add_sum_filter_not]
  -- Step 4: Swap order of summation over pairs (d, r) with d * r ∣ n and W < r
  have hswap :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (∑ r ∈ (n / d).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) =
      ∑ r ∈ n.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r *
        (∑ d ∈ (n / r).divisors, (ArithmeticFunction.moebius d : ℝ)) := by
    simp_rw [Finset.mul_sum]
    set P1 := n.divisors.sigma (fun d => (n / d).divisors.filter (fun r => W < r))
    set P2 := (n.divisors.filter (fun r => W < r)).sigma (fun r => (n / r).divisors)
    rw [Finset.sum_sigma' n.divisors (fun d => (n / d).divisors.filter (fun r => W < r))
        (fun d r => (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r),
      Finset.sum_sigma' (n.divisors.filter (fun r => W < r)) (fun r => (n / r).divisors)
        (fun r d => ArithmeticFunction.vonMangoldt r * (ArithmeticFunction.moebius d : ℝ))]
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_filter.mp hx2 with ⟨hr_div, hWr⟩
      have hd_dvd : x.1 ∣ n := (Nat.mem_divisors.mp hx1).1
      have hr_dvd_nd : x.2 ∣ n / x.1 := (Nat.mem_divisors.mp hr_div).1
      have hdr_dvd : x.1 * x.2 ∣ n := by
        obtain ⟨k, hk⟩ := hr_dvd_nd
        have h1 : x.1 * (n / x.1) = n := Nat.mul_div_cancel' hd_dvd
        exact ⟨k, by rw [← h1, hk]; ring⟩
      have hr_dvd : x.2 ∣ n := dvd_trans (dvd_mul_left x.2 x.1) hdr_dvd
      have hd_dvd_nr : x.1 ∣ n / x.2 := by
        obtain ⟨k, hk⟩ := hdr_dvd
        have hr_pos : 0 < x.2 := by omega
        exact ⟨k, by
          have : n / x.2 = x.1 * k := by
            rw [hk, show x.1 * x.2 * k = (x.1 * k) * x.2 by ring, Nat.mul_div_cancel _ hr_pos]
          exact this⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd, by omega⟩, hWr⟩,
        Nat.mem_divisors.mpr ⟨hd_dvd_nr, ?_⟩⟩
      exact (Nat.div_pos (Nat.le_of_dvd hn_pos hr_dvd) (by omega)).ne'
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hy1, hy2⟩
      rcases Finset.mem_filter.mp hy1 with ⟨hr_div, hWr⟩
      have hr_dvd : y.1 ∣ n := (Nat.mem_divisors.mp hr_div).1
      have hd_dvd_nr : y.2 ∣ n / y.1 := (Nat.mem_divisors.mp hy2).1
      have hrd_dvd : y.1 * y.2 ∣ n := by
        obtain ⟨k, hk⟩ := hd_dvd_nr
        have h1 : y.1 * (n / y.1) = n := Nat.mul_div_cancel' hr_dvd
        exact ⟨k, by rw [← h1, hk]; ring⟩
      have hd_dvd : y.2 ∣ n := dvd_trans (dvd_mul_left y.2 y.1) hrd_dvd
      have hd_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
      have hr_dvd_nd : y.1 ∣ n / y.2 := by
        obtain ⟨k, hk⟩ := hrd_dvd
        exact ⟨k, by
          have : n / y.2 = y.1 * k := by
            rw [hk, show y.1 * y.2 * k = (y.1 * k) * y.2 by ring, Nat.mul_div_cancel _ hd_pos]
          exact this⟩
      refine ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd_nd,
          (Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) hd_pos).ne'⟩, hWr⟩⟩, rfl⟩
    · intro x _; ring
  rw [hswap]
  -- Step 5: Möbius inversion collapses the inner sum to `if r = n then 1 else 0`
  have hmoeb_sum : ∀ r ∈ n.divisors.filter (fun r => W < r),
      ArithmeticFunction.vonMangoldt r * (∑ d ∈ (n / r).divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if r = n then ArithmeticFunction.vonMangoldt n else 0 := by
    intro r hr
    have hr_dvd : r ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hn_pos
    have hsum_int : (∑ d ∈ (n / r).divisors, (ArithmeticFunction.moebius d : ℤ)) =
        if n / r = 1 then 1 else 0 := by
      have h1 := ArithmeticFunction.moebius_mul_coe_zeta
      have h2 := congr_arg (fun g : ArithmeticFunction ℤ => g (n / r)) h1
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h2
      have h3 : ∑ x ∈ (n / r).divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 1 =
          ∑ d ∈ (n / r).divisors, (ArithmeticFunction.moebius d : ℤ) := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun a _ => (ArithmeticFunction.moebius a : ℤ) * 1)]
        simp
      have h4 : ∑ x ∈ (n / r).divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
          ∑ x ∈ (n / r).divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 1 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2 ∘ (fun h => by
          have := (Nat.mem_divisorsAntidiagonal.mp hx).1; rw [h, mul_zero] at this; exact this.symm)
        simp [ArithmeticFunction.zeta_apply, hx2]
      rw [h4, h3] at h2
      exact h2
    have hsum_real : (∑ d ∈ (n / r).divisors, (ArithmeticFunction.moebius d : ℝ)) =
        if n / r = 1 then 1 else 0 := by
      have : ((∑ d ∈ (n / r).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) =
          ((if n / r = 1 then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast hsum_int
      push_cast at this
      simpa using this
    rw [hsum_real]
    have hiff : n / r = 1 ↔ r = n := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hr_dvd
        rw [h1, mul_one] at this; exact this
      · rintro rfl; exact Nat.div_self hn_pos
    by_cases heq : r = n
    · rw [if_pos (hiff.mpr heq), if_pos heq, heq, mul_one]
    · rw [if_neg (mt hiff.mp heq), if_neg heq, mul_zero]
  rw [Finset.sum_congr rfl hmoeb_sum, Finset.sum_ite_eq']
  have hn_mem : n ∈ n.divisors.filter (fun r => W < r) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn_pos.ne'⟩, hn⟩
  rw [if_pos hn_mem]

/-- Full `z`-rough Vaughan decomposition summed over `n ∈ Ioo W N` with `n.Coprime N ∧ isRough z n`. -/
lemma vaughan_rough_sum_decomp {N W z : ℕ} (hN : 1 ≤ N) (hW : 1 ≤ W) (F : ℕ → ℝ) :
    let α₀ : ℕ → ℝ := fun m =>
      if m.Coprime N ∧ ChowlaCore.isRough z m then (ArithmeticFunction.moebius m : ℝ) else 0
    let β₀ : ℕ → ℝ := fun u =>
      if u.Coprime N ∧ ChowlaCore.isRough z u then
        ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r
      else 0
    (∑ n ∈ (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n),
      ArithmeticFunction.vonMangoldt n * F (N - n)) =
    (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
          Real.log (c : ℝ) * F (N - d * c)) -
    (∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
      ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ ChowlaCore.isRough z r),
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
          ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
            (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c)) +
    (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
      α₀ m * β₀ u * F (N - m * u)) := by
  intro α₀ β₀
  set S := (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n)
  have hpoint :
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * F (N - n) =
      (∑ n ∈ S, (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) * F (N - n)) -
      (∑ n ∈ S, (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
          ∑ r ∈ (n / d).divisors.filter (fun r => r ≤ W),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r) * F (N - n)) +
      (∑ n ∈ S, (∑ m ∈ n.divisors.filter (fun m => W < m ∧ W < n / m),
          (ArithmeticFunction.moebius m : ℝ) *
            (∑ r ∈ (n / m).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r)) * F (N - n)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hWn : W < n := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1).1
    rw [vonMangoldt_vaughan_pointwise hW hWn]
    ring
  rw [hpoint]
  -- Re-index Term 1: n = d * c
  have hT1 :
      (∑ n ∈ S, (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
          (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) * F (N - n)) =
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
        (ArithmeticFunction.moebius d : ℝ) *
          ∑ c ∈ (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
            Real.log (c : ℝ) * F (N - d * c) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma' S (fun n => n.divisors.filter (fun d => d ≤ W))
        (fun n d => (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) * F (N - n)),
      Finset.sum_sigma' ((Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d))
        (fun d => (Finset.Ioc (W / d) ((N - 1) / d)).filter (fun c => c.Coprime N ∧ ChowlaCore.isRough z c))
        (fun d c => (ArithmeticFunction.moebius d : ℝ) * (Real.log (c : ℝ) * F (N - d * c)))]
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hxS, hxd⟩
      rcases Finset.mem_filter.mp hxS with ⟨hxI, hcop, hrough⟩
      rcases Finset.mem_Ioo.mp hxI with ⟨hWn, hnN⟩
      rcases Finset.mem_filter.mp hxd with ⟨hd_div, hdW⟩
      have hd_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hc_pos : 0 < x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hd_dvd
      have hcop_dc : x.2.Coprime N ∧ (x.1 / x.2).Coprime N := by
        rw [← hmul] at hcop; exact Nat.coprime_mul_iff_left.mp hcop
      have hrough_dc : ChowlaCore.isRough z x.2 ∧ ChowlaCore.isRough z (x.1 / x.2) := by
        rw [← hmul] at hrough; exact (isRough_mul_iff hd_pos hc_pos).mp hrough
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hdW⟩, hcop_dc.1, hrough_dc.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hcop_dc.2, hrough_dc.2⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hmul]; exact hWn)
      · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
      have h2 : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
      rcases x₁ with ⟨a₁, b₁⟩
      rcases x₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hc⟩
      have h1eq := Nat.mul_div_cancel' h1
      have h2eq := Nat.mul_div_cancel' h2
      dsimp only at h1eq h2eq hc
      have hn : a₁ = a₂ := h1eq.symm.trans (hc ▸ h2eq)
      subst hn; rfl
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hyd, hyc⟩
      rcases Finset.mem_filter.mp hyd with ⟨hdI, hdcop, hdrough⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
      rcases Finset.mem_filter.mp hyc with ⟨hcI, hccop, hcrough⟩
      rcases Finset.mem_Ioc.mp hcI with ⟨hclo, hchi⟩
      have hc1 : 1 ≤ y.2 := Nat.zero_lt_of_lt hclo
      have hW_lt : W < y.1 * y.2 := by
        have := (Nat.div_lt_iff_lt_mul hd1).mp hclo; rw [mul_comm] at this; exact this
      have hlt_N : y.1 * y.2 < N := by
        have := (Nat.le_div_iff_mul_le hd1).mp hchi; rw [mul_comm] at this; omega
      have hcop : (y.1 * y.2).Coprime N := hdcop.mul_left hccop
      have hrough : ChowlaCore.isRough z (y.1 * y.2) := (isRough_mul_iff hd1 hc1).mpr ⟨hdrough, hcrough⟩
      refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioo.mpr ⟨hW_lt, hlt_N⟩, hcop, hrough⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hd1 hc1).ne'⟩, hdW⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel_left y.2 hd1]
    · intro x hx
      have hd_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1
      dsimp only
      rw [Nat.mul_div_cancel' hd_dvd]; ring
  -- Re-index Term 2: n = (d * r) * c
  have hT2 :
      (∑ n ∈ S, (∑ d ∈ n.divisors.filter (fun d => d ≤ W),
          ∑ r ∈ (n / d).divisors.filter (fun r => r ≤ W),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r) * F (N - n)) =
      ∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d),
        ∑ r ∈ (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ ChowlaCore.isRough z r),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r *
            ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
              (fun c => c.Coprime N ∧ ChowlaCore.isRough z c), F (N - (d * r) * c) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    set LHS := (S.sigma (fun n => n.divisors.filter (fun d => d ≤ W))).sigma
      (fun nd => (nd.1 / nd.2).divisors.filter (fun r => r ≤ W))
    set Dset := (Finset.Icc 1 W).filter (fun d => d.Coprime N ∧ ChowlaCore.isRough z d)
    set RHS := (Dset ×ˢ Dset).sigma (fun dr =>
      (Finset.Ioc (W / (dr.1 * dr.2)) ((N - 1) / (dr.1 * dr.2))).filter
        (fun c => c.Coprime N ∧ ChowlaCore.isRough z c))
    have hL :
        (∑ n ∈ S, ∑ d ∈ n.divisors.filter (fun d => d ≤ W),
          ∑ r ∈ (n / d).divisors.filter (fun r => r ≤ W),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r * F (N - n)) =
        ∑ x ∈ LHS, (ArithmeticFunction.moebius x.1.2 : ℝ) * ArithmeticFunction.vonMangoldt x.2 * F (N - x.1.1) := by
      have h1 := Finset.sum_sigma' S (fun n => n.divisors.filter (fun d => d ≤ W))
        (fun n d => ∑ r ∈ (n / d).divisors.filter (fun r => r ≤ W),
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r * F (N - n))
      have h2 := Finset.sum_sigma' (S.sigma (fun n => n.divisors.filter (fun d => d ≤ W)))
        (fun nd => (nd.1 / nd.2).divisors.filter (fun r => r ≤ W))
        (fun nd r => (ArithmeticFunction.moebius nd.2 : ℝ) * ArithmeticFunction.vonMangoldt r * F (N - nd.1))
      rw [h1, h2]
    have hR :
        (∑ d ∈ Dset, ∑ r ∈ Dset,
          ∑ c ∈ (Finset.Ioc (W / (d * r)) ((N - 1) / (d * r))).filter
            (fun c => c.Coprime N ∧ ChowlaCore.isRough z c),
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt r * F (N - (d * r) * c)) =
        ∑ y ∈ RHS, (ArithmeticFunction.moebius y.1.1 : ℝ) * ArithmeticFunction.vonMangoldt y.1.2 *
          F (N - (y.1.1 * y.1.2) * y.2) := by
      rw [← Finset.sum_product']
      exact Finset.sum_sigma' (Dset ×ˢ Dset)
        (fun dr => (Finset.Ioc (W / (dr.1 * dr.2)) ((N - 1) / (dr.1 * dr.2))).filter
          (fun c => c.Coprime N ∧ ChowlaCore.isRough z c))
        (fun dr c => (ArithmeticFunction.moebius dr.1 : ℝ) * ArithmeticFunction.vonMangoldt dr.2 *
          F (N - (dr.1 * dr.2) * c))
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ => ⟨(x.1.2, x.2), x.1.1 / (x.1.2 * x.2)⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hx1, hxr⟩
      rcases Finset.mem_sigma.mp hx1 with ⟨hxn, hxd⟩
      rcases Finset.mem_filter.mp hxn with ⟨hnI, hncop, hnrough⟩
      rcases Finset.mem_Ioo.mp hnI with ⟨hWn, hnN⟩
      rcases Finset.mem_filter.mp hxd with ⟨hd_div, hdW⟩
      rcases Finset.mem_filter.mp hxr with ⟨hr_div, hrW⟩
      have hd_dvd : x.1.2 ∣ x.1.1 := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 0 < x.1.2 := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hr_dvd_nd : x.2 ∣ x.1.1 / x.1.2 := (Nat.mem_divisors.mp hr_div).1
      have hnd_pos : 0 < x.1.1 / x.1.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      have hr_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hr_dvd_nd hnd_pos
      have hdr_dvd : x.1.2 * x.2 ∣ x.1.1 := by
        obtain ⟨k, hk⟩ := hr_dvd_nd
        have h1 := Nat.mul_div_cancel' hd_dvd
        exact ⟨k, by rw [← h1, hk]; ring⟩
      have hdr_pos : 0 < x.1.2 * x.2 := Nat.mul_pos hd_pos hr_pos
      have hc_pos : 0 < x.1.1 / (x.1.2 * x.2) := Nat.div_pos (Nat.le_of_dvd (by omega) hdr_dvd) hdr_pos
      have hmul : (x.1.2 * x.2) * (x.1.1 / (x.1.2 * x.2)) = x.1.1 := Nat.mul_div_cancel' hdr_dvd
      have hcop1 := Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hncop)
      have hcop_dr := Nat.coprime_mul_iff_left.mp hcop1.1
      have hrough1 := (isRough_mul_iff hdr_pos hc_pos).mp (hmul.symm ▸ hnrough)
      have hrough_dr := (isRough_mul_iff hd_pos hr_pos).mp hrough1.1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hdW⟩, hcop_dr.1, hrough_dr.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hrW⟩, hcop_dr.2, hrough_dr.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hcop1.2, hrough1.2⟩⟩
      · exact (Nat.div_lt_iff_lt_mul hdr_pos).mpr (by rw [mul_comm, hmul]; exact hWn)
      · exact (Nat.le_div_iff_mul_le hdr_pos).mpr (by rw [mul_comm, hmul]; omega)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1d : x₁.1.2 ∣ x₁.1.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₁).1).2).1).1
      have h1r : x₁.2 ∣ x₁.1.1 / x₁.1.2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
      have h2d : x₂.1.2 ∣ x₂.1.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx₂).1).2).1).1
      have h2r : x₂.2 ∣ x₂.1.1 / x₂.1.2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
      have h1dr : x₁.1.2 * x₁.2 ∣ x₁.1.1 := by
        obtain ⟨k, hk⟩ := h1r; exact ⟨k, by rw [← Nat.mul_div_cancel' h1d, hk]; ring⟩
      have h2dr : x₂.1.2 * x₂.2 ∣ x₂.1.1 := by
        obtain ⟨k, hk⟩ := h2r; exact ⟨k, by rw [← Nat.mul_div_cancel' h2d, hk]; ring⟩
      rcases x₁ with ⟨⟨n₁, d₁⟩, r₁⟩
      rcases x₂ with ⟨⟨n₂, d₂⟩, r₂⟩
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, hc⟩
      have e1 := Nat.mul_div_cancel' h1dr
      have e2 := Nat.mul_div_cancel' h2dr
      dsimp only at e1 e2 hc
      have hn : n₁ = n₂ := e1.symm.trans (by rw [hc]; exact e2)
      subst hn; rfl
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hydr, hyc⟩
      rcases Finset.mem_product.mp hydr with ⟨hyd, hyr⟩
      rcases Finset.mem_filter.mp hyd with ⟨hdI, hdcop, hdrough⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdW⟩
      rcases Finset.mem_filter.mp hyr with ⟨hrI, hrcop, hrrough⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
      rcases Finset.mem_filter.mp hyc with ⟨hcI, hccop, hcrough⟩
      rcases Finset.mem_Ioc.mp hcI with ⟨hclo, hchi⟩
      have hdr_pos : 0 < y.1.1 * y.1.2 := Nat.mul_pos hd1 hr1
      have hc_pos : 0 < y.2 := Nat.zero_lt_of_lt hclo
      have hW_lt : W < (y.1.1 * y.1.2) * y.2 := by
        have := (Nat.div_lt_iff_lt_mul hdr_pos).mp hclo; rw [mul_comm] at this; exact this
      have hlt_N : (y.1.1 * y.1.2) * y.2 < N := by
        have := (Nat.le_div_iff_mul_le hdr_pos).mp hchi; rw [mul_comm] at this; omega
      have hcop : ((y.1.1 * y.1.2) * y.2).Coprime N := (hdcop.mul_left hrcop).mul_left hccop
      have hrough : ChowlaCore.isRough z ((y.1.1 * y.1.2) * y.2) :=
        (isRough_mul_iff hdr_pos hc_pos).mpr ⟨(isRough_mul_iff hd1 hr1).mpr ⟨hdrough, hrrough⟩, hcrough⟩
      refine ⟨⟨⟨(y.1.1 * y.1.2) * y.2, y.1.1⟩, y.1.2⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨
          Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hW_lt, hlt_N⟩, hcop, hrough⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨y.1.2 * y.2, by ring⟩, (Nat.mul_pos hdr_pos hc_pos).ne'⟩, hdW⟩⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, ?_⟩, hrW⟩⟩
        · have hdiv : (y.1.1 * y.1.2) * y.2 / y.1.1 = y.1.2 * y.2 := by
            rw [mul_assoc, Nat.mul_div_cancel_left _ hd1]
          rw [hdiv]; exact dvd_mul_right y.1.2 y.2
        · have hdiv : (y.1.1 * y.1.2) * y.2 / y.1.1 = y.1.2 * y.2 := by
            rw [mul_assoc, Nat.mul_div_cancel_left _ hd1]
          rw [hdiv]; exact (Nat.mul_pos hr1 hc_pos).ne'
      · dsimp only
        rw [Nat.mul_div_cancel_left y.2 hdr_pos]
    · intro x hx
      have h1d : x.1.2 ∣ x.1.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).1).2).1).1
      have h1r : x.2 ∣ x.1.1 / x.1.2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1
      have h1dr : x.1.2 * x.2 ∣ x.1.1 := by
        obtain ⟨k, hk⟩ := h1r; exact ⟨k, by rw [← Nat.mul_div_cancel' h1d, hk]; ring⟩
      dsimp only
      rw [Nat.mul_div_cancel' h1dr]
  -- Re-index Term 3: n = m * u
  have hT3 :
      (∑ n ∈ S, (∑ m ∈ n.divisors.filter (fun m => W < m ∧ W < n / m),
          (ArithmeticFunction.moebius m : ℝ) *
            (∑ r ∈ (n / m).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r)) * F (N - n)) =
      ∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
        α₀ m * β₀ u * F (N - m * u) := by
    simp_rw [Finset.sum_mul]
    set S_mu := ((Finset.Ioo W N).filter (fun m => m.Coprime N ∧ ChowlaCore.isRough z m)).sigma
      (fun m => (Finset.Ioo W N).filter (fun u => m * u < N ∧ u.Coprime N ∧ ChowlaCore.isRough z u))
    have hR3 :
        (∑ m ∈ Finset.Ioo W N, ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
          α₀ m * β₀ u * F (N - m * u)) =
        ∑ y ∈ S_mu,
          (ArithmeticFunction.moebius y.1 : ℝ) *
            (∑ r ∈ y.2.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) *
            F (N - y.1 * y.2) := by
      have h1 : ∀ m ∈ Finset.Ioo W N,
          ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N), α₀ m * β₀ u * F (N - m * u) =
          if m.Coprime N ∧ ChowlaCore.isRough z m then
            ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N ∧ u.Coprime N ∧ ChowlaCore.isRough z u),
              (ArithmeticFunction.moebius m : ℝ) *
                (∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) *
                F (N - m * u)
          else 0 := by
        intro m _
        dsimp only [α₀, β₀]
        split_ifs with hm
        · have hpull :
              (∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
                (ArithmeticFunction.moebius m : ℝ) *
                  (if u.Coprime N ∧ ChowlaCore.isRough z u then
                    ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0) *
                  F (N - m * u)) =
              ∑ u ∈ (Finset.Ioo W N).filter (fun u => m * u < N),
                if u.Coprime N ∧ ChowlaCore.isRough z u then
                  (ArithmeticFunction.moebius m : ℝ) *
                    (∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) *
                    F (N - m * u)
                else 0 :=
            Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          rw [hpull, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp [and_assoc]
        · simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      exact Finset.sum_sigma'
        ((Finset.Ioo W N).filter (fun m => m.Coprime N ∧ ChowlaCore.isRough z m))
        (fun m => (Finset.Ioo W N).filter (fun u => m * u < N ∧ u.Coprime N ∧ ChowlaCore.isRough z u))
        (fun m u => (ArithmeticFunction.moebius m : ℝ) *
          (∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) *
          F (N - m * u))
    rw [hR3, Finset.sum_sigma' S (fun n => n.divisors.filter (fun m => W < m ∧ W < n / m))
        (fun n m => (ArithmeticFunction.moebius m : ℝ) *
          (∑ r ∈ (n / m).divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) * F (N - n))]
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hxS, hxm⟩
      rcases Finset.mem_filter.mp hxS with ⟨hxI, hcop, hrough⟩
      rcases Finset.mem_Ioo.mp hxI with ⟨hWn, hnN⟩
      rcases Finset.mem_filter.mp hxm with ⟨hm_div, hWm, hWu⟩
      have hm_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp hm_div).1
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hm_dvd
      have hm_lt_N : x.2 < N := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hm_dvd) hnN
      have hu_lt_N : x.1 / x.2 < N := lt_of_le_of_lt (Nat.div_le_self x.1 x.2) hnN
      have hcop_mu := Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hcop)
      have hrough_mu := (isRough_mul_iff (by omega) (by omega)).mp (hmul.symm ▸ hrough)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hWm, hm_lt_N⟩, hcop_mu.1, hrough_mu.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hWu, hu_lt_N⟩, by rw [hmul]; exact hnN, hcop_mu.2, hrough_mu.2⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
      have h2 : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
      rcases x₁ with ⟨a₁, b₁⟩
      rcases x₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hu⟩
      have h1eq := Nat.mul_div_cancel' h1
      have h2eq := Nat.mul_div_cancel' h2
      dsimp only at h1eq h2eq hu
      have hn : a₁ = a₂ := h1eq.symm.trans (hu ▸ h2eq)
      subst hn; rfl
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hym, hyu⟩
      rcases Finset.mem_filter.mp hym with ⟨hmI, hmcop, hmrough⟩
      rcases Finset.mem_Ioo.mp hmI with ⟨hWm, _⟩
      rcases Finset.mem_filter.mp hyu with ⟨huI, hmuN, hucop, hurough⟩
      rcases Finset.mem_Ioo.mp huI with ⟨hWu, _⟩
      have hm1 : 0 < y.1 := lt_of_le_of_lt (Nat.zero_le W) hWm
      have hu1 : 0 < y.2 := lt_of_le_of_lt (Nat.zero_le W) hWu
      have hW_lt : W < y.1 * y.2 := by nlinarith
      have hcop : (y.1 * y.2).Coprime N := hmcop.mul_left hucop
      have hrough : ChowlaCore.isRough z (y.1 * y.2) :=
        (isRough_mul_iff hm1 hu1).mpr ⟨hmrough, hurough⟩
      refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr ⟨
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hW_lt, hmuN⟩, hcop, hrough⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hm1 hu1).ne'⟩, hWm,
          by rw [Nat.mul_div_cancel_left y.2 hm1]; exact hWu⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel_left y.2 hm1]
    · intro x hx
      have hm_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1
      dsimp only
      rw [Nat.mul_div_cancel' hm_dvd]
  rw [hT1, hT2, hT3]

end KcOmegaParityExceptionalIntervalV2.VaughanSplit
