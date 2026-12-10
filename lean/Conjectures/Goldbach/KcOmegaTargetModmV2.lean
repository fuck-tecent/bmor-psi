import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaTargetMobiusRate.MertensPnt
import Conjectures.Goldbach.KcOmegaTargetMobiusRate.AtypicalPrimes
import Conjectures.Goldbach.KcOmegaTargetModmV2.MainTermZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.AtypicalIntZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeICharZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeIIZ

/-!
# Equidistribution of `Ω(N - p)` Modulo `m` at a Target `N`

Combines `KcOmegaTargetModmV2.TypeIIZ.typical_vonMangoldt_z_asymp`,
`KcOmegaTargetModmV2.AtypicalIntZ`, `KcOmegaTargetModmV2.MainTermZ.main_term_o_N`,
`KcOmegaTargetMobiusRate.AtypicalPrimes.atypical_primes_bound`, and finite Fourier inversion
modulo `m ≥ 2` to prove `Conjectures.Goldbach.KcOmegaTargetModmV2`.
-/

namespace KcOmegaTargetModmV2.Final

open Finset ArithmeticFunction KcOmegaTargetMobiusRate.MertensPnt
  KcOmegaTargetMobiusRate.AtypicalPrimes
open KcOmegaTargetModmV2.MainTermZ
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open KcOmegaTargetModmV2.AtypicalIntZ
open KcOmegaTargetModmV2.TypeICharZ
open KcOmegaTargetModmV2.TypeIIZ
open scoped BigOperators Classical

noncomputable section

/-- Complex `1`-bounded analogue of `VaughanSplit.prime_sum_to_vonMangoldt_typical`:
reduces `∑_{p < N} f (N - p)` for `f : ℕ → ℂ` with `‖f v‖ ≤ 1` to the atypical prime count
plus `(1 / log N) * ∑_{n ∈ Ioo W N, n ⊥ N, rough_z n, typ (N - n)} Λ(n) * f (N - n)`. -/
private lemma prime_sum_to_vonMangoldt_typical_C
    {N W z : ℕ} (hN : 100 ≤ N) (hL16 : 16 ≤ Real.log (N : ℝ))
    (typ : ℕ → Prop) [DecidablePred typ]
    (f : ℕ → ℂ) (hf : ∀ v, ‖f v‖ ≤ 1) :
    let L : ℝ := Real.log (N : ℝ)
    ‖∑ p ∈ (Finset.range N).filter Nat.Prime, f (N - p)‖ ≤
      (((Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))).card : ℝ) +
      (12 * (N : ℝ) / L ^ 2 + (piNat N : ℝ) * (Real.log L / L)) +
      (2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ)) +
      ‖∑ n ∈ (Finset.Ioo W N).filter (fun n =>
          n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)‖ / L := by
  intro L
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set P := (Finset.range N).filter Nat.Prime
  set P_typ := (Finset.range N).filter (fun p => p.Prime ∧ typ (N - p))
  set P_atyp := (Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))
  -- Step 1: Split into typical and atypical primes
  have hsplit_typ :
      ∑ p ∈ P, f (N - p) = (∑ p ∈ P_atyp, f (N - p)) + (∑ p ∈ P_typ, f (N - p)) := by
    have h1 := Finset.sum_filter_add_sum_filter_not P (fun p => ¬ typ (N - p)) (fun p => f (N - p))
    have hA : P.filter (fun p => ¬ typ (N - p)) = P_atyp := by ext p; simp [P, P_atyp, and_assoc]
    have hT : P.filter (fun p => ¬ ¬ typ (N - p)) = P_typ := by ext p; simp [P, P_typ, and_assoc]
    rw [hA, hT] at h1; exact h1.symm
  have hatyp_bd : ‖∑ p ∈ P_atyp, f (N - p)‖ ≤ (P_atyp.card : ℝ) := by
    calc ‖∑ p ∈ P_atyp, f (N - p)‖
        ≤ ∑ p ∈ P_atyp, ‖f (N - p)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P_atyp, (1 : ℝ) := Finset.sum_le_sum fun p _ => hf (N - p)
      _ = (P_atyp.card : ℝ) := by simp
  -- Step 2: Replace weight `1` by `(log p) / L` on `P_typ`
  have hweight_diff :
      ‖(∑ p ∈ P_typ, f (N - p)) -
       (∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) / (L : ℂ)‖ ≤
      12 * (N : ℝ) / L ^ 2 + (piNat N : ℝ) * (Real.log L / L) := by
    have heq : (∑ p ∈ P_typ, f (N - p)) -
        (∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) / (L : ℂ) =
        ∑ p ∈ P_typ, ((1 - Real.log (p : ℝ) / L : ℝ) : ℂ) * f (N - p) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    rw [heq]
    have hterm_le : ∀ p ∈ P_typ,
        ‖((1 - Real.log (p : ℝ) / L : ℝ) : ℂ) * f (N - p)‖ ≤ 1 - Real.log (p : ℝ) / L := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, _⟩
      have hlog_le : Real.log (p : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (by exact_mod_cast (Finset.mem_range.mp hpN).le)
      have hnn : 0 ≤ 1 - Real.log (p : ℝ) / L := by linarith [(div_le_one hLpos).mpr hlog_le]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf (N - p))
    set M : ℕ := ⌊(N : ℝ) / L⌋₊
    set PN := (Finset.range (N + 1)).filter Nat.Prime
    have hsub_P : P_typ ⊆ PN := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hpN; omega), hpr⟩
    have hsum1 : ‖∑ p ∈ P_typ, ((1 - Real.log (p : ℝ) / L : ℝ) : ℂ) * f (N - p)‖ ≤
        ∑ p ∈ PN, (1 - Real.log (p : ℝ) / L) := by
      calc _ ≤ ∑ p ∈ P_typ, ‖((1 - Real.log (p : ℝ) / L : ℝ) : ℂ) * f (N - p)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ P_typ, (1 - Real.log (p : ℝ) / L) := Finset.sum_le_sum hterm_le
        _ ≤ ∑ p ∈ PN, (1 - Real.log (p : ℝ) / L) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun p hp _ => ?_
            rcases Finset.mem_filter.mp hp with ⟨hpN, hpr⟩
            have hp_le : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hpN)
            linarith [(div_le_one hLpos).mpr (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp_le)]
    rw [← Finset.sum_filter_add_sum_filter_not PN (fun p => p ≤ M)] at hsum1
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
        rw [hN_eq, hsq_exp]; nlinarith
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
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogL : Real.log L ≤ L / 4 + 2 := by
          have h2 : Real.log (L / 4) ≤ L / 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 4 by linarith)]
          rw [Real.log_div hLpos.ne' (by norm_num)] at h2
          linarith [log_four_le_two]
        linarith
      have h1 : Real.log ((N : ℝ) / (2 * L)) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by positivity) hM_ge_half
      rw [Real.log_div hNpos.ne' (by positivity)] at h1; linarith
    have hsm_part : ∑ p ∈ PN.filter (fun p => p ≤ M), (1 - Real.log (p : ℝ) / L) ≤ 12 * (N : ℝ) / L ^ 2 := by
      have hsub : PN.filter (fun p => p ≤ M) ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpPN, hpM⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hpPN).2⟩
      calc ∑ p ∈ PN.filter (fun p => p ≤ M), (1 - Real.log (p : ℝ) / L)
          ≤ ∑ _p ∈ PN.filter (fun p => p ≤ M), (1 : ℝ) := Finset.sum_le_sum fun p hp => by
            have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le)
            linarith [div_nonneg hlog_nn hLpos.le]
        _ = ((PN.filter (fun p => p ≤ M)).card : ℝ) := by simp
        _ ≤ (piNat M : ℝ) := by unfold piNat; exact_mod_cast Finset.card_le_card hsub
        _ ≤ 6 * (M : ℝ) / Real.log (M : ℝ) := piNat_upper_bound M hM_ge4
        _ ≤ 6 * ((N : ℝ) / L) / (L / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
              (by linarith) hlogM_ge
        _ = 12 * (N : ℝ) / L ^ 2 := by field_simp [hLpos.ne']; ring
    have hlg_part : ∑ p ∈ PN.filter (fun p => ¬ p ≤ M), (1 - Real.log (p : ℝ) / L) ≤
        (piNat N : ℝ) * (Real.log L / L) := by
      calc ∑ p ∈ PN.filter (fun p => ¬ p ≤ M), (1 - Real.log (p : ℝ) / L)
          ≤ ∑ _p ∈ PN.filter (fun p => ¬ p ≤ M), (Real.log L / L) := Finset.sum_le_sum fun p hp => by
            have hpM : M < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
            have hp_ge : (N : ℝ) / L ≤ (p : ℝ) := by
              have h1 : (N : ℝ) / L < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) / L)
              have h2 : ((M + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpM
              linarith
            have hlog_ge : L - Real.log L ≤ Real.log (p : ℝ) := by
              have h1 := Real.log_le_log (by positivity) hp_ge
              rwa [Real.log_div hNpos.ne' hLpos.ne'] at h1
            have hdiv := div_le_div_of_nonneg_right hlog_ge hLpos.le
            have hsub_eq : (L - Real.log L) / L = 1 - Real.log L / L := by rw [sub_div, div_self hLpos.ne']
            linarith
        _ = ((PN.filter (fun p => ¬ p ≤ M)).card : ℝ) * (Real.log L / L) := by simp
        _ ≤ (piNat N : ℝ) * (Real.log L / L) := mul_le_mul_of_nonneg_right
            (by unfold piNat; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (div_nonneg (Real.log_nonneg (by linarith)) hLpos.le)
    linarith
  -- Step 3: Compare `∑_{p ∈ P_typ} log p * f(N-p)` with `∑_{n ∈ T_good} Λ(n) * f(N-n)`
  set T_good := (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n))
  set P_good := (Finset.range N).filter (fun p => p.Prime ∧ typ (N - p) ∧ W < p ∧ z < p ∧ p.Coprime N)
  have hPgood_sub_Ptyp : P_good ⊆ P_typ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, htyp, _⟩
    exact Finset.mem_filter.mpr ⟨hpN, hpr, htyp⟩
  have hPgood_sub_Tgood : P_good ⊆ T_good := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpN, hpr, htyp, hWp, hzp, hcop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hWp, Finset.mem_range.mp hpN⟩, hcop, ?_, htyp⟩
    refine ⟨hpr.one_le, fun q hq => ?_⟩
    rw [hpr.primeFactors, Finset.mem_singleton] at hq; rwa [hq]
  have hagree : ∑ p ∈ P_good, (Real.log (p : ℝ) : ℂ) * f (N - p) =
      ∑ p ∈ P_good, (ArithmeticFunction.vonMangoldt p : ℂ) * f (N - p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1]
  have hdiff_P :
      ‖(∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) -
       (∑ p ∈ P_good, (Real.log (p : ℝ) : ℂ) * f (N - p))‖ ≤
      2 * (max W z : ℝ) + 2 * L ^ 2 := by
    rw [← Finset.sum_sdiff hPgood_sub_Ptyp, add_sub_cancel_right]
    have hsub_union : P_typ \ P_good ⊆ ((Finset.range (max W z + 1)).filter Nat.Prime) ∪ N.primeFactors := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpT, hpnotG⟩
      rcases Finset.mem_filter.mp hpT with ⟨hpN, hpr, htyp⟩
      by_cases hle : p ≤ max W z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
      · refine Finset.mem_union_right _ ?_
        have hnotcop : ¬ p.Coprime N := fun hcop =>
          hpnotG (Finset.mem_filter.mpr ⟨hpN, hpr, htyp, by omega, by omega, hcop⟩)
        have hpdvd : p ∣ N := by by_contra hnd; exact hnotcop (hpr.coprime_iff_not_dvd.mpr hnd)
        exact Nat.mem_primeFactors.mpr ⟨hpr, hpdvd, by omega⟩
    have hpf_card : (N.primeFactors.card : ℝ) ≤ 2 * L := by
      have h2pow : 2 ^ N.primeFactors.card ≤ N := calc
        2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
      have hlog := Real.log_le_log (by positivity) (by exact_mod_cast h2pow : ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ))
      rw [Real.log_pow] at hlog
      nlinarith [log_two_gt_half, Nat.cast_nonneg (α := ℝ) N.primeFactors.card]
    have hpf_sum : ∑ p ∈ N.primeFactors, Real.log (p : ℝ) ≤ 2 * L ^ 2 := by
      calc ∑ p ∈ N.primeFactors, Real.log (p : ℝ)
          ≤ ∑ _p ∈ N.primeFactors, L := Finset.sum_le_sum fun p hp =>
            Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)
              (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        _ = (N.primeFactors.card : ℝ) * L := by simp
        _ ≤ (2 * L) * L := mul_le_mul_of_nonneg_right hpf_card hLpos.le
        _ = 2 * L ^ 2 := by ring
    calc ‖∑ p ∈ P_typ \ P_good, (Real.log (p : ℝ) : ℂ) * f (N - p)‖
        ≤ ∑ p ∈ P_typ \ P_good, ‖(Real.log (p : ℝ) : ℂ) * f (N - p)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ P_typ \ P_good, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp => by
          have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1.one_le)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
          exact mul_le_of_le_one_right hlog_nn (hf (N - p))
      _ ≤ ∑ p ∈ ((Finset.range (max W z + 1)).filter Nat.Prime) ∪ N.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun p hp _ => by
            rcases Finset.mem_union.mp hp with h1 | h2
            · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp h1).2.one_le)
            · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h2).one_le)
      _ ≤ thetaNat (max W z) + ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
          unfold thetaNat
          have hu := Finset.sum_union_inter (s₁ := (Finset.range (max W z + 1)).filter Nat.Prime)
            (s₂ := N.primeFactors) (f := fun p => Real.log (p : ℝ))
          have hnn : 0 ≤ ∑ p ∈ ((Finset.range (max W z + 1)).filter Nat.Prime) ∩ N.primeFactors, Real.log (p : ℝ) :=
            Finset.sum_nonneg fun p hp =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.one_le)
          linarith
      _ ≤ 2 * (max W z : ℝ) + 2 * L ^ 2 := by
          have hth := thetaNat_le_two_mul (max W z); rw [Nat.cast_max] at hth
          exact add_le_add hth hpf_sum
  have hdiff_T :
      ‖(∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) -
       (∑ p ∈ P_good, (ArithmeticFunction.vonMangoldt p : ℂ) * f (N - p))‖ ≤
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
        unfold psiNat; exact (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) Nat.Prime _).symm
      have h2 : ∑ k ∈ (Finset.range (N + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k = thetaNat N := by
        unfold thetaNat
        exact Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      linarith
    calc ‖∑ n ∈ T_good \ P_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)‖
        ≤ ∑ n ∈ T_good \ P_good, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ T_good \ P_good, ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf (N - n))
      _ ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_np fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = psiNat N - thetaNat N := hpsi_sub
      _ ≤ 4 * Real.sqrt (N : ℝ) * L := (psiNat_sub_thetaNat_bound N (by omega)).2
  -- Combine all triangle inequalities
  have hP_T_diff :
      ‖(∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) / (L : ℂ) -
       (∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) / (L : ℂ)‖ ≤
      2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
    have htri :
        ‖(∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) -
         (∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n))‖ ≤
        2 * (max W z : ℝ) + 2 * L ^ 2 + 4 * Real.sqrt (N : ℝ) * L := by
      have heq : (∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) -
          (∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) =
          ((∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) -
           (∑ p ∈ P_good, (Real.log (p : ℝ) : ℂ) * f (N - p))) -
          ((∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) -
           (∑ p ∈ P_good, (ArithmeticFunction.vonMangoldt p : ℂ) * f (N - p))) := by
        rw [← hagree]; ring
      rw [heq]; exact (norm_sub_le _ _).trans (add_le_add hdiff_P hdiff_T)
    calc ‖_‖ / L
        ≤ (2 * (max W z : ℝ) + 2 * L ^ 2 + 4 * Real.sqrt (N : ℝ) * L) / L :=
          div_le_div_of_nonneg_right htri hLpos.le
      _ = 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) := by field_simp [hLpos.ne']
  have hnorm_div : ‖(∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) / (L : ℂ)‖ =
      ‖∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)‖ / L := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLpos.le]
  have hcomb : ∑ p ∈ P, f (N - p) =
      (∑ p ∈ P_atyp, f (N - p)) +
      ((∑ p ∈ P_typ, f (N - p)) - (∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) / (L : ℂ)) +
      ((∑ p ∈ P_typ, (Real.log (p : ℝ) : ℂ) * f (N - p)) / (L : ℂ) -
       (∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) / (L : ℂ)) +
      (∑ n ∈ T_good, (ArithmeticFunction.vonMangoldt n : ℂ) * f (N - n)) / (L : ℂ) := by
    rw [hsplit_typ]; ring
  rw [hcomb]
  have htri4 : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  refine (htri4 _ _ _ _).trans ?_
  rw [hnorm_div]
  exact add_le_add (add_le_add (add_le_add hatyp_bd hweight_diff) hP_T_diff) le_rfl

/-- For every unit-circle `z_c` with `z_c.re < 1`, the shifted prime sum
`∑_{p < N} z_c^{Ω(N - p)}` is `o(π(N))`. -/
private lemma prime_sum_cpow_cardFactors_o_pi
    {z_c : ℂ} (hz_norm : ‖z_c‖ = 1) (hz_re : z_c.re < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ‖∑ p ∈ (Finset.range N).filter Nat.Prime,
          z_c ^ ArithmeticFunction.cardFactors (N - p)‖ ≤
        δ * (piNat N : ℝ) := by
  have hGRH : Goldbach.GRH :=
    fun Q _ χ s hpos hlt hzero => LFunction_eq_zero_re Q χ s hpos hlt hzero
  obtain ⟨k, hk1, N_tii, hNtii100, hTII⟩ := typical_vonMangoldt_z_asymp hGRH
  obtain ⟨C_ap, hCap, N_ap, hNap100, hAP⟩ :=
    atypical_primes_bound (1 / 8) (by norm_num) (by norm_num) k hk1
  obtain ⟨N_ai, hNai100, hAI⟩ := atypical_and_tail_S0_o_N k hk1 (δ := δ / 16) (by positivity)
  have hC2_pos : 0 < C2 := PrincipalMuPhiRough.C2_pos
  obtain ⟨N_mt, hMT⟩ := main_term_o_N hz_norm hz_re (δ := δ / (32 * C2)) (by positivity)
  obtain ⟨N_pi, hNpi4, hPiLo⟩ := piNat_lower_bound
  obtain ⟨L_sq, _, hLsq⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 160 / δ) (α := 1) (c := 1 / 2) (β := 1) (by positivity) (by norm_num) (by norm_num)
  let L_a : ℝ := max (max 100 L_sq) (max (192 / δ) ((16 / δ) ^ 2))
  let L_b : ℝ := (8 * C_ap / δ) ^ (3 : ℝ)
  let L₀ : ℝ := max L_a L_b
  let N_core : ℕ := max (max N_tii N_ap) (max N_ai (max N_mt N_pi))
  let N₀ : ℕ := max (max 100 N_core) (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨N₀, le_trans (le_max_left _ _) (le_max_left _ _), fun N hN => ?_⟩
  have hN100 : 100 ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN_core : N_core ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN_tii : N_tii ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_core
  have hN_ap : N_ap ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_core
  have hN_ai : N_ai ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_core
  have hN_mt : N_mt ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_core
  have hN_pi : N_pi ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_core
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_max_right (max 100 N_core) _).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hL100 : 100 ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hpi_lo : (N : ℝ) / L ≤ 2 * (piNat N : ℝ) := by
    have h := hPiLo N hN_pi
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hLpos]; linarith
  have hpi_nn : (0 : ℝ) ≤ (piNat N : ℝ) := Nat.cast_nonneg _
  set B : ℕ := ChowlaPoolTypeI.poolB (1 / 8 : ℝ) N
  set W : ℕ := W_val N
  set z : ℕ := z_val N
  let typ : ℕ → Prop := fun v =>
    3 * k ≤ ((Finset.range B).filter (fun j => ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j v)).card
  have hf1 : ∀ v : ℕ, ‖z_c ^ ArithmeticFunction.cardFactors v‖ ≤ 1 := fun v => by
    rw [norm_pow, hz_norm, one_pow]
  have hred := prime_sum_to_vonMangoldt_typical_C (W := W) (z := z) hN100 (by linarith) typ
    (fun v => z_c ^ ArithmeticFunction.cardFactors v) hf1
  dsimp only at hred
  -- Term 1: atypical primes ≤ (δ / 8) * piNat N
  have hT1 : (((Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))).card : ℝ) ≤
      (δ / 8) * (piNat N : ℝ) := by
    have hap := hAP N hN_ap
    dsimp only at hap
    have h38 : 8 * C_ap / δ ≤ L ^ (3 / 8 : ℝ) := by
      have hLb : (8 * C_ap / δ) ^ (3 : ℝ) ≤ L := (le_max_right _ _).trans hL_ge
      have hbase_nn : 0 ≤ 8 * C_ap / δ := by positivity
      calc 8 * C_ap / δ
          = ((8 * C_ap / δ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul hbase_nn]; norm_num
        _ ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hLb (by norm_num)
        _ ≤ L ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hdiv : C_ap / L ^ (3 / 8 : ℝ) ≤ δ / 8 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have := (div_le_iff₀ hδ).mp h38
      linarith
    calc (((Finset.range N).filter (fun p => p.Prime ∧ ¬ typ (N - p))).card : ℝ)
        ≤ C_ap * (piNat N : ℝ) / L ^ (1 / 2 - (1 / 8 : ℝ)) := hap
      _ = (C_ap / L ^ (3 / 8 : ℝ)) * (piNat N : ℝ) := by norm_num; ring
      _ ≤ (δ / 8) * (piNat N : ℝ) := mul_le_mul_of_nonneg_right hdiv hpi_nn
  -- Term 2a: `12 * N / L^2 ≤ (δ / 8) * piNat N`
  have hT2a : 12 * (N : ℝ) / L ^ 2 ≤ (δ / 8) * (piNat N : ℝ) := by
    have hL192 : 192 / δ ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge
    have h24 : 24 / L ≤ δ / 8 := by
      rw [div_le_iff₀ hLpos]
      have := (div_le_iff₀ hδ).mp hL192
      linarith
    calc 12 * (N : ℝ) / L ^ 2 = (12 / L) * ((N : ℝ) / L) := by ring
      _ ≤ (12 / L) * (2 * (piNat N : ℝ)) := mul_le_mul_of_nonneg_left hpi_lo (by positivity)
      _ = (24 / L) * (piNat N : ℝ) := by ring
      _ ≤ (δ / 8) * (piNat N : ℝ) := mul_le_mul_of_nonneg_right h24 hpi_nn
  -- Term 2b: `piNat N * (log L / L) ≤ (δ / 8) * piNat N`
  have hT2b : (piNat N : ℝ) * (Real.log L / L) ≤ (δ / 8) * (piNat N : ℝ) := by
    have hL_sq : (16 / δ) ^ 2 ≤ L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge
    have hsqrt_ge : 16 / δ ≤ Real.sqrt L :=
      (Real.le_sqrt (by positivity) hLpos.le).mpr hL_sq
    have hlog_le : Real.log L ≤ 2 * Real.sqrt L := by
      have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
      have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L := by linarith [Real.log_le_sub_one_of_pos hsq_pos]
      rw [Real.log_sqrt hLpos.le] at h1; linarith
    have hrat : Real.log L / L ≤ δ / 8 := by
      have hsq_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
      calc Real.log L / L ≤ (2 * Real.sqrt L) / (Real.sqrt L * Real.sqrt L) := by
            rw [Real.mul_self_sqrt hLpos.le]; exact div_le_div_of_nonneg_right hlog_le hLpos.le
        _ = 2 / Real.sqrt L := by field_simp [hsq_pos.ne']
        _ ≤ δ / 8 := by
            rw [div_le_iff₀ hsq_pos]
            have := (div_le_iff₀ hδ).mp hsqrt_ge
            linarith
    calc (piNat N : ℝ) * (Real.log L / L) ≤ (piNat N : ℝ) * (δ / 8) := mul_le_mul_of_nonneg_left hrat hpi_nn
      _ = (δ / 8) * (piNat N : ℝ) := by ring
  -- Term 3: `2 * max W z / L + 2 * L + 4 * sqrt N ≤ (δ / 8) * piNat N`
  have hT3 : 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) ≤ (δ / 8) * (piNat N : ℝ) := by
    have hsq_eq : Real.sqrt (N : ℝ) = Real.exp (L / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos]; congr 1; ring
    have hW_le : (W : ℝ) ≤ Real.sqrt (N : ℝ) := by
      calc (W : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow _).symm
    have hz_le : (z : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hexp_le : L ^ (63 / 128 : ℝ) ≤ L / 2 := by
        have h1 : L ^ (63 / 128 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have h2 : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.le_sqrt (by norm_num) hLpos.le).mpr (by linarith)
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
        rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h3
        linarith
      calc (z : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
        _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr hexp_le
        _ = Real.sqrt (N : ℝ) := hsq_eq.symm
    have hmax_le : (max W z : ℝ) ≤ Real.sqrt (N : ℝ) := max_le hW_le hz_le
    have hL_le_sq : L ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
      linarith [hsq_eq]
    have hsum8 : 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ) ≤ 10 * Real.sqrt (N : ℝ) := by
      have h1 : 2 * (max W z : ℝ) / L ≤ 2 * Real.sqrt (N : ℝ) := by
        calc 2 * (max W z : ℝ) / L ≤ 2 * (max W z : ℝ) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hL1
          _ = 2 * (max W z : ℝ) := by ring
          _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
      linarith
    have hLsq_ge : L_sq ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL_ge
    have hbeat := hLsq L hLsq_ge
    rw [Real.rpow_one] at hbeat
    have hbeat2 : 160 / δ * L ≤ Real.sqrt (N : ℝ) := by
      rwa [show (1 / 2 : ℝ) * L = L / 2 by ring, ← hsq_eq] at hbeat
    have h10sq : 10 * Real.sqrt (N : ℝ) ≤ (δ / 16) * ((N : ℝ) / L) := by
      have hmul : (160 / δ * L) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hbeat2 (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hNpos.le] at hmul
      have h1 : 160 * Real.sqrt (N : ℝ) ≤ δ * ((N : ℝ) / L) := by
        rw [← mul_div_assoc, le_div_iff₀ hLpos]
        have heq : (160 / δ * L) * Real.sqrt (N : ℝ) * δ = 160 * Real.sqrt (N : ℝ) * L := by
          field_simp [hδ.ne']
        have hmul2 := mul_le_mul_of_nonneg_right hmul hδ.le
        linarith
      linarith
    calc 2 * (max W z : ℝ) / L + 2 * L + 4 * Real.sqrt (N : ℝ)
        ≤ 10 * Real.sqrt (N : ℝ) := hsum8
      _ ≤ (δ / 16) * ((N : ℝ) / L) := h10sq
      _ ≤ (δ / 16) * (2 * (piNat N : ℝ)) := mul_le_mul_of_nonneg_left hpi_lo (by positivity)
      _ = (δ / 8) * (piNat N : ℝ) := by ring
  -- Term 4: Vaughan main term + error
  set S_vm : ℂ := ∑ n ∈ (Finset.Ioo W N).filter (fun n => n.Coprime N ∧ ChowlaCore.isRough z n ∧ typ (N - n)),
    (ArithmeticFunction.vonMangoldt n : ℂ) * z_c ^ ArithmeticFunction.cardFactors (N - n)
  set S_main : ℂ := ∑ u ∈ (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ typ u),
    (S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u
  set S_full : ℂ := ∑ u ∈ (Finset.Icc 1 N).filter (fun u => u.Coprime N ∧ Even (N * u)),
    (S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u
  have hT4a : ‖S_vm - S_main‖ / L ≤ (δ / 8) * (piNat N : ℝ) := by
    have hv := hTII N hN_tii z_c hz_norm
    dsimp only at hv
    have hL192 : 192 / δ ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge
    have hinv : 2 / L ^ 3 ≤ δ / 8 := by
      have hL_le : L ≤ L ^ 3 := by nlinarith [hL1]
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hδ).mp hL192
      nlinarith
    calc ‖S_vm - S_main‖ / L
        ≤ ((N : ℝ) / L ^ 3) / L := div_le_div_of_nonneg_right hv hLpos.le
      _ = (1 / L ^ 3) * ((N : ℝ) / L) := by ring
      _ ≤ (1 / L ^ 3) * (2 * (piNat N : ℝ)) := mul_le_mul_of_nonneg_left hpi_lo (by positivity)
      _ = (2 / L ^ 3) * (piNat N : ℝ) := by ring
      _ ≤ (δ / 8) * (piNat N : ℝ) := mul_le_mul_of_nonneg_right hinv hpi_nn
  have hS_full_bd : ‖S_full‖ ≤ (δ / 16) * (N : ℝ) := by
    rw [show S_full = ((2 * C2 * KcOmegaSD.rho N : ℝ) : ℂ) *
        ∑ u ∈ Finset.Icc 1 N, (KcOmegaSD.rfun (N : ℤ) u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u from
      sum_S0_eq_two_C2_rho_sum_rfun (by omega) z_c]
    have hrho_nn : 0 ≤ KcOmegaSD.rho N := by
      unfold KcOmegaSD.rho
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    have hmt := hMT N hN_mt
    calc (2 * C2) * (KcOmegaSD.rho N * ‖∑ u ∈ Finset.Icc 1 N,
          (KcOmegaSD.rfun (N : ℤ) u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u‖)
        ≤ (2 * C2) * ((δ / (32 * C2)) * (N : ℝ)) := mul_le_mul_of_nonneg_left hmt (by positivity)
      _ = (δ / 16) * (N : ℝ) := by field_simp [hC2_pos.ne']; ring
  have hS_diff_bd : ‖S_full - S_main‖ ≤ (δ / 8) * (N : ℝ) := by
    have hsub : (Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ typ u) ⊆
        (Finset.Icc 1 N).filter (fun u => u.Coprime N ∧ Even (N * u)) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hcop, hEv, _⟩
      rcases Finset.mem_Ioc.mp huI with ⟨h0, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop, hEv⟩
    have hdiff_eq : S_full - S_main =
        ∑ u ∈ ((Finset.Icc 1 N).filter (fun u => u.Coprime N ∧ Even (N * u))) \
          ((Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ typ u)),
          (S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u := by
      dsimp only [S_full, S_main]
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    rw [hdiff_eq]
    have hcov : ((Finset.Icc 1 N).filter (fun u => u.Coprime N ∧ Even (N * u))) \
          ((Finset.Ioc 0 (N - W - 1)).filter (fun u => u.Coprime N ∧ Even (N * u) ∧ typ u)) ⊆
        ((Finset.Icc 1 N).filter (fun u => ¬ typ u)) ∪ Finset.Ioc (N - W - 1) N := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨huA, huNotB⟩
      rcases Finset.mem_filter.mp huA with ⟨huI, hcop, hEv⟩
      rcases Finset.mem_Icc.mp huI with ⟨hu1, huN⟩
      by_cases ht : typ u
      · refine Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨?_, huN⟩)
        by_contra hle
        exact huNotB (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hcop, hEv, ht⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huI, ht⟩)
    have hS0_nn : ∀ u : ℕ, 0 ≤ S0 (N * u) := fun u => by
      unfold S0
      refine mul_nonneg (mul_nonneg (by norm_num) hC2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    have hai := hAI N hN_ai
    dsimp only at hai
    calc ‖∑ u ∈ _, (S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u‖
        ≤ ∑ u ∈ _, ‖(S0 (N * u) : ℂ) * z_c ^ ArithmeticFunction.cardFactors u‖ := norm_sum_le _ _
      _ = ∑ u ∈ _, S0 (N * u) := Finset.sum_congr rfl fun u _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS0_nn u), norm_pow, hz_norm, one_pow, mul_one]
      _ ≤ ∑ u ∈ ((Finset.Icc 1 N).filter (fun u => ¬ typ u)) ∪ Finset.Ioc (N - W - 1) N, S0 (N * u) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun u _ _ => hS0_nn u
      _ ≤ (∑ u ∈ (Finset.Icc 1 N).filter (fun u => ¬ typ u), S0 (N * u)) +
          (∑ u ∈ Finset.Ioc (N - W - 1) N, S0 (N * u)) := by
          have hu := Finset.sum_union_inter (s₁ := (Finset.Icc 1 N).filter (fun u => ¬ typ u))
            (s₂ := Finset.Ioc (N - W - 1) N) (f := fun u => S0 (N * u))
          have hnn : 0 ≤ ∑ u ∈ ((Finset.Icc 1 N).filter (fun u => ¬ typ u)) ∩ Finset.Ioc (N - W - 1) N, S0 (N * u) :=
            Finset.sum_nonneg fun u _ => hS0_nn u
          linarith
      _ ≤ (δ / 16) * (N : ℝ) + (δ / 16) * (N : ℝ) := add_le_add hai.1 hai.2
      _ = (δ / 8) * (N : ℝ) := by ring
  have hT4b : ‖S_main‖ / L ≤ (3 * δ / 8) * (piNat N : ℝ) := by
    have hSm : ‖S_main‖ ≤ (3 * δ / 16) * (N : ℝ) := by
      have heq : S_main = S_full - (S_full - S_main) := by ring
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hS_full_bd, hS_diff_bd])
    calc ‖S_main‖ / L ≤ ((3 * δ / 16) * (N : ℝ)) / L := div_le_div_of_nonneg_right hSm hLpos.le
      _ = (3 * δ / 16) * ((N : ℝ) / L) := by ring
      _ ≤ (3 * δ / 16) * (2 * (piNat N : ℝ)) := mul_le_mul_of_nonneg_left hpi_lo (by positivity)
      _ = (3 * δ / 8) * (piNat N : ℝ) := by ring
  have hSvm : ‖S_vm‖ / L ≤ (δ / 2) * (piNat N : ℝ) := by
    have htri : ‖S_vm‖ ≤ ‖S_vm - S_main‖ + ‖S_main‖ := by
      have heq : S_vm = (S_vm - S_main) + S_main := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hdiv := div_le_div_of_nonneg_right htri hLpos.le
    rw [add_div] at hdiv
    linarith [hT4a, hT4b]
  linarith [hred, hT1, hT2a, hT2b, hT3, hSvm]

/-- Finite Fourier inversion for the residue indicator `1_{u ≡ a (mod m)}`. -/
private lemma modEq_indicator_fourier {m : ℕ} (hm : 2 ≤ m) (a : ℤ) (u : ℕ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    ((if Int.ModEq (m : ℤ) (u : ℤ) a then (1 : ℝ) else 0) : ℂ) =
      (1 / (m : ℂ)) +
        (1 / (m : ℂ)) * ∑ r ∈ (Finset.range m).filter (fun r => 1 ≤ r),
          ζ ^ (-(a * (r : ℤ))) * (ζ ^ r) ^ u := by
  intro ζ
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  let w : ℂ := ζ ^ ((u : ℤ) - a)
  have hw_eq : w = Complex.exp ((((u : ℤ) - a : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) := by
    dsimp only [w, ζ]; rw [← Complex.exp_int_mul]
  have hw_pow : ∀ r : ℕ, w ^ r = ζ ^ (-(a * (r : ℤ))) * (ζ ^ r) ^ u := fun r => by
    have h1 : w ^ r = ζ ^ (((u : ℤ) - a) * (r : ℤ)) := by
      dsimp only [w]; rw [← zpow_natCast, ← zpow_mul]
    have h2 : (((u : ℤ) - a) * (r : ℤ)) = -(a * (r : ℤ)) + (r : ℤ) * (u : ℤ) := by ring
    rw [h1, h2, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast, zpow_natCast]
  have hrange_split :
      ∑ r ∈ Finset.range m, w ^ r =
        1 + ∑ r ∈ (Finset.range m).filter (fun r => 1 ≤ r), ζ ^ (-(a * (r : ℤ))) * (ζ ^ r) ^ u := by
    have hset : Finset.range m = insert 0 ((Finset.range m).filter (fun r => 1 ≤ r)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]; omega
    have h0_not : (0 : ℕ) ∉ (Finset.range m).filter (fun r => 1 ≤ r) := by simp
    conv_lhs => rw [hset]
    rw [Finset.sum_insert h0_not, pow_zero]
    congr 1; exact Finset.sum_congr rfl fun r _ => hw_pow r
  have hsum_val :
      (1 / (m : ℂ)) * ∑ r ∈ Finset.range m, w ^ r =
        ((if Int.ModEq (m : ℤ) (u : ℤ) a then (1 : ℝ) else 0) : ℂ) := by
    by_cases hmod : Int.ModEq (m : ℤ) (u : ℤ) a
    · rw [ite_eq_left hmod]
      have hdvd : (m : ℤ) ∣ (u : ℤ) - a := Int.modEq_iff_dvd.mp hmod.symm
      rcases hdvd with ⟨q, hq⟩
      have hw1 : w = 1 := by
        rw [hw_eq, hq]; push_cast
        have harg : (m : ℂ) * (q : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I q
      simp [hw1, hm_ne]
    · rw [ite_eq_right hmod]
      have hndvd : ¬ (m : ℤ) ∣ (u : ℤ) - a := fun hd => hmod (Int.modEq_iff_dvd.mpr hd).symm
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        rw [hw_eq, Complex.exp_eq_one_iff] at hw1
        rcases hw1 with ⟨q, hq⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero (by norm_num) this) Complex.I_ne_zero
        have h1 : (((u : ℤ) - a : ℤ) : ℂ) = ((q * (m : ℤ) : ℤ) : ℂ) := by
          have hmul := congrArg (· * (m : ℂ)) hq
          have hL : ((((u : ℤ) - a : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) * (m : ℂ) =
              (((u : ℤ) - a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
          have hR : (q : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) =
              ((q * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [hL, hR] at hmul
          exact mul_right_cancel₀ h2piI hmul
        have h2 : (u : ℤ) - a = (m : ℤ) * q := by
          have := Int.cast_injective (α := ℂ) h1; linarith
        exact hndvd ⟨q, h2⟩
      have hwm : w ^ m = 1 := by
        rw [hw_eq, ← Complex.exp_nat_mul]
        have harg : (m : ℂ) * ((((u : ℤ) - a : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) =
            (((u : ℤ) - a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I ((u : ℤ) - a)
      simp [geom_sum_eq hw_ne1 m, hwm]
  rw [← hsum_val, hrange_split, mul_add, mul_one]

/-- Norm and strict real-part bound for nontrivial `m`-th roots of unity `ζ^r` (`1 ≤ r < m`). -/
private lemma root_of_unity_norm_and_re {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    ‖ζ ^ r‖ = 1 ∧ (ζ ^ r).re < 1 ∧ ‖ζ‖ = 1 := by
  intro ζ
  have hζ_eq : ζ = Complex.exp ((((2 * Real.pi / (m : ℝ) : ℝ) : ℂ)) * Complex.I) := by
    dsimp only [ζ]; congr 1; push_cast; ring
  have hζ_norm : ‖ζ‖ = 1 := by rw [hζ_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hζr_eq : ζ ^ r = Complex.exp ((((2 * Real.pi * (r : ℝ) / (m : ℝ) : ℝ) : ℂ)) * Complex.I) := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζr_norm : ‖ζ ^ r‖ = 1 := by rw [hζr_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hζr_re : (ζ ^ r).re < 1 := by
    rw [hζr_eq, Complex.exp_ofReal_mul_I_re]
    set θ : ℝ := 2 * Real.pi * (r : ℝ) / (m : ℝ)
    have hθ_pos : 0 < θ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      positivity
    have hθ_lt : θ < 2 * Real.pi := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrm_r : (r : ℝ) < (m : ℝ) := by exact_mod_cast hrm
      dsimp only [θ]; rw [div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    have hne1 : Real.cos θ ≠ 1 := by
      intro heq
      rw [Real.cos_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt1 : (k : ℝ) < 1 := by nlinarith
      have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
      have hk2 : k < 1 := by exact_mod_cast hk_lt1
      omega
    exact lt_of_le_of_ne (Real.cos_le_one θ) hne1
  exact ⟨hζr_norm, hζr_re, hζ_norm⟩

end

end KcOmegaTargetModmV2.Final

open KcOmegaTargetModmV2.Final KcOmegaTargetMobiusRate.MertensPnt

theorem Conjectures.Goldbach.KcOmegaTargetModmV2 : (by
  classical
  exact
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    let pi : ℕ → ℕ := fun N => ((Finset.range (N+1)).filter Nat.Prime).card
    ∀ m : ℕ, 2 ≤ m → ∀ a : ℤ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(((Finset.range N).filter (fun p => Nat.Prime p ∧ Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (N - p) : ℤ) a)).card : ℝ) - (pi N : ℝ) / (m:ℝ)| ≤ ε * (pi N : ℝ) / (m:ℝ)) := by
  classical
  intro _hH13 C₂ S H piJ piJb pi m hm a ε hε
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  let Rset : Finset ℕ := (Finset.range m).filter (fun r => 1 ≤ r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hper_r : ∀ r ∈ Rset, ∃ N_r : ℕ, ∀ N : ℕ, N_r ≤ N →
      ‖∑ p ∈ (Finset.range N).filter Nat.Prime,
          (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p)‖ ≤
        (ε / (2 * (m : ℝ))) * (piNat N : ℝ) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrm, hr1⟩
    have hprop := root_of_unity_norm_and_re hr1 (Finset.mem_range.mp hrm)
    obtain ⟨N_r, _, hbd⟩ := prime_sum_cpow_cardFactors_o_pi hprop.1 hprop.2.1 (δ := ε / (2 * (m : ℝ))) (by positivity)
    exact ⟨N_r, hbd⟩
  let N_max : ℕ := Rset.sup (fun r => if h : r ∈ Rset then Classical.choose (hper_r r h) else 0)
  obtain ⟨N_pi, _, hPiLo⟩ := piNat_lower_bound
  let N₀ : ℕ := max (max N_max N_pi) (max 100 (⌈(8 / ε) ^ 2⌉₊ + 1))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_max : N_max ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_pi : N_pi ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN100 : 100 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_eps : ⌈(8 / ε) ^ 2⌉₊ + 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hpi_eq : pi N = piNat N := rfl
  -- Part 1: `|(P_lt.card : ℝ) - (pi N : ℝ)| ≤ 1` and `1 ≤ (ε / 2) * pi N`
  set P_lt := (Finset.range N).filter Nat.Prime
  set P_cnt := (Finset.range N).filter (fun p => Nat.Prime p ∧ Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (N - p) : ℤ) a)
  have h1_le_eps_pi : (1 : ℝ) ≤ (ε / 2) * (pi N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hsq_pos]
      rw [Real.log_sqrt hNpos.le] at h1; linarith
    have hsq_ge : 8 / ε ≤ Real.sqrt (N : ℝ) := by
      refine (Real.le_sqrt (by positivity) hNpos.le).mpr ?_
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(8 / ε) ^ 2⌉₊ ≤ N))
    have hpi_ge : Real.sqrt (N : ℝ) / 4 ≤ (pi N : ℝ) := by
      rw [hpi_eq]
      have h1 := hPiLo N hN_pi
      have h2 : Real.sqrt (N : ℝ) / 4 ≤ (N : ℝ) / (2 * Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      exact h2.trans h1
    have hmul : (ε / 2) * (8 / ε / 4) ≤ (ε / 2) * (pi N : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h1eq : (ε / 2) * (8 / ε / 4) = 1 := by field_simp [hε.ne']; ring
    linarith
  have hPlt_diff : |(P_lt.card : ℝ) / (m : ℝ) - (pi N : ℝ) / (m : ℝ)| ≤ (ε / 2) * (pi N : ℝ) / (m : ℝ) := by
    have hcard_diff : |(P_lt.card : ℝ) - (pi N : ℝ)| ≤ 1 := by
      have hrange : Finset.range (N + 1) = insert N (Finset.range N) := Finset.range_add_one
      have hN_not : N ∉ Finset.range N := Finset.notMem_range_self
      have hpi_card : pi N = P_lt.card + (if Nat.Prime N then 1 else 0) := by
        dsimp only [pi, P_lt]
        rw [hrange, Finset.filter_insert]
        by_cases hpr : Nat.Prime N
        · rw [ite_eq_left hpr, ite_eq_left hpr, Finset.card_insert_of_notMem (fun h => hN_not (Finset.mem_filter.mp h).1)]
        · rw [ite_eq_right hpr, ite_eq_right hpr, add_zero]
      rw [hpi_card]; split_ifs <;> push_cast <;> norm_num
    rw [← sub_div, abs_div, abs_of_pos hm_pos]
    exact div_le_div_of_nonneg_right (hcard_diff.trans h1_le_eps_pi) hm_pos.le
  -- Part 2: Fourier inversion on `P_lt`
  have hfourier : ((P_cnt.card : ℝ) : ℂ) - ((P_lt.card : ℝ) : ℂ) / (m : ℂ) =
      (1 / (m : ℂ)) * ∑ r ∈ Rset, ζ ^ (-(a * (r : ℤ))) *
        ∑ p ∈ P_lt, (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p) := by
    have hcnt_sum : ((P_cnt.card : ℝ) : ℂ) =
        ∑ p ∈ P_lt, ((if Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (N - p) : ℤ) a then (1 : ℝ) else 0) : ℂ) := by
      have hfilt : P_lt.filter (fun p => Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (N - p) : ℤ) a) = P_cnt := by
        ext p; simp [P_lt, P_cnt, and_assoc]
      rw [← hfilt, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [hcnt_sum]
    have hexp : (∑ p ∈ P_lt,
        ((if Int.ModEq (m : ℤ) (ArithmeticFunction.cardFactors (N - p) : ℤ) a then (1 : ℝ) else 0) : ℂ)) =
        ∑ p ∈ P_lt, ((1 / (m : ℂ)) + (1 / (m : ℂ)) *
          ∑ r ∈ Rset, ζ ^ (-(a * (r : ℤ))) * (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p)) :=
      Finset.sum_congr rfl fun p _ => modEq_indicator_fourier hm a (ArithmeticFunction.cardFactors (N - p))
    rw [hexp, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : (∑ r ∈ Rset, ∑ p ∈ P_lt, ζ ^ (-(a * (r : ℤ))) * (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p)) =
        ∑ r ∈ Rset, ζ ^ (-(a * (r : ℤ))) * ∑ p ∈ P_lt, (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p) :=
      Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]; push_cast; ring
  have hcnt_diff : |(P_cnt.card : ℝ) - (P_lt.card : ℝ) / (m : ℝ)| ≤ (ε / 2) * (pi N : ℝ) / (m : ℝ) := by
    have hnorm_eq : |(P_cnt.card : ℝ) - (P_lt.card : ℝ) / (m : ℝ)| =
        ‖((P_cnt.card : ℝ) : ℂ) - ((P_lt.card : ℝ) : ℂ) / (m : ℂ)‖ := by
      have h1 : (((P_cnt.card : ℝ) - (P_lt.card : ℝ) / (m : ℝ) : ℝ) : ℂ) =
          ((P_cnt.card : ℝ) : ℂ) - ((P_lt.card : ℝ) : ℂ) / (m : ℂ) := by push_cast; ring
      rw [← h1, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hfourier, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hR_card : (Rset.card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range m)
    have hsum_bd : ‖∑ r ∈ Rset, ζ ^ (-(a * (r : ℤ))) *
          ∑ p ∈ P_lt, (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p)‖ ≤
        (ε / 2) * (pi N : ℝ) := by
      calc ‖∑ r ∈ Rset, ζ ^ (-(a * (r : ℤ))) *
            ∑ p ∈ P_lt, (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p)‖
          ≤ ∑ r ∈ Rset, ‖ζ ^ (-(a * (r : ℤ))) *
              ∑ p ∈ P_lt, (ζ ^ r) ^ ArithmeticFunction.cardFactors (N - p)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Rset, ((ε / (2 * (m : ℝ))) * (piNat N : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp hr with ⟨hrm, hr1⟩
            have hprop := root_of_unity_norm_and_re hr1 (Finset.mem_range.mp hrm)
            rw [norm_mul, norm_zpow, hprop.2.2, one_zpow, one_mul]
            have hNr_le : Classical.choose (hper_r r hr) ≤ N := by
              have hsup : (if h : r ∈ Rset then Classical.choose (hper_r r h) else 0) ≤ N_max :=
                Finset.le_sup (f := fun r => if h : r ∈ Rset then Classical.choose (hper_r r h) else 0) hr
              rw [dite_eq_left hr] at hsup
              exact hsup.trans hN_max
            exact Classical.choose_spec (hper_r r hr) N hNr_le
        _ = (Rset.card : ℝ) * ((ε / (2 * (m : ℝ))) * (pi N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hpi_eq]
        _ ≤ (m : ℝ) * ((ε / (2 * (m : ℝ))) * (pi N : ℝ)) := mul_le_mul_of_nonneg_right hR_card (by positivity)
        _ = (ε / 2) * (pi N : ℝ) := by field_simp [hm_pos.ne']
    calc (1 / (m : ℝ)) * ‖_‖ ≤ (1 / (m : ℝ)) * ((ε / 2) * (pi N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (ε / 2) * (pi N : ℝ) / (m : ℝ) := by ring
  -- Combine Parts 1 & 2
  have htri : |(P_cnt.card : ℝ) - (pi N : ℝ) / (m : ℝ)| ≤
      |(P_cnt.card : ℝ) - (P_lt.card : ℝ) / (m : ℝ)| + |(P_lt.card : ℝ) / (m : ℝ) - (pi N : ℝ) / (m : ℝ)| := by
    have heq : (P_cnt.card : ℝ) - (pi N : ℝ) / (m : ℝ) =
        ((P_cnt.card : ℝ) - (P_lt.card : ℝ) / (m : ℝ)) + ((P_lt.card : ℝ) / (m : ℝ) - (pi N : ℝ) / (m : ℝ)) := by ring
    rw [heq]; exact abs_add_le _ _
  linarith only [htri, hcnt_diff, hPlt_diff,
    show (ε / 2) * (pi N : ℝ) / (m : ℝ) + (ε / 2) * (pi N : ℝ) / (m : ℝ) = ε * (pi N : ℝ) / (m : ℝ) by ring]
