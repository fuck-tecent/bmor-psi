import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.KcOmegaTargetModmV2.MainTermZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharDecompZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeIPrincipalZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.TypeISbotPrincipalZ

/-!
# Quantitative Type I and Type II Bottom-Strip Asymptotics for `z_c^{Ω(u)}`

Fixes `ε = 1 / 8`, `z = ⌊exp((log N)^(63/128))⌋₊`, `W = ⌊N^(1/40)⌋₊`, and combines
`CharDecompZ.rough_prog_char_decomp`, `PrincipalRoughBounds.z_rough_moebius_totient_bounds`,
`TypeIPrincipalZ`, `TypeISbotPrincipalZ`, and `MainTermZ.rho_le_log_log_pow` to prove:
1. `typeI_T1_J_asymp`: Vaughan `T₁(F_J)` equals `∑_{u ≤ N-W-1, u ⊥ N, Even (N*u)} S0(N*u) F_J(u) + O(N / L^A)`
2. `typeI_T2_J_bound`: Vaughan `T₂(F_J) = O(N / L^A)`
3. `typeII_Sbot_J_bound`: each Type II bottom-strip geometric block is `O(N / L^A)`.
-/

namespace KcOmegaTargetModmV2.TypeICharZ

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.MainTermZ
open KcOmegaTargetModmV2.PrincipalMuPhi
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.CharDecompZ
open KcOmegaTargetModmV2.TypeIPrincipalZ
open KcOmegaTargetModmV2.TypeISbotPrincipalZ
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section

/-- Roughness cutoff `z(N) = ⌊exp((log N)^(63/128))⌋₊` corresponding to `ε = 1 / 8`. -/
def z_val (N : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (N : ℝ)) ^ (63 / 128 : ℝ))⌋₊

/-- Vaughan cutoff `W(N) = ⌊N^(1/40)⌋₊`. -/
def W_val (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 40 : ℝ)⌋₊

/-- Number of dyadic prime pools at `ε = 1 / 8`. -/
def B_val (N : ℕ) : ℕ :=
  ChowlaPoolTypeI.poolB (1 / 8 : ℝ) N

/-- Pattern-filtered complex weight `F_J(u) = 1_{hit J, avoid Avoid}(u) * z_c^{Ω(u)}`. -/
def F_J_val (N : ℕ) (J Avoid : Finset ℕ) (z_c : ℂ) (u : ℕ) : ℂ :=
  if (∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u) ∧
     (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)
  then z_c ^ ArithmeticFunction.cardFactors u else 0

lemma norm_F_J_val_le_one {N : ℕ} {J Avoid : Finset ℕ} {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) (u : ℕ) :
    ‖F_J_val N J Avoid z_c u‖ ≤ 1 := by
  unfold F_J_val
  split_ifs
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z_c) hz
  · simp

/-- `F_J_val` coincides with the `Pool`-based expression expected by `CharDecompZ`. -/
lemma F_J_val_eq_pool (N : ℕ) (J Avoid : Finset ℕ) (z_c : ℂ) (u : ℕ) :
    F_J_val N J Avoid z_c u =
      if (∀ j ∈ J, ∃ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, p ∣ u) ∧
         (∀ j ∈ Avoid, ∀ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, ¬ p ∣ u)
      then z_c ^ ArithmeticFunction.cardFactors u else 0 := by
  unfold F_J_val
  have hiff :
      ((∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u) ∧
       (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)) ↔
      ((∀ j ∈ J, ∃ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, p ∣ u) ∧
       (∀ j ∈ Avoid, ∀ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, ¬ p ∣ u)) := by
    simp only [ChowlaPoolTypeI.hitH_iff_exists_poolH, not_exists, not_and]
  by_cases h : (∀ j ∈ J, ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u) ∧
      (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH (1 / 8 : ℝ) N j u)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- `ChowlaCore.isRough z c` is definitionally identical to `isRoughZ z c`. -/
lemma isRough_eq_isRoughZ (z c : ℕ) : ChowlaCore.isRough z c ↔ isRoughZ z c := Iff.rfl

/-- Every prime pool `poolH (1/8) N j` (`j < B_val N`) is contained in `P1_odd (z_val N) N`. -/
lemma poolH_subset_P1_odd {N : ℕ} (hN : 16 ≤ N) (hL4 : 4 ≤ (Real.log (N : ℝ)) ^ (1 / 64 : ℝ))
    (hL1 : 1 ≤ Real.log (N : ℝ)) {j : ℕ} (hj : j < B_val N) :
    ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j ⊆ P1_odd (z_val N) N := by
  intro p hp
  have hmb := ChowlaPoolTypeI.poolH_mem_bounds (ε := 1 / 8) (by norm_num) (by norm_num) hN hj hp
  have hgt2 : 2 < p := by
    have h1 : (2 : ℝ) < Real.exp 4 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact h2.trans_le (Real.exp_le_exp.mpr (by norm_num))
    have h2 : (2 : ℝ) < (p : ℝ) := h1.trans_le ((Real.exp_le_exp.mpr (by
      simpa only [show (1 / 8 : ℝ) / 8 = 1 / 64 by norm_num] using hL4)).trans hmb.2.2.1.le)
    exact_mod_cast h2
  have hp_le_z : p ≤ z_val N := by
    unfold z_val
    refine Nat.le_floor ?_
    have hexp : (Real.log (N : ℝ)) ^ (1 / 2 - (1 / 8 : ℝ) / 8) ≤
        (Real.log (N : ℝ)) ^ (63 / 128 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact hmb.2.2.2.trans (Real.exp_le_exp.mpr hexp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmb.1.one_le, hp_le_z⟩, hmb.1, hgt2, hmb.2.1⟩

/-- Cardinality of `powersetCard m U` is at most `(#U)^m`, and of `{t ⊆ U | #t ≤ m}` is at most
`(m + 1) * (#U + 1)^m`. -/
lemma card_powerset_le_bound {α : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) :
    ((U.powersetCard m).card : ℝ) ≤ (U.card : ℝ) ^ m ∧
    ((U.powerset.filter (fun t => t.card ≤ m)).card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((U.card + 1 : ℕ) : ℝ) ^ m := by
  constructor
  · rw [Finset.card_powersetCard]; exact_mod_cast Nat.choose_le_pow U.card m
  · have hsub : U.powerset.filter (fun t => t.card ≤ m) ⊆
        (Finset.range (m + 1)).biUnion (fun k => U.powersetCard k) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htU, htc⟩
      exact Finset.mem_biUnion.mpr ⟨t.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp htU, rfl⟩⟩
    have hcard : (U.powerset.filter (fun t => t.card ≤ m)).card ≤
        ∑ k ∈ Finset.range (m + 1), (U.powersetCard k).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hnat : (U.powerset.filter (fun t => t.card ≤ m)).card ≤ (m + 1) * (U.card + 1) ^ m := by
      calc _ ≤ ∑ k ∈ Finset.range (m + 1), (U.card + 1) ^ m := hcard.trans (Finset.sum_le_sum fun k hk => by
            rw [Finset.card_powersetCard]
            calc U.card.choose k ≤ U.card ^ k := Nat.choose_le_pow U.card k
              _ ≤ (U.card + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
              _ ≤ (U.card + 1) ^ m := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ = (m + 1) * (U.card + 1) ^ m := by simp
    exact_mod_cast hnat

/-- Exact algebraic split of a single Type II bottom-strip geometric block into its `log u` part
and its `∑_{r ∣ u, r ≤ W} Λ(r)` part. -/
lemma sbot_block_split_eq {N z W uT lo hi : ℕ} (hW1 : 1 ≤ W) (hlo : W ≤ lo) (huThi : uT * hi < N)
    (F : ℕ → ℂ) :
    let M_set := (Finset.Ioc W uT).filter (fun m => m.Coprime N ∧ isRoughZ z m)
    let R_set := (Finset.Icc 1 W).filter (fun r => r.Coprime N ∧ isRoughZ z r)
    (∑ m ∈ Finset.Ioc W uT, ∑ u ∈ Finset.Ioc lo hi,
        ((if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0 : ℝ) : ℂ) *
        ((if u.Coprime N ∧ ChowlaCore.isRough z u then
            ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0 : ℝ) : ℂ) *
        F (N - m * u)) =
      (∑ m ∈ M_set, (μ m : ℂ) *
          ∑ u ∈ (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u),
            ((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F (N - m * u)) -
      (∑ m ∈ M_set, ∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
            F (N - (m * r) * c)) := by
  intro M_set R_set
  set U_set := (Finset.Ioc lo hi).filter (fun u => u.Coprime N ∧ isRoughZ z u)
  have h1 : (∑ m ∈ Finset.Ioc W uT, ∑ u ∈ Finset.Ioc lo hi,
        ((if m.Coprime N ∧ ChowlaCore.isRough z m then (μ m : ℝ) else 0 : ℝ) : ℂ) *
        ((if u.Coprime N ∧ ChowlaCore.isRough z u then
            ∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r else 0 : ℝ) : ℂ) *
        F (N - m * u)) =
      ∑ m ∈ M_set, ∑ u ∈ U_set,
        (μ m : ℂ) * ((∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        F (N - m * u) := by
    rw [Finset.sum_filter (s := Finset.Ioc W uT)]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m.Coprime N ∧ isRoughZ z m
    · rw [ite_eq_left hm, Finset.sum_filter (s := Finset.Ioc lo hi)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hm' : m.Coprime N ∧ ChowlaCore.isRough z m := hm
      by_cases hu : u.Coprime N ∧ isRoughZ z u
      · have hu' : u.Coprime N ∧ ChowlaCore.isRough z u := hu
        rw [ite_eq_left hm', ite_eq_left hu', ite_eq_left hu]; push_cast; ring
      · have hu' : ¬ (u.Coprime N ∧ ChowlaCore.isRough z u) := hu
        rw [ite_eq_left hm', ite_eq_right hu', ite_eq_right hu]; simp
    · have hm' : ¬ (m.Coprime N ∧ ChowlaCore.isRough z m) := hm
      rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun u _ => by rw [ite_eq_right hm']; simp
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
  have hm_pos : 1 ≤ m := by omega
  have hpoint : ∀ u ∈ U_set,
      (μ m : ℂ) * ((∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        F (N - m * u) =
      (μ m : ℂ) * (((Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * F (N - m * u)) -
      (μ m : ℂ) * ((∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        F (N - m * u) := by
    intro u hu
    have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
    have hu_pos : 1 ≤ u := by omega
    have hmu_lt : m * u < N := lt_of_le_of_lt (Nat.mul_le_mul hmI.2 huI.2) huThi
    have hsub : N - (N - m * u) = m * u := Nat.sub_sub_self hmu_lt.le
    have hlog_eq : Real.log ((N - (N - m * u) : ℕ) : ℝ) - Real.log (m : ℝ) = Real.log (u : ℝ) := by
      rw [hsub, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
      ring
    have hvm : (∑ r ∈ u.divisors.filter (fun r => W < r), ArithmeticFunction.vonMangoldt r) =
        Real.log (u : ℝ) - ∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r := by
      have hsp := Finset.sum_filter_add_sum_filter_not u.divisors (fun r => r ≤ W) ArithmeticFunction.vonMangoldt
      rw [ArithmeticFunction.vonMangoldt_sum] at hsp
      have heq : u.divisors.filter (fun r => ¬ r ≤ W) = u.divisors.filter (fun r => W < r) := by
        ext r; simp only [Finset.mem_filter, not_le]
      rw [heq] at hsp; linarith
    rw [hlog_eq, hvm]; push_cast; ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  -- Re-index `∑ u ∈ U_set, ∑ r ∈ u.divisors.filter (r ≤ W), ...` as `∑ r ∈ R_set, ∑ c ∈ ...`
  have hL_rew : (∑ u ∈ U_set, (μ m : ℂ) *
        ((∑ r ∈ u.divisors.filter (fun r => r ≤ W), ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) * F (N - m * u)) =
      ∑ x ∈ U_set.sigma (fun u => u.divisors.filter (fun r => r ≤ W)),
        (((μ m : ℝ) * ArithmeticFunction.vonMangoldt x.2 : ℝ) : ℂ) * F (N - m * x.1) := by
    trans ∑ u ∈ U_set, ∑ r ∈ u.divisors.filter (fun r => r ≤ W),
        (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) * F (N - m * u)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    · exact Finset.sum_sigma' U_set (fun u => u.divisors.filter (fun r => r ≤ W))
        (fun u r => (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) * F (N - m * u))
  have hR_rew : (∑ r ∈ R_set, (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          F (N - (m * r) * c)) =
      ∑ y ∈ R_set.sigma (fun r => (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c)),
        (((μ m : ℝ) * ArithmeticFunction.vonMangoldt y.1 : ℝ) : ℂ) * F (N - (m * y.1) * y.2) := by
    trans ∑ r ∈ R_set, ∑ c ∈ (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c),
        (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) * F (N - (m * r) * c)
    · exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    · exact Finset.sum_sigma' R_set
        (fun r => (Finset.Ioc (lo / r) (hi / r)).filter (fun c => c.Coprime N ∧ isRoughZ z c))
        (fun r c => (((μ m : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) * F (N - (m * r) * c))
  rw [hL_rew, hR_rew]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hxU, hxr⟩
    rcases Finset.mem_filter.mp hxU with ⟨huI, huN, hu_r⟩
    rcases Finset.mem_Ioc.mp huI with ⟨hlou, huhi⟩
    rcases Finset.mem_filter.mp hxr with ⟨hr_div, hrW⟩
    have hr_dvd : x.2 ∣ x.1 := (Nat.mem_divisors.mp hr_div).1
    have hr_pos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hr_dvd (by omega)
    have hc_pos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_pos
    have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hr_dvd
    have hcop_rc := Nat.coprime_mul_iff_left.mp (hmul.symm ▸ huN)
    have hr_rough : isRoughZ z x.2 := ⟨hr_pos, fun p hp => hu_r.2 p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hr_dvd, by omega⟩)⟩
    have hc_rough : isRoughZ z (x.1 / x.2) := ⟨hc_pos, fun p hp => hu_r.2 p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd hr_dvd), by omega⟩)⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hrW⟩, hcop_rc.1, hr_rough⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hcop_rc.2, hc_rough⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hr_pos).mpr (by rw [mul_comm, hmul]; exact hlou)
    · exact (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm, hmul]; exact huhi)
  · intro x₁ hx₁ x₂ hx₂ heq
    have h1 : x₁.2 ∣ x₁.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).1
    have h2 : x₂.2 ∣ x₂.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).1
    rcases x₁ with ⟨u₁, r₁⟩; rcases x₂ with ⟨u₂, r₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hc⟩
    have e1 := Nat.mul_div_cancel' h1
    have e2 := Nat.mul_div_cancel' h2
    dsimp only at e1 e2 hc
    have hu : u₁ = u₂ := e1.symm.trans (hc ▸ e2)
    subst hu; rfl
  · intro y hy
    rcases Finset.mem_sigma.mp hy with ⟨hyr, hyc⟩
    rcases Finset.mem_filter.mp hyr with ⟨hrI, hrN, hr_r⟩
    rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrW⟩
    rcases Finset.mem_filter.mp hyc with ⟨hcI, hcN, hc_r⟩
    rcases Finset.mem_Ioc.mp hcI with ⟨hlo_c, hc_hi⟩
    have hlo_lt : lo < y.1 * y.2 := by have := (Nat.div_lt_iff_lt_mul hr1).mp hlo_c; rw [mul_comm] at this; exact this
    have hhi_le : y.1 * y.2 ≤ hi := by have := (Nat.le_div_iff_mul_le hr1).mp hc_hi; rw [mul_comm] at this; exact this
    have hrough : isRoughZ z (y.1 * y.2) := by
      refine ⟨Nat.mul_pos hr1 hc_r.1, fun p hp => ?_⟩
      rw [Nat.primeFactors_mul (by omega) (by have := hc_r.1; omega)] at hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact hr_r.2 p hp1
      · exact hc_r.2 p hp2
    refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo_lt, hhi_le⟩, hrN.mul_left hcN, hrough⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hr1 hc_r.1).ne'⟩, hrW⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left y.2 hr1]
  · intro x hx
    have h1 : x.2 ∣ x.1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).1).1
    dsimp only
    rw [mul_assoc, Nat.mul_div_cancel' h1]

/-- Elementary helper: `1 / 2 < Real.log 2`. -/
private lemma log_two_gt_half_local : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

/-- Bonferroni truncation rank for `TypeICharZ` at target log-power `A_tot`. -/
def R_val (A_tot : ℝ) (N : ℕ) : ℕ :=
  ⌈4 * (A_tot + 30) * Real.log (Real.log (N : ℝ))⌉₊ + 1

/-- Helper isolating the `z_rough_moebius_totient_bounds` decay step from `exists_rough_params_threshold`. -/
private lemma rough_moebius_totient_small_of_params
    {A_tot C_rb : ℝ} (_hA : 10 ≤ A_tot) (hCrb : 0 < C_rb)
    {N z W X M : ℕ} (hN100 : 100 ≤ N)
    (hL10000 : 10000 ≤ Real.log (N : ℝ))
    (hL_65_ge : 1000 ≤ (Real.log (N : ℝ)) ^ (65 / 128 : ℝ))
    (hL_1_64 : 3200 ≤ (Real.log (N : ℝ)) ^ (1 / 64 : ℝ))
    (hz8 : 8 ≤ z) (hz_le_exp : (z : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (63 / 128 : ℝ)))
    (hW16 : 16 ≤ W) (h2W2N : 2 * W * W ≤ N)
    (hW_ge_half : Real.exp (Real.log (N : ℝ) / 40) / 2 ≤ (W : ℝ))
    (h1_bd : (32 * C_rb + 1024) * (Real.log (N : ℝ)) ^ (A_tot + 35) ≤ Real.exp ((1 / 2000 : ℝ) * Real.log (N : ℝ)))
    (h2_bd : (8 * C_rb + 16) * (Real.log (N : ℝ)) ^ (A_tot + 35) ≤ Real.exp ((1 / 400 : ℝ) * (Real.log (N : ℝ)) ^ (65 / 128 : ℝ)))
    (hWX : W ≤ X) (hX2W : X ≤ 2 * W) (hM2 : 2 ≤ M) (_hMeven : Even M) (hMN3 : M ≤ N * N * N)
    (hRB : let T : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let A1 : ℝ := (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 3
      let A2 : ℝ := (z : ℝ) ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
      |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ C_rb * (A1 + A2) ∧
      |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
        C_rb * (1 + S0 M) * (A1 + A2)) :
    |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
        (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ (Real.log (N : ℝ)) ^ (-(A_tot + 30)) ∧
    |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
        -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
      (1 + S0 M) * (Real.log (N : ℝ)) ^ (-(A_tot + 30)) := by
  set L : ℝ := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq_exp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  dsimp only at hRB
  set T := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set A1 := (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 3
  set A2 := (z : ℝ) ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
  have hX_le_N : X ≤ N := hX2W.trans (by nlinarith only [hW16, h2W2N])
  have hlogX_le : 1 + Real.log (X : ℝ) ≤ 2 * L := by
    have h1 : Real.log (X : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hX_le_N)
    linarith
  have hlogX_nn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) : (1 : ℝ) ≤ (X : ℝ)); linarith
  have hCrb_A1 : C_rb * A1 ≤ L ^ (-(A_tot + 30)) / 2 := by
    have hz_exp_sm : (z : ℝ) ≤ Real.exp (L / 1000) := by
      refine hz_le_exp.trans (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_left hL_65_ge (Real.rpow_nonneg hLpos.le (63 / 128 : ℝ))
      rw [← Real.rpow_add hLpos, show (63 / 128 : ℝ) + 65 / 128 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have hM_rpow : (M : ℝ) ^ (1 / 10000 : ℝ) ≤ Real.exp (3 / 10000 * L) := by
      have hM_le : (M : ℝ) ≤ Real.exp (3 * L) := by
        have h1 : (M : ℝ) ≤ (N : ℝ) ^ 3 := by rw [pow_three, ← mul_assoc]; exact_mod_cast hMN3
        rw [hN_eq_exp, ← Real.exp_nat_mul] at h1; simpa using h1
      calc (M : ℝ) ^ (1 / 10000 : ℝ) ≤ (Real.exp (3 * L)) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
        _ = Real.exp (3 / 10000 * L) := by rw [← Real.exp_mul]; congr 1; ring
    have hX_rpow : (X : ℝ) ^ (-(1 / 12 : ℝ)) ≤ 2 * Real.exp (-(L / 480)) := by
      have hX_ge : Real.exp (L / 40) / 2 ≤ (X : ℝ) := hW_ge_half.trans (by exact_mod_cast hWX)
      have hpos_e : 0 < Real.exp (L / 40) / 2 := by positivity
      rw [Real.rpow_neg (Nat.cast_nonneg X), ← one_div]
      calc 1 / (X : ℝ) ^ (1 / 12 : ℝ) ≤ 1 / (Real.exp (L / 40) / 2) ^ (1 / 12 : ℝ) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos_e _)
              (Real.rpow_le_rpow hpos_e.le hX_ge (by norm_num))
        _ = (2 : ℝ) ^ (1 / 12 : ℝ) * Real.exp (-(L / 480)) := by
            rw [Real.div_rpow (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul, one_div_div,
              div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
        _ ≤ 2 * Real.exp (-(L / 480)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
    have hlog3 : (1 + Real.log (X : ℝ)) ^ 3 ≤ 8 * L ^ (3 : ℝ) := by
      calc (1 + Real.log (X : ℝ)) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogX_nn hlogX_le 3
        _ = 8 * L ^ (3 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num
    have hA1_le : C_rb * A1 ≤ (16 * C_rb) * L ^ (3 : ℝ) * Real.exp (-((1 / 2000 : ℝ) * L)) := by
      have hmul1 : (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 12 : ℝ)) ≤
          2 * Real.exp (-((1 / 2000 : ℝ) * L)) := by
        calc _ ≤ Real.exp (L / 1000) * Real.exp (3 / 10000 * L) * (2 * Real.exp (-(L / 480))) :=
              mul_le_mul (mul_le_mul hz_exp_sm hM_rpow (by positivity) (Real.exp_nonneg _)) hX_rpow
                (by positivity) (by positivity)
          _ = 2 * Real.exp ((1 / 1000 + 3 / 10000 - 1 / 480) * L) := by
              have h1 := Real.exp_add (L / 1000) (3 / 10000 * L)
              have h2 := Real.exp_add (L / 1000 + 3 / 10000 * L) (-(L / 480))
              rw [← h1, show Real.exp (L / 1000 + 3 / 10000 * L) * (2 * Real.exp (-(L / 480))) =
                2 * (Real.exp (L / 1000 + 3 / 10000 * L) * Real.exp (-(L / 480))) by ring, ← h2]
              congr 2; ring
          _ ≤ 2 * Real.exp (-((1 / 2000 : ℝ) * L)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      dsimp only [A1]
      calc C_rb * ((z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (X : ℝ)) ^ 3)
          ≤ C_rb * ((2 * Real.exp (-((1 / 2000 : ℝ) * L))) * (8 * L ^ (3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmul1 hlog3 (by positivity) (by positivity)) hCrb.le
        _ = (16 * C_rb) * L ^ (3 : ℝ) * Real.exp (-((1 / 2000 : ℝ) * L)) := by ring
    refine hA1_le.trans ?_
    rw [Real.rpow_neg hLpos.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (3 : ℝ) * L ^ (A_tot + 30) = L ^ (A_tot + 33) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h32 : (32 * C_rb) * L ^ (A_tot + 33) ≤ Real.exp ((1 / 2000 : ℝ) * L) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 33 ≤ A_tot + 35 by linarith)
      have h2 : (32 * C_rb) * L ^ (A_tot + 33) ≤ (32 * C_rb + 1024) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact h2.trans h1_bd
    calc (16 * C_rb) * L ^ (3 : ℝ) * Real.exp (-((1 / 2000 : ℝ) * L)) * (L ^ (A_tot + 30) * 2)
        = ((32 * C_rb) * L ^ (A_tot + 33)) * Real.exp (-((1 / 2000 : ℝ) * L)) := by rw [← hpow]; ring
      _ ≤ Real.exp ((1 / 2000 : ℝ) * L) * Real.exp (-((1 / 2000 : ℝ) * L)) :=
          mul_le_mul_of_nonneg_right h32 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hCrb_A2 : C_rb * A2 ≤ L ^ (-(A_tot + 30)) / 2 := by
    have hT_ge : Real.exp (L / 200) ≤ (T : ℝ) := by
      have hX_ge : Real.exp (L / 40) / 2 ≤ (X : ℝ) := hW_ge_half.trans (by exact_mod_cast hWX)
      have hX14 : Real.exp (L / 160) / 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (Real.exp (L / 40) / 2) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hX_ge (by norm_num)
        rw [Real.div_rpow (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul] at h1
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
        have h3 : Real.exp (L / 160) / 2 ≤ Real.exp (L / 40 * (1 / 4)) / (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show L / 40 * (1 / 4) = L / 160 by ring]
          exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) h2
        exact h3.trans h1
      have hfl : (X : ℝ) ^ (1 / 4 : ℝ) - 1 < (T : ℝ) := by
        dsimp only [T]; linarith [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))]
      have h4e : 4 * Real.exp (L / 200) ≤ Real.exp (L / 160) := by
        have h4 : (4 : ℝ) ≤ Real.exp (L / 800) := by
          have h1 : (2.71 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
          rw [← Real.exp_nat_mul] at h1; norm_num at h1
          exact (by linarith : (4 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr (by linarith))
        calc 4 * Real.exp (L / 200) ≤ Real.exp (L / 800) * Real.exp (L / 200) :=
              mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
          _ = Real.exp (L / 160) := by rw [← Real.exp_add]; congr 1; ring
      have h1_le : (1 : ℝ) ≤ Real.exp (L / 200) := Real.one_le_exp (by linarith)
      linarith
    have hlogT : L / 200 ≤ Real.log (T : ℝ) := by
      calc L / 200 = Real.log (Real.exp (L / 200)) := (Real.log_exp _).symm
        _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos _) hT_ge
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlogz_le : Real.log (z : ℝ) ≤ L ^ (63 / 128 : ℝ) := by
      calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (63 / 128 : ℝ))) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hz_le_exp
        _ = L ^ (63 / 128 : ℝ) := Real.log_exp _
    have hT_rpow : (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) ≤ Real.exp (-((1 / 200 : ℝ) * L ^ (65 / 128 : ℝ))) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hT_ge
      rw [Real.rpow_def_of_pos hT_pos]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (1 / 200 : ℝ) * L ^ (65 / 128 : ℝ) ≤ Real.log (T : ℝ) / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc (1 / 200 : ℝ) * L ^ (65 / 128 : ℝ) * Real.log (z : ℝ)
            ≤ (1 / 200 : ℝ) * L ^ (65 / 128 : ℝ) * L ^ (63 / 128 : ℝ) :=
              mul_le_mul_of_nonneg_left hlogz_le (by positivity)
          _ = (1 / 200 : ℝ) * (L ^ (65 / 128 : ℝ) * L ^ (63 / 128 : ℝ)) := by ring
          _ = L / 200 := by
              rw [← Real.rpow_add hLpos, show (65 / 128 : ℝ) + 63 / 128 = 1 by norm_num, Real.rpow_one]; ring
          _ ≤ Real.log (T : ℝ) := hlogT
      have heq : Real.log (T : ℝ) * -(1 / Real.log (z : ℝ)) = -(Real.log (T : ℝ) / Real.log (z : ℝ)) := by ring
      rw [heq]; linarith
    have hz8_T : (z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) ≤
        Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ))) := by
      have hz8_le : (z : ℝ) ^ 8 ≤ Real.exp (8 * L ^ (63 / 128 : ℝ)) := by
        calc (z : ℝ) ^ 8 ≤ (Real.exp (L ^ (63 / 128 : ℝ))) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le_exp 8
          _ = Real.exp (8 * L ^ (63 / 128 : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      have hgap : 8 * L ^ (63 / 128 : ℝ) ≤ (1 / 400 : ℝ) * L ^ (65 / 128 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hL_1_64 (Real.rpow_nonneg hLpos.le (63 / 128 : ℝ))
        rw [← Real.rpow_add hLpos, show (63 / 128 : ℝ) + 1 / 64 = 65 / 128 by norm_num] at hmul
        linarith
      calc (z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
          ≤ Real.exp (8 * L ^ (63 / 128 : ℝ)) * Real.exp (-((1 / 200 : ℝ) * L ^ (65 / 128 : ℝ))) :=
            mul_le_mul hz8_le hT_rpow (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (8 * L ^ (63 / 128 : ℝ) - (1 / 200 : ℝ) * L ^ (65 / 128 : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hlog2 : (1 + Real.log (X : ℝ)) ^ 2 ≤ 4 * L ^ (2 : ℝ) := by
      calc (1 + Real.log (X : ℝ)) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlogX_nn hlogX_le 2
        _ = 4 * L ^ (2 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num
    have hA2_le : C_rb * A2 ≤ (4 * C_rb) * L ^ (2 : ℝ) * Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ))) := by
      dsimp only [A2]
      calc C_rb * ((z : ℝ) ^ 8 * (1 + Real.log (X : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))))
          = C_rb * ((1 + Real.log (X : ℝ)) ^ 2 * ((z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))))) := by ring
        _ ≤ C_rb * ((4 * L ^ (2 : ℝ)) * Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hlog2 hz8_T (by positivity) (by positivity)) hCrb.le
        _ = _ := by ring
    refine hA2_le.trans ?_
    rw [Real.rpow_neg hLpos.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (2 : ℝ) * L ^ (A_tot + 30) = L ^ (A_tot + 32) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h8 : (8 * C_rb) * L ^ (A_tot + 32) ≤ Real.exp ((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ)) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 32 ≤ A_tot + 35 by linarith)
      have h2 : (8 * C_rb) * L ^ (A_tot + 32) ≤ (8 * C_rb + 16) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact h2.trans h2_bd
    calc (4 * C_rb) * L ^ (2 : ℝ) * Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ))) * (L ^ (A_tot + 30) * 2)
        = ((8 * C_rb) * L ^ (A_tot + 32)) * Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ))) := by rw [← hpow]; ring
      _ ≤ Real.exp ((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ)) * Real.exp (-((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ))) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hCrb_tot : C_rb * (A1 + A2) ≤ L ^ (-(A_tot + 30)) := by linarith
  refine ⟨hRB.1.trans hCrb_tot, hRB.2.trans ?_⟩
  have hS0_nn : 0 ≤ S0 M := by
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) PrincipalMuPhiRough.C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  calc C_rb * (1 + S0 M) * (A1 + A2) = (1 + S0 M) * (C_rb * (A1 + A2)) := by ring
    _ ≤ (1 + S0 M) * L ^ (-(A_tot + 30)) := mul_le_mul_of_nonneg_left hCrb_tot (by linarith)

/-- Uniform analytic estimates for `z = z_val N`, `W = W_val N`, `R = R_val A_tot N`,
`S_P1`, `E_bonf`, `S0 M`, and `z_rough_moebius_totient_bounds`. -/
lemma exists_rough_params_threshold (hGRH : Goldbach.GRH) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let z : ℕ := z_val N
      let W : ℕ := W_val N
      let R : ℕ := R_val A_tot N
      let S_P1 : ℝ := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
      10000 ≤ L ∧ 4 ≤ L ^ (1 / 64 : ℝ) ∧
      8 ≤ z ∧ 16 ≤ W ∧ 2 * W * W ≤ N ∧ 2 * L ≤ (z : ℝ) ∧
      S_P1 ≤ 3 * Real.log L ∧
      Real.exp (2 * S_P1) ≤ L ^ (6 : ℝ) ∧
      Real.exp (3 * S_P1) ≤ L ^ (9 : ℝ) ∧
      Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) ≤ L ^ (-(A_tot + 30)) ∧
      (1 : ℝ) / (z : ℝ) ≤ L ^ (-(A_tot + 30)) ∧
      (∀ M : ℕ, 1 ≤ M → M ≤ N * N → S0 M ≤ L) ∧
      (∀ X M : ℕ, W ≤ X → X ≤ 2 * W → 2 ≤ M → Even M → M ≤ N * N * N →
        |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
            (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ L ^ (-(A_tot + 30)) ∧
        |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
            -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
          (1 + S0 M) * L ^ (-(A_tot + 30))) ∧
      6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) ∧
      2 * (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
  have hGRH_q : GoldbachQuasiRh.q7f (1 / 2 : ℝ) :=
    fun Q _ χ s _ hp hl hz => (hGRH Q χ s hp hl hz).le
  obtain ⟨C_m, hCm4, hMert⟩ := ChowlaPoolTypeI.mertens_sum_le hGRH_q
  obtain ⟨C_rho, hCrho, hRho⟩ := rho_le_log_log_pow
  obtain ⟨C_rb, hCrb, hRoughB⟩ := z_rough_moebius_totient_bounds hGRH_q
  have hC2_pos : 0 < C2 := PrincipalMuPhiRough.C2_pos
  obtain ⟨L_1, _, hL1_bd⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 32 * C_rb + 1024) (α := A_tot + 35) (c := 1 / 2000) (β := 1)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_2, _, hL2_bd⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 8 * C_rb + 16) (α := A_tot + 35) (c := 1 / 400) (β := 65 / 128)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_3, _, hL3_bd⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 4 * (1 + C2) * C_rho + 16) (α := 9) (c := 1) (β := 1)
    (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_4, _, hL4_bd⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 4) (α := A_tot + 32) (c := 1) (β := 63 / 128)
    (by positivity) (by norm_num) (by norm_num)
  let L_a : ℝ := max (max 10000 (Real.exp C_m)) (max (Real.exp L_3) (Real.exp 4))
  let L_b : ℝ := max (max L_1 L_2) (max L_4 ((3200 : ℝ) ^ (64 : ℝ)))
  let L₀ : ℝ := max L_a L_b
  let N₀ : ℕ := max 100 (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  intro L z W R S_P1
  have hN100 : 100 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq_exp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_max_right 100 _).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hL10000 : 10000 ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hL_1_64 : 3200 ≤ L ^ (1 / 64 : ℝ) := by
    have h1 : (3200 : ℝ) ^ (64 : ℝ) ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 64 by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hL4_64 : 4 ≤ L ^ (1 / 64 : ℝ) := by linarith
  have hL_63_ge : 4 ≤ L ^ (63 / 128 : ℝ) :=
    hL4_64.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hL_65_ge : 1000 ≤ L ^ (65 / 128 : ℝ) := by
    have h1 : (3200 : ℝ) ≤ L ^ (1 / 64 : ℝ) := hL_1_64
    exact (by linarith : (1000 : ℝ) ≤ 3200).trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
  -- Bounds on `z = z_val N`
  have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
  have hz_ge_half : Real.exp (L ^ (63 / 128 : ℝ)) / 2 ≤ (z : ℝ) := by
    have hfl : Real.exp (L ^ (63 / 128 : ℝ)) - 1 < (z : ℝ) := by
      dsimp only [z, z_val]; linarith [Nat.lt_floor_add_one (Real.exp (L ^ (63 / 128 : ℝ)))]
    have h20 : (20 : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (20 : ℝ) ≤ Real.exp 4 := by
        have h3 : (2.71 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
        rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
      exact h2.trans (Real.exp_le_exp.mpr hL_63_ge)
    linarith
  have hz8 : 8 ≤ z := by
    have h20 : (20 : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := by
      have h3 : (2.71 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      rw [← Real.exp_nat_mul] at h3; norm_num at h3
      exact (by linarith : (20 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr hL_63_ge)
    have : (8 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  have h4_bd : 4 * L ^ (A_tot + 32) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := by
    have h := hL4_bd L (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge)
    rwa [one_mul] at h
  have hlog_z : 2 * L ≤ (z : ℝ) := by
    have h1 : 4 * L ≤ 4 * L ^ (A_tot + 32) := by
      have h2 : L ≤ L ^ (A_tot + 32) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      linarith
    linarith
  have hinv_z : (1 : ℝ) / (z : ℝ) ≤ L ^ (-(A_tot + 30)) := by
    rw [Real.rpow_neg hLpos.le, ← one_div]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) ?_
    have h1 : 2 * L ^ (A_tot + 30) ≤ 4 * L ^ (A_tot + 32) := by
      have h2 : L ^ (A_tot + 30) ≤ L ^ (A_tot + 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith [Real.rpow_pos_of_pos hLpos (A_tot + 30)]
    linarith
  -- Bounds on `W = W_val N`
  have hW_rpow : (N : ℝ) ^ (1 / 40 : ℝ) = Real.exp (L / 40) := by
    rw [Real.rpow_def_of_pos hNpos]; congr 1; ring
  have hW_le_exp : (W : ℝ) ≤ Real.exp (L / 40) := by
    rw [← hW_rpow]; exact Nat.floor_le (by positivity)
  have hW_ge_half : Real.exp (L / 40) / 2 ≤ (W : ℝ) := by
    have hfl : Real.exp (L / 40) - 1 < (W : ℝ) := by
      rw [← hW_rpow]; dsimp only [W, W_val]; linarith [Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 40 : ℝ))]
    have h100 : (100 : ℝ) ≤ Real.exp (L / 40) := by
      have h1 : (2.71 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      exact (by linarith : (100 : ℝ) ≤ Real.exp 5).trans (Real.exp_le_exp.mpr (by linarith))
    linarith
  have hW16 : 16 ≤ W := by
    have h100 : (100 : ℝ) ≤ Real.exp (L / 40) := by
      have h1 : (2.71 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      exact (by linarith : (100 : ℝ) ≤ Real.exp 5).trans (Real.exp_le_exp.mpr (by linarith))
    have : (16 : ℝ) ≤ (W : ℝ) := by linarith
    exact_mod_cast this
  have h2W2N : 2 * W * W ≤ N := by
    have h1 : 2 * (W : ℝ) * (W : ℝ) ≤ Real.exp L := by
      have hsq : (W : ℝ) * (W : ℝ) ≤ Real.exp (L / 40) * Real.exp (L / 40) :=
        mul_le_mul hW_le_exp hW_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      have h2e : (2 : ℝ) ≤ Real.exp (19 / 20 * L) :=
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
      calc 2 * (W : ℝ) * (W : ℝ) ≤ Real.exp (19 / 20 * L) * (Real.exp (L / 40) * Real.exp (L / 40)) := by
            have := mul_le_mul h2e hsq (by positivity) (Real.exp_nonneg _); linarith
        _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have : ((2 * W * W : ℕ) : ℝ) ≤ (N : ℝ) := by rw [hN_eq_exp]; push_cast; linarith
    exact_mod_cast this
  -- Mertens bound on `S_P1` and `E_bonf`
  have hSP1_le : S_P1 ≤ 3 * Real.log L := by
    have hsub : P1_odd z N ⊆ (Finset.Icc 1 z).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, _⟩
      exact Finset.mem_filter.mpr ⟨hI, hpr⟩
    have hM := hMert z (by omega)
    have hlogz_le : Real.log (z : ℝ) ≤ L ^ (63 / 128 : ℝ) := by
      calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (63 / 128 : ℝ))) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hz_le_exp
        _ = L ^ (63 / 128 : ℝ) := Real.log_exp _
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hllz : Real.log (Real.log (z : ℝ)) ≤ (63 / 128 : ℝ) * Real.log L := by
      calc Real.log (Real.log (z : ℝ)) ≤ Real.log (L ^ (63 / 128 : ℝ)) :=
            Real.log_le_log hlogz_pos hlogz_le
        _ = (63 / 128 : ℝ) * Real.log L := by rw [Real.log_rpow hLpos]
    have hCm_le : C_m ≤ Real.log L := by
      have h1 : Real.exp C_m ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL_ge
      calc C_m = Real.log (Real.exp C_m) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
    have hsum_le : S_P1 ≤ ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith
  have hexp_2SP1 : Real.exp (2 * S_P1) ≤ L ^ (6 : ℝ) := by
    rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_3SP1 : Real.exp (3 * S_P1) ≤ L ^ (9 : ℝ) := by
    rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hEbonf : Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) ≤ L ^ (-(A_tot + 30)) := by
    have hSP1_nn : 0 ≤ S_P1 := Finset.sum_nonneg fun _ _ => by positivity
    have h1 := pow_div_factorial_le_inv_pow_mul_exp (S := 2 * S_P1) (t := 4) (by positivity) (by norm_num) (2 * R)
    have h4_inv : ((4 : ℝ)⁻¹) ^ (2 * R) ≤ Real.exp (-((2 * R : ℕ) : ℝ)) := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h2 := log_two_gt_half_local
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      rw [inv_pow, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 4) (2 * R)), ← Real.exp_neg, Real.log_pow]
      exact Real.exp_le_exp.mpr (by nlinarith only [hlog4, Nat.cast_nonneg (α := ℝ) (2 * R)])
    have hR_ge : 4 * (A_tot + 30) * Real.log L ≤ (R : ℝ) := by
      dsimp only [R, R_val]; push_cast; linarith only [Nat.le_ceil (4 * (A_tot + 30) * Real.log L)]
    calc Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))
        ≤ Real.exp (2 * S_P1) * (((4 : ℝ)⁻¹) ^ (2 * R) * Real.exp (4 * (2 * S_P1))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ ≤ Real.exp (2 * S_P1) * (Real.exp (-((2 * R : ℕ) : ℝ)) * Real.exp (4 * (2 * S_P1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4_inv (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (10 * S_P1 - 2 * (R : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(A_tot + 30) * Real.log L) :=
          Real.exp_le_exp.mpr (by nlinarith only [hSP1_le, hR_ge, hA, hlogL_pos])
      _ = L ^ (-(A_tot + 30)) := by rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
  -- Bound on `S0 M ≤ L` for `1 ≤ M ≤ N^2`
  have hS0_le : ∀ M : ℕ, 1 ≤ M → M ≤ N * N → S0 M ≤ L := by
    intro M hM1 hMN2
    have hN_ee4 : Real.exp (Real.exp 4) ≤ (N : ℝ) := by
      have h1 : Real.exp 4 ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge
      rw [hN_eq_exp]; exact Real.exp_le_exp.mpr h1
    have hM_le : (M : ℝ) ≤ (N : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hMN2
    have hrho := hRho N M hN_ee4 hM1 hM_le
    have hS0_eq : S0 M = 2 * C2 * KcOmegaSD.rho M := by unfold S0 KcOmegaSD.rho; ring
    rw [hS0_eq]
    have hL3_ge : L_3 ≤ Real.log L := by
      have h1 : Real.exp L_3 ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge
      calc L_3 = Real.log (Real.exp L_3) := (Real.log_exp _).symm
        _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
    have h3 := hL3_bd (Real.log L) hL3_ge
    rw [one_mul, Real.rpow_one, Real.exp_log hLpos] at h3
    have hC2_nn : 0 ≤ C2 := PrincipalMuPhiRough.C2_pos.le
    calc 2 * C2 * KcOmegaSD.rho M
        ≤ 2 * C2 * (C_rho * (Real.log L) ^ (9 : ℝ)) := mul_le_mul_of_nonneg_left hrho (by positivity)
      _ = (2 * C2 * C_rho) * (Real.log L) ^ (9 : ℝ) := by ring
      _ ≤ (4 * (1 + C2) * C_rho + 16) * (Real.log L) ^ (9 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogL_pos.le _)
          nlinarith only [hC2_nn, hCrho]
      _ ≤ L := h3
  -- Bounds from `z_rough_moebius_totient_bounds`
  have h1_bd : (32 * C_rb + 1024) * L ^ (A_tot + 35) ≤ Real.exp ((1 / 2000 : ℝ) * L) := by
    have h := hL1_bd L (((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge)
    rwa [Real.rpow_one] at h
  have h2_bd : (8 * C_rb + 16) * L ^ (A_tot + 35) ≤ Real.exp ((1 / 400 : ℝ) * L ^ (65 / 128 : ℝ)) :=
    hL2_bd L (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL_ge)
  have hRough_bd : ∀ X M : ℕ, W ≤ X → X ≤ 2 * W → 2 ≤ M → Even M → M ≤ N * N * N →
      |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ L ^ (-(A_tot + 30)) ∧
      |∑ d ∈ (Finset.Icc 1 X).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
        (1 + S0 M) * L ^ (-(A_tot + 30)) :=
    fun X M hWX hX2W hM2 hMeven hMN3 =>
      rough_moebius_totient_small_of_params hA hCrb hN100 hL10000 hL_65_ge hL_1_64 hz8 hz_le_exp
        hW16 h2W2N hW_ge_half h1_bd h2_bd hWX hX2W hM2 hMeven hMN3
        (hRoughB z M X hz8 hM2 hMeven (hW16.trans hWX))
  -- Power-saving bounds for `6 * W^2 * L^7` and `2 * W^2 * L * N^(91/100)`
  have hW_small1 : 6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
    rw [le_div_iff₀ (by positivity), hN_eq_exp]
    have hW2 : (W : ℝ) ^ 2 ≤ Real.exp (L / 20) := by
      calc (W : ℝ) ^ 2 ≤ (Real.exp (L / 40)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_exp 2
        _ = Real.exp (L / 20) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have h96 : 96 * L ^ (A_tot + 7) ≤ Real.exp ((19 / 20 : ℝ) * L) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 7 ≤ A_tot + 35 by linarith)
      have h2 : 96 * L ^ (A_tot + 7) ≤ (32 * C_rb + 1024) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact (h2.trans h1_bd).trans (Real.exp_le_exp.mpr (by linarith))
    have hpow : L ^ (7 : ℝ) * L ^ A_tot = L ^ (A_tot + 7) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    calc 6 * (W : ℝ) ^ 2 * L ^ (7 : ℝ) * (16 * L ^ A_tot)
        = (W : ℝ) ^ 2 * (96 * L ^ (A_tot + 7)) := by rw [← hpow]; ring
      _ ≤ Real.exp (L / 20) * Real.exp ((19 / 20 : ℝ) * L) := mul_le_mul hW2 h96 (by positivity) (Real.exp_nonneg _)
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have hW_small2 : 2 * (W : ℝ) ^ 2 * L * (N : ℝ) ^ (91 / 100 : ℝ) ≤ (N : ℝ) / (16 * L ^ A_tot) := by
    rw [le_div_iff₀ (by positivity), hN_eq_exp]
    have hW2 : (W : ℝ) ^ 2 ≤ Real.exp (L / 20) := by
      calc (W : ℝ) ^ 2 ≤ (Real.exp (L / 40)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le_exp 2
        _ = Real.exp (L / 20) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have hN91 : (Real.exp L) ^ (91 / 100 : ℝ) = Real.exp ((91 / 100 : ℝ) * L) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hN91]
    have h32 : 32 * L ^ (A_tot + 1) ≤ Real.exp ((4 / 100 : ℝ) * L) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 1 ≤ A_tot + 35 by linarith)
      have h2 : 32 * L ^ (A_tot + 1) ≤ (32 * C_rb + 1024) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact (h2.trans h1_bd).trans (Real.exp_le_exp.mpr (by linarith))
    have hpow : L * L ^ A_tot = L ^ (A_tot + 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hLpos]; congr 1; ring
    calc 2 * (W : ℝ) ^ 2 * L * Real.exp ((91 / 100 : ℝ) * L) * (16 * L ^ A_tot)
        = (W : ℝ) ^ 2 * Real.exp ((91 / 100 : ℝ) * L) * (32 * L ^ (A_tot + 1)) := by rw [← hpow]; ring
      _ ≤ (Real.exp (L / 20) * Real.exp ((91 / 100 : ℝ) * L)) * Real.exp ((4 / 100 : ℝ) * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hW2 (Real.exp_nonneg _)) h32 (by positivity) (by positivity)
      _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact ⟨hL10000, hL4_64, hz8, hW16, h2W2N, hlog_z, hSP1_le, hexp_2SP1, hexp_3SP1, hEbonf,
    hinv_z, hS0_le, hRough_bd, hW_small1, hW_small2⟩

/-- Uniform quantitative character-decomposition error bound for any `z`-rough progression sum
weighted by a bounded monotone/antitone `w` and `F_J_val`. -/
lemma exists_char_decomp_threshold (hGRH : Goldbach.GRH) (k : ℕ) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let z : ℕ := z_val N
      let W : ℕ := W_val N
      let R : ℕ := R_val A_tot N
      let B : ℕ := B_val N
      let S1 := (P1_odd z N).powerset.filter (fun s => s.card ≤ 2 * R)
      ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (J Avoid : Finset ℕ), J ⊆ Finset.range B → J.card = 3 * k → Avoid ⊆ Finset.range B →
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q ≤ 2 * W * W → q.Coprime N → isRoughZ z q →
        N₁ ≤ N₂ → q * N₂ < N →
      ∀ (w : ℕ → ℝ),
        (∀ u ∈ Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1), 0 ≤ w u ∧ w u ≤ L) →
        (MonotoneOn w (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1) : Set ℕ) ∨
         AntitoneOn w (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1) : Set ℕ)) →
      ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          (w (N - q * c) : ℂ) * F_J_val N J Avoid z_c (N - q * c)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((q * ∏ p ∈ s, p).totient : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1)).filter
            (fun u => u.Coprime (N * q * ∏ p ∈ s, p) ∧ Even (N * u)),
            (w u : ℂ) * F_J_val N J Avoid z_c u‖ ≤
        ((N₂ - N₁ : ℕ) : ℝ) / L ^ (A_tot + 20) + (N : ℝ) ^ (91 / 100 : ℝ) := by
  obtain ⟨N_r, hNr100, hParams⟩ := exists_rough_params_threshold hGRH hA
  obtain ⟨C_np, hCnp, hCD⟩ := rough_prog_char_decomp hGRH
  let C_R : ℝ := 10 * (A_tot + 30) + 10
  let C_big : ℝ := (2 : ℝ) ^ (3 * k) * (10 + 10 * C_np) * C_R ^ 2 + 10
  obtain ⟨L_exp, _, hLexp⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := C_big) (α := 4) (c := 1 / 100) (β := 1) (by positivity) (by norm_num) (by norm_num)
  let L_gap : ℝ := (1000 * (640 * (A_tot + 30) + 20)) ^ (128 / 63 : ℝ)
  let L_k : ℝ := 16 * (2 : ℝ) ^ (3 * k) + 100
  let L₀ : ℝ := max (max L_exp L_gap) L_k
  let N₀ : ℕ := max N_r (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨N₀, le_trans hNr100 (le_max_left _ _), fun N hN => ?_⟩
  intro L z W R B S1 z_c hz_c J Avoid hJsub hJcard hAvsub q N₁ N₂ hq1 hqW hqN hq_r hN12 hqN2 w hw_bd hw_mono
  have hP := hParams N ((le_max_left _ _).trans hN)
  dsimp only at hP
  rcases hP with ⟨hL10000, hL4_64, hz8, hW16, h2W2N, hlog_z, hSP1_le, hexp_2SP1, _, hEbonf, _, _, _, _, _⟩
  have hN100 : 100 ≤ N := (le_trans hNr100 (le_max_left _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_eq_exp : (N : ℝ) = Real.exp L := (Real.exp_log hNpos).symm
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ N by
        have := (le_max_right N_r _).trans hN; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hPool_sub : ∀ j ∈ J ∪ Avoid, ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j ⊆ P1_odd z N := by
    intro j hj
    have hjB : j < B := by
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact Finset.mem_range.mp (hJsub h1)
      · exact Finset.mem_range.mp (hAvsub h2)
    exact poolH_subset_P1_odd (by omega) hL4_64 hL1 hjB
  have hP1_pr : ∀ p ∈ P1_odd z N, Nat.Prime p ∧ 2 < p ∧ p.Coprime N := fun p hp => (Finset.mem_filter.mp hp).2
  have hraw := hCD z_c hz_c N z q N₁ N₂ R R (by omega) hz8 hq1 hqN hq_r.2 hN12 hqN2
    J Avoid (ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N) (P1_odd z N) hPool_sub hP1_pr w L hLpos.le hw_bd hw_mono
  dsimp only at hraw
  have hcongr1 :
      (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ isRoughZ z c),
          (w (N - q * c) : ℂ) * F_J_val N J Avoid z_c (N - q * c)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((q * ∏ p ∈ s, p).totient : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1)).filter
            (fun u => u.Coprime (N * q * ∏ p ∈ s, p) ∧ Even (N * u)),
            (w u : ℂ) * F_J_val N J Avoid z_c u =
      (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)),
          (w (N - q * c) : ℂ) * (if (∀ j ∈ J, ∃ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, p ∣ N - q * c) ∧
              (∀ j ∈ Avoid, ∀ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, ¬ p ∣ N - q * c)
            then z_c ^ ArithmeticFunction.cardFactors (N - q * c) else 0)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((q * ∏ p ∈ s, p).totient : ℂ)) *
          ∑ u ∈ (Finset.Ioc (N - q * N₂ - 1) (N - q * N₁ - 1)).filter
            (fun u => u.Coprime (N * q * ∏ p ∈ s, p) ∧ Even (N * u)),
            (w u : ℂ) * (if (∀ j ∈ J, ∃ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, p ∣ u) ∧
              (∀ j ∈ Avoid, ∀ p ∈ ChowlaPoolTypeI.poolH (1 / 8 : ℝ) N j, ¬ p ∣ u)
            then z_c ^ ArithmeticFunction.cardFactors u else 0) := by
    have hfilt_eq :
        (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ isRoughZ z c) =
        (Finset.Ioc N₁ N₂).filter (fun c => c.Coprime N ∧ (1 ≤ c ∧ ∀ p ∈ c.primeFactors, z < p)) := by
      ext c; simp [isRoughZ]
    refine congrArg₂ Sub.sub ?_ ?_
    · rw [hfilt_eq]; exact Finset.sum_congr rfl fun c _ => by rw [F_J_val_eq_pool]
    · exact Finset.sum_congr rfl fun s _ => congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => by rw [F_J_val_eq_pool])
  rw [hcongr1]
  refine hraw.trans ?_
  set S_P1 : ℝ := ∑ p ∈ P1_odd z N, (1 : ℝ) / (p : ℝ)
  have hSP1_nn : 0 ≤ S_P1 := Finset.sum_nonneg fun _ _ => by positivity
  have hSP1_fac : S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) ≤ L ^ (-(A_tot + 30)) := by
    have h1 : S_P1 ^ (2 * R) ≤ (2 * S_P1) ^ (2 * R) := pow_le_pow_left₀ hSP1_nn (by linarith) _
    have h2 : (1 : ℝ) ≤ Real.exp (2 * S_P1) := Real.one_le_exp (by linarith)
    calc S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)
        ≤ (2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h2
      _ ≤ L ^ (-(A_tot + 30)) := hEbonf
  have hq_phi : (q : ℝ) / (q.totient : ℝ) ≤ 3 :=
    rough_div_totient_le_three hz8 hq1 (hqW.trans h2W2N) hq_r.2 hlog_z
  have hS1_phi : ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) ≤ L ^ (6 : ℝ) :=
    (sum_bonf_inv_totient_le_exp (z := z) (N := N) (R₁ := R)).trans hexp_2SP1
  have hLk : 16 * (2 : ℝ) ^ (3 * k) ≤ L := by linarith only [(le_max_right (max L_exp L_gap) L_k).trans hL_ge]
  -- Part A: `(N₂ - N₁)` terms ≤ `(N₂ - N₁) / L ^ (A_tot + 20)`
  have hPartA :
      L * (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) +
      (2 : ℝ) ^ J.card * (2 * L * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
        (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) ≤
      ((N₂ - N₁ : ℕ) : ℝ) / L ^ (A_tot + 20) := by
    rw [hJcard]
    have hcoeff : L + (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ))) ≤ L ^ (10 : ℝ) := by
      have h1 : (2 : ℝ) ^ (3 * k) * (6 * L * L ^ (6 : ℝ)) ≤ L * L * L ^ (6 : ℝ) := by
        have h6 : (2 : ℝ) ^ (3 * k) * 6 ≤ L := by linarith only [hLk, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 * k)]
        have hmul := mul_le_mul_of_nonneg_right h6 (mul_nonneg hLpos.le (Real.rpow_nonneg hLpos.le (6 : ℝ)))
        linarith only [hmul,
          show (2 : ℝ) ^ (3 * k) * 6 * (L * L ^ (6 : ℝ)) = (2 : ℝ) ^ (3 * k) * (6 * L * L ^ (6 : ℝ)) by ring,
          show L * (L * L ^ (6 : ℝ)) = L * L * L ^ (6 : ℝ) by ring]
      have h2 : L * L * L ^ (6 : ℝ) = L ^ (8 : ℝ) := by
        rw [show L * L = L ^ (2 : ℝ) by rw [← sq, ← Real.rpow_natCast]; norm_num, ← Real.rpow_add hLpos]; norm_num
      have hL8 : L ^ (8 : ℝ) ≤ L ^ (10 : ℝ) / 2 := by
        have hpow : L ^ (10 : ℝ) = L ^ (2 : ℝ) * L ^ (8 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
        have hL2 : (2 : ℝ) ≤ L ^ (2 : ℝ) :=
          (by linarith only [hL10000] : (2 : ℝ) ≤ L).trans
            ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        rw [hpow]; nlinarith only [hL2, Real.rpow_pos_of_pos hLpos (8 : ℝ)]
      have hL_le : L ≤ L ^ (10 : ℝ) / 2 := by
        have h1' : L ≤ L ^ (8 : ℝ) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
        linarith only [h1', hL8]
      rw [h2] at h1
      linarith only [h1, hL8, hL_le,
        show (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ))) = (2 : ℝ) ^ (3 * k) * (6 * L * L ^ (6 : ℝ)) by ring]
    have hmul_le : (2 : ℝ) ^ (3 * k) * (2 * L * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
        (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) ≤
        (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
      have hinner : ((q : ℝ) / (q.totient : ℝ)) * (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) ≤ 3 * L ^ (6 : ℝ) :=
        mul_le_mul hq_phi hS1_phi (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      have h1 : ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
          (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) ≤
          (3 * L ^ (6 : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
        have h2 : (((q : ℝ) / (q.totient : ℝ)) * (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ))) *
            (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
            (3 * L ^ (6 : ℝ)) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) :=
          mul_le_mul hinner (mul_le_mul_of_nonneg_left hSP1_fac (Nat.cast_nonneg _)) (by positivity) (by positivity)
        linarith only [h2,
          show (((q : ℝ) / (q.totient : ℝ)) * (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ))) *
              (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) =
            ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) by ring,
          show (3 * L ^ (6 : ℝ)) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
            (3 * L ^ (6 : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (3 * k) * (2 * L) by positivity)
      linarith only [h3,
        show (2 : ℝ) ^ (3 * k) * (2 * L) * ((3 * L ^ (6 : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
          (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring,
        show (2 : ℝ) ^ (3 * k) * (2 * L) * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) =
          (2 : ℝ) ^ (3 * k) * (2 * L * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) by ring]
    have hfirst : L * (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
        L * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSP1_fac (Nat.cast_nonneg (N₂ - N₁))) hLpos.le
      linarith only [h1,
        show L * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) = L * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
    have hpow_neg : L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) = 1 / L ^ (A_tot + 20) := by
      rw [← Real.rpow_add hLpos, show (10 : ℝ) + -(A_tot + 30) = -(A_tot + 20) by ring, Real.rpow_neg hLpos.le, one_div]
    calc _ ≤ (L + (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ)))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
          linarith only [hfirst, hmul_le,
            show (L + (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ)))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) =
              L * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) +
              (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
      _ ≤ L ^ (10 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
          have h1 := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by positivity)
          linarith only [h1,
            show (L + (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ)))) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
              (L + (2 : ℝ) ^ (3 * k) * (2 * L * (3 * L ^ (6 : ℝ)))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring,
            show L ^ (10 : ℝ) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
              L ^ (10 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
      _ = ((N₂ - N₁ : ℕ) : ℝ) * (L ^ (10 : ℝ) * L ^ (-(A_tot + 30))) := by ring
      _ = ((N₂ - N₁ : ℕ) : ℝ) / L ^ (A_tot + 20) := by rw [hpow_neg, mul_one_div]
  -- Part B: cardinality and GRH non-principal terms ≤ `N ^ (91 / 100)`
  have hP1_card : (P1_odd z N).card ≤ z := by
    have hsub : P1_odd z N ⊆ Finset.Icc 1 z := fun p hp => (Finset.mem_filter.mp hp).1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hR_le_CL : ((2 * R + 1 : ℕ) : ℝ) ≤ C_R * L := by
    have hlogL : Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hLpos]
    have hfl : (R : ℝ) ≤ 4 * (A_tot + 30) * Real.log L + 2 := by
      dsimp only [R, R_val]; push_cast; linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (A_tot + 30) * Real.log L by
        have := Real.log_nonneg hL1; positivity)]
    have hR1 : (R : ℝ) ≤ 4 * (A_tot + 30) * L + 2 := by nlinarith only [hfl, hlogL, hA]
    dsimp only [C_R]; push_cast; nlinarith only [hR1, hL10000, hA]
  have hz2R_le : ((z + 1 : ℕ) : ℝ) ^ (2 * R) ≤ Real.exp (L / 500) := by
    have hz1 : ((z + 1 : ℕ) : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ) + 1) := by
      have hz_le : (z : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
      have h1_le : (1 : ℝ) ≤ Real.exp (L ^ (63 / 128 : ℝ)) := Real.one_le_exp (by positivity)
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      push_cast
      calc (z : ℝ) + 1 ≤ 2 * Real.exp (L ^ (63 / 128 : ℝ)) := by linarith only [hz_le, h1_le]
        _ ≤ Real.exp 1 * Real.exp (L ^ (63 / 128 : ℝ)) := mul_le_mul_of_nonneg_right h2_le (Real.exp_nonneg _)
        _ = Real.exp (L ^ (63 / 128 : ℝ) + 1) := by rw [← Real.exp_add]; ring_nf
    have hlogL_164 : Real.log L ≤ 64 * L ^ (1 / 64 : ℝ) := by
      have h1 : Real.log (L ^ (1 / 64 : ℝ)) ≤ L ^ (1 / 64 : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 64 : ℝ))]
      rw [Real.log_rpow hLpos] at h1; linarith only [h1]
    have h2R_le : ((2 * R : ℕ) : ℝ) ≤ (640 * (A_tot + 30) + 20) * L ^ (1 / 64 : ℝ) := by
      have hfl : (R : ℝ) ≤ 4 * (A_tot + 30) * Real.log L + 2 := by
        dsimp only [R, R_val]; push_cast; linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (A_tot + 30) * Real.log L by
          have := Real.log_nonneg hL1; positivity)]
      push_cast; nlinarith only [hfl, hlogL_164, hL4_64, hA]
    have hL_63 : 1000 * (640 * (A_tot + 30) + 20) ≤ L ^ (63 / 128 : ℝ) := by
      have h1 : L_gap ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 63 / 128 by norm_num)
      dsimp only [L_gap] at h2
      rw [← Real.rpow_mul (by positivity), show (128 / 63 : ℝ) * (63 / 128) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hprod : ((2 * R : ℕ) : ℝ) * (L ^ (63 / 128 : ℝ) + 1) ≤ L / 500 := by
      have h1 : L ^ (63 / 128 : ℝ) + 1 ≤ 2 * L ^ (63 / 128 : ℝ) := by
        have hge1 : (1 : ℝ) ≤ L ^ (63 / 128 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        linarith only [hge1]
      have h2 : ((2 * R : ℕ) : ℝ) * (2 * L ^ (63 / 128 : ℝ)) ≤
          2 * (640 * (A_tot + 30) + 20) * L ^ (65 / 128 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h2R_le (show (0 : ℝ) ≤ 2 * L ^ (63 / 128 : ℝ) by positivity)
        have hpow : L ^ (1 / 64 : ℝ) * L ^ (63 / 128 : ℝ) = L ^ (65 / 128 : ℝ) := by
          rw [← Real.rpow_add hLpos]; norm_num
        linarith only [hmul, show (640 * (A_tot + 30) + 20) * L ^ (1 / 64 : ℝ) * (2 * L ^ (63 / 128 : ℝ)) =
          2 * (640 * (A_tot + 30) + 20) * L ^ (65 / 128 : ℝ) by rw [← hpow]; ring]
      have h3 : 1000 * (640 * (A_tot + 30) + 20) * L ^ (65 / 128 : ℝ) ≤ L := by
        have hmul := mul_le_mul_of_nonneg_right hL_63 (Real.rpow_nonneg hLpos.le (65 / 128 : ℝ))
        rw [← Real.rpow_add hLpos, show (63 / 128 : ℝ) + 65 / 128 = 1 by norm_num, Real.rpow_one] at hmul
        exact hmul
      have h4 : ((2 * R : ℕ) : ℝ) * (L ^ (63 / 128 : ℝ) + 1) ≤ ((2 * R : ℕ) : ℝ) * (2 * L ^ (63 / 128 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith only [h2, h3, h4]
    calc ((z + 1 : ℕ) : ℝ) ^ (2 * R) ≤ (Real.exp (L ^ (63 / 128 : ℝ) + 1)) ^ (2 * R) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hz1 (2 * R)
      _ = Real.exp (((2 * R : ℕ) : ℝ) * (L ^ (63 / 128 : ℝ) + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (L / 500) := Real.exp_le_exp.mpr hprod
  have hcard_bd := card_powerset_le_bound (P1_odd z N) (2 * R)
  have hpc_le : (((P1_odd z N).powersetCard (2 * R)).card : ℝ) ≤ Real.exp (L / 500) := by
    refine hcard_bd.1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ (2 * R)).trans hz2R_le)
    exact_mod_cast (hP1_card.trans (Nat.le_succ z))
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; linarith only [hA]
  have hS1_le : (S1.card : ℝ) ≤ C_R * L * Real.exp (L / 500) := by
    refine hcard_bd.2.trans ?_
    have hbase : (((P1_odd z N).card + 1 : ℕ) : ℝ) ^ (2 * R) ≤ Real.exp (L / 500) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_succ hP1_card) (2 * R)).trans hz2R_le
    exact mul_le_mul hR_le_CL hbase (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hCR_nn hLpos.le)
  have hqz_rpow : ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) ≤ Real.exp (2 / 1000 * L) := by
    have hqz_le : (q : ℝ) * (z : ℝ) ^ (2 * R) ≤ Real.exp (2 * L) := by
      have hq_le_N : (q : ℝ) ≤ Real.exp L := by rw [← hN_eq_exp]; exact_mod_cast (hqW.trans h2W2N)
      have hz_le2 : (z : ℝ) ^ (2 * R) ≤ Real.exp L :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ z) (2 * R)).trans
          (hz2R_le.trans (Real.exp_le_exp.mpr (by linarith only [hL10000])))
      calc (q : ℝ) * (z : ℝ) ^ (2 * R) ≤ Real.exp L * Real.exp L := mul_le_mul hq_le_N hz_le2 (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (2 * L) := by rw [← Real.exp_add]; ring_nf
    calc ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) ≤ (Real.exp (2 * L)) ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hqz_le (by norm_num)
      _ = Real.exp (2 / 1000 * L) := by rw [← Real.exp_mul]; congr 1; ring
  have hPartB :
      L * (((P1_odd z N).powersetCard (2 * R)).card : ℝ) +
      (2 : ℝ) ^ J.card * (2 * L * ((S1.card : ℝ) * (((P1_odd z N).powersetCard (2 * R)).card : ℝ)) +
        C_np * (S1.card : ℝ) * (S1.card : ℝ) * L * (N : ℝ) ^ (89 / 100 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ)) ≤
      (N : ℝ) ^ (91 / 100 : ℝ) := by
    rw [hJcard]
    have hE1 : Real.exp (L / 500) ≤ Real.exp (896 / 1000 * L) := Real.exp_le_exp.mpr (by linarith only [hL10000])
    have hE2 : Real.exp (L / 500) * Real.exp (L / 500) ≤ Real.exp (896 / 1000 * L) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hL10000])
    have hN89 : (N : ℝ) ^ (89 / 100 : ℝ) = Real.exp (89 / 100 * L) := by
      rw [hN_eq_exp, ← Real.exp_mul]; congr 1; ring
    have hN91 : (N : ℝ) ^ (91 / 100 : ℝ) = Real.exp (91 / 100 * L) := by
      rw [hN_eq_exp, ← Real.exp_mul]; congr 1; ring
    have hB1 : L * (((P1_odd z N).powersetCard (2 * R)).card : ℝ) ≤ L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) := by
      have hL_le4 : L ≤ L ^ (4 : ℝ) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
      exact mul_le_mul hL_le4 (hpc_le.trans hE1) (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
    have hB2 : 2 * L * ((S1.card : ℝ) * (((P1_odd z N).powersetCard (2 * R)).card : ℝ)) ≤
        2 * C_R * L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) := by
      have h1 : (S1.card : ℝ) * (((P1_odd z N).powersetCard (2 * R)).card : ℝ) ≤
          C_R * L * Real.exp (896 / 1000 * L) := by
        calc _ ≤ (C_R * L * Real.exp (L / 500)) * Real.exp (L / 500) :=
              mul_le_mul hS1_le hpc_le (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCR_nn hLpos.le) (Real.exp_nonneg _))
          _ = C_R * L * (Real.exp (L / 500) * Real.exp (L / 500)) := by ring
          _ ≤ C_R * L * Real.exp (896 / 1000 * L) := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hCR_nn hLpos.le)
      have hL24 : L * L ≤ L ^ (4 : ℝ) := by
        rw [← sq, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc 2 * L * ((S1.card : ℝ) * (((P1_odd z N).powersetCard (2 * R)).card : ℝ))
          ≤ 2 * L * (C_R * L * Real.exp (896 / 1000 * L)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * C_R * (L * L) * Real.exp (896 / 1000 * L) := by ring
        _ ≤ 2 * C_R * L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL24 (mul_nonneg (by norm_num) hCR_nn)) (Real.exp_nonneg _)
    have hB3 : C_np * (S1.card : ℝ) * (S1.card : ℝ) * L * (N : ℝ) ^ (89 / 100 : ℝ) *
          ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) ≤
        C_np * C_R ^ 2 * L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) := by
      have hS1_sq : (S1.card : ℝ) * (S1.card : ℝ) ≤ C_R ^ 2 * L ^ 2 * Real.exp (4 / 1000 * L) := by
        calc _ ≤ (C_R * L * Real.exp (L / 500)) * (C_R * L * Real.exp (L / 500)) :=
              mul_le_mul hS1_le hS1_le (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCR_nn hLpos.le) (Real.exp_nonneg _))
          _ = C_R ^ 2 * L ^ 2 * (Real.exp (L / 500) * Real.exp (L / 500)) := by ring
          _ = C_R ^ 2 * L ^ 2 * Real.exp (4 / 1000 * L) := by rw [← Real.exp_add]; congr 2; ring
      have hL34 : L ^ 2 * L ≤ L ^ (4 : ℝ) := by
        rw [show L ^ 2 * L = L ^ 3 by ring, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      rw [hN89]
      calc _ = C_np * ((S1.card : ℝ) * (S1.card : ℝ)) * L * (Real.exp (89 / 100 * L) * ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ)) := by ring
        _ ≤ C_np * (C_R ^ 2 * L ^ 2 * Real.exp (4 / 1000 * L)) * L * (Real.exp (89 / 100 * L) * Real.exp (2 / 1000 * L)) := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1_sq hCnp.le) hLpos.le
            have h2 := mul_le_mul_of_nonneg_left hqz_rpow (Real.exp_nonneg (89 / 100 * L))
            have hnn1 : 0 ≤ Real.exp (89 / 100 * L) * ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) :=
              mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _)
            have hnn2 : 0 ≤ C_np * (C_R ^ 2 * L ^ 2 * Real.exp (4 / 1000 * L)) * L :=
              mul_nonneg (mul_nonneg hCnp.le (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _))) hLpos.le
            exact mul_le_mul h1 h2 hnn1 hnn2
        _ = C_np * C_R ^ 2 * (L ^ 2 * L) * (Real.exp (4 / 1000 * L) * Real.exp (89 / 100 * L) * Real.exp (2 / 1000 * L)) := by ring
        _ = C_np * C_R ^ 2 * (L ^ 2 * L) * Real.exp (896 / 1000 * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ C_np * C_R ^ 2 * L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL34 (mul_nonneg hCnp.le (sq_nonneg _))) (Real.exp_nonneg _)
    have hCR1 : 1 ≤ C_R := by dsimp only [C_R]; linarith only [hA]
    have hsum_coeff : 1 + (2 : ℝ) ^ (3 * k) * (2 * C_R + C_np * C_R ^ 2) ≤ C_big := by
      dsimp only [C_big]
      have hCR_le : C_R ≤ C_R ^ 2 := by nlinarith only [hCR1]
      have hinner : 2 * C_R + C_np * C_R ^ 2 ≤ (10 + 10 * C_np) * C_R ^ 2 := by
        nlinarith only [hCR_le, hCR1, hCnp]
      have h2k_nn : 0 ≤ (2 : ℝ) ^ (3 * k) := pow_nonneg (by norm_num) _
      have hmul := mul_le_mul_of_nonneg_left hinner h2k_nn
      linarith only [hmul, show (2 : ℝ) ^ (3 * k) * ((10 + 10 * C_np) * C_R ^ 2) = (2 : ℝ) ^ (3 * k) * (10 + 10 * C_np) * C_R ^ 2 by ring]
    have hLexp_L : C_big * L ^ (4 : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * L) := by
      have h := hLexp L (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
      rwa [Real.rpow_one] at h
    rw [hN91]
    calc _ ≤ (1 + (2 : ℝ) ^ (3 * k) * (2 * C_R + C_np * C_R ^ 2)) * (L ^ (4 : ℝ) * Real.exp (896 / 1000 * L)) := by
          have h2k_nn : 0 ≤ (2 : ℝ) ^ (3 * k) := by positivity
          have hadd := add_le_add hB2 hB3
          have hmul := mul_le_mul_of_nonneg_left hadd h2k_nn
          linarith only [hB1, hmul,
            show (1 + (2 : ℝ) ^ (3 * k) * (2 * C_R + C_np * C_R ^ 2)) * (L ^ (4 : ℝ) * Real.exp (896 / 1000 * L)) =
              L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) +
              (2 : ℝ) ^ (3 * k) * (2 * C_R * L ^ (4 : ℝ) * Real.exp (896 / 1000 * L) +
                C_np * C_R ^ 2 * L ^ (4 : ℝ) * Real.exp (896 / 1000 * L)) by ring]
      _ ≤ C_big * (L ^ (4 : ℝ) * Real.exp (896 / 1000 * L)) :=
          mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
      _ = (C_big * L ^ (4 : ℝ)) * Real.exp (896 / 1000 * L) := by ring
      _ ≤ Real.exp ((1 / 100 : ℝ) * L) * Real.exp (896 / 1000 * L) :=
          mul_le_mul_of_nonneg_right hLexp_L (Real.exp_nonneg _)
      _ = Real.exp (906 / 1000 * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (91 / 100 * L) := Real.exp_le_exp.mpr (by linarith only [hL10000])
  linarith only [hPartA, hPartB]

end

end KcOmegaTargetModmV2.TypeICharZ
