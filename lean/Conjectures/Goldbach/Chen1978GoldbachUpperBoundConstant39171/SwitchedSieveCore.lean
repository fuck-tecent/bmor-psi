import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ConvBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.SwitchedSieveAux

open scoped BigOperators Classical
open Finset Filter BuchstabSwitching ChenCore BjsBridge ChenMertens SieveDirect

namespace Chen1978

/-!
# Unified Master Switched-Sieve Upper Bound

Defines `switchedCount` and `switchedMass`, and proves the single master switched-sieve
upper bound `master_switched_sieve_upper` covering all 14 switched terms (`Ω₃` and `Γ₉..Γ₂₁`).
-/

/-! ### 1. Public Definitions and Basic Mass Bounds -/

/-- Target switched prime count for nonnegative weight `W a m` and upper prime cutoff `P_max`. -/
noncomputable def switchedCount (N : ℕ) (P_max : ℝ) (W : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
    (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
      p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p < N ∧ (N - a * p).Prime)).card : ℝ)

/-- Total switching mass for nonnegative weight `W a m` and upper prime cutoff `P_max`. -/
noncomputable def switchedMass (N : ℕ) (P_max : ℝ) (W : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
    (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
      p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ)

private lemma switchedMass_le {N : ℕ} {P_max C_b : ℝ} {W : ℕ → ℕ → ℝ}
    (hN : 1 ≤ N) (hW_nn : ∀ a m, 0 ≤ W a m)
    (hW_sum : ∀ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m ≤ C_b) :
    switchedMass N P_max W ≤ C_b * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  unfold switchedMass
  have hinner : ∀ a ∈ Finset.Icc (1 : ℕ) N,
      ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
        (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
          p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ) ≤
      C_b * ((N : ℝ) / (a : ℝ)) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hcard : ∀ m : ℕ,
        (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
          p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ) ≤
        (N : ℝ) / (a : ℝ) := by
      intro m
      have hsub : (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
          p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N) ⊆
          Finset.Icc (1 : ℕ) (N / a) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpI, _, _, _, hap⟩
        refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, ?_⟩
        exact (Nat.le_div_iff_mul_le ha1).mpr (by rwa [mul_comm])
      have hc1 : ((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
          p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card ≤ N / a := by
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact h1
      exact (by exact_mod_cast hc1 : _ ≤ ((N / a : ℕ) : ℝ)).trans Nat.cast_div_le
    calc ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
            (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
              p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ)
        ≤ ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m * ((N : ℝ) / (a : ℝ)) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hcard m) (hW_nn a m)
      _ = (∑ m ∈ Finset.Icc (1 : ℕ) N, W a m) * ((N : ℝ) / (a : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_b * ((N : ℝ) / (a : ℝ)) :=
          mul_le_mul_of_nonneg_right (hW_sum a ha) (by positivity)
  calc ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
          (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
            p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N)).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc (1 : ℕ) N, C_b * ((N : ℝ) / (a : ℝ)) := Finset.sum_le_sum hinner
    _ = C_b * (N : ℝ) * ∑ a ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ C_b * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
          have hCb_nn : 0 ≤ C_b := by
            have h1 : 1 ∈ Finset.Icc (1 : ℕ) N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
            exact (Finset.sum_nonneg fun m _ => hW_nn 1 m).trans (hW_sum 1 h1)
          exact mul_le_mul_of_nonneg_left
            (ExceptionalModuli.sum_inv_nat_le_one_add_log N hN) (by positivity)

/-! ### 2. Interior Mass Comparison and Pre-Sieve Split -/

private lemma interiorMass_le_switchedMass {N : ℕ} {η P_max Δ : ℝ} {J_max : ℕ}
    {W : ℕ → ℕ → ℝ} (hN : 1 ≤ N) (hΔ : 1 < Δ) (hP : 0 < P_max)
    (hW_nn : ∀ a m, 0 ≤ W a m) :
    swInteriorMass N η P_max Δ J_max W ≤ switchedMass N P_max W := by
  have hΔ0 : 0 < Δ := by linarith
  have hrew : swInteriorMass N η P_max Δ J_max W =
      ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
        ∑ jl ∈ swActiveCells N η P_max Δ J_max,
          if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
             (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
          then (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime).card : ℝ)
          else 0 := by
    unfold swInteriorMass
    have h1 : ∀ jl ∈ swActiveCells N η P_max Δ J_max,
        (∑ _p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
          ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1), swCellB N η Δ W jl.1 jl.2 a) =
        ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N,
          if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
             (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
          then W a m * (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime).card : ℝ)
          else 0 := by
      intro jl _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc := swCellB_sum_over_K_eq_Icc η W hN hΔ0 jl.1 jl.2
        (fun _ => (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime).card : ℝ))
      rw [← Finset.sum_mul] at hc
      rw [mul_comm, hc]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jl _ => by split_ifs <;> ring
  rw [hrew]
  unfold switchedMass
  refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left ?_ (hW_nn a m)
  by_cases hex : ∃ jl ∈ swActiveCells N η P_max Δ J_max,
      (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
      (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
  · rcases hex with ⟨jl₀, hjl₀, ha₀, hm₀⟩
    have huniq : ∀ jl ∈ swActiveCells N η P_max Δ J_max, jl ≠ jl₀ →
        ¬ ((swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
           (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))) := by
      intro jl _ hne ⟨haj, hmj⟩
      apply hne
      exact Prod.ext (swGridPt_unique_index hN hΔ haj ha₀) (swGridPt_unique_index hN hΔ hmj hm₀)
    rw [Finset.sum_eq_single jl₀]
    · simp only [ha₀, hm₀, and_self, ↓reduceIte]
      have hsub : (Finset.Ioc (swCellM1 N η Δ jl₀.2) (swCellM2 N η P_max Δ jl₀.1)).filter Nat.Prime ⊆
          (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
            p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p ≤ N) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpIoc, hpPrime⟩
        rcases Finset.mem_Ioc.mp hpIoc with ⟨hpM1, hpM2⟩
        have hmp : (m : ℝ) < (p : ℝ) := by
          have h1 : swGridPt N η Δ (jl₀.2 + 1) < (p : ℝ) :=
            (Nat.floor_lt (swGridPt_pos hN hΔ0 _).le).mp hpM1
          linarith [hm₀.2]
        have hpP : (p : ℝ) < P_max :=
          ((sw_le_cellM2_iff hN hΔ0 hP).mp hpM2).trans_le (min_le_left _ _)
        have haK : a ≤ swCellK N η Δ jl₀.1 := (sw_le_cellK_iff hN hΔ0).mpr ha₀.2
        have hpa_lt : p * a < N := sw_cell_prod_lt_N hN hΔ0 hP hpM2 haK
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hp_le_N : p ≤ N := by nlinarith
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hpPrime.one_le, hp_le_N⟩, hpPrime, hmp, hpP, by rw [mul_comm]; exact hpa_lt.le⟩
      exact_mod_cast Finset.card_le_card hsub
    · intro jl hjl hne
      simp [huniq jl hjl hne]
    · intro hnot; exact absurd hjl₀ hnot
  · have hzero : (∑ jl ∈ swActiveCells N η P_max Δ J_max,
        if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
           (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
        then (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime).card : ℝ)
        else 0) = 0 :=
      Finset.sum_eq_zero fun jl hjl => by
        split_ifs with h
        · exfalso; exact hex ⟨jl, hjl, h⟩
        · rfl
    rw [hzero]
    positivity

private lemma switchedCount_pt_le {N J_max a m : ℕ} {η P_max Δ z : ℝ}
    {W : ℕ → ℕ → ℝ}
    (hN : 2 ≤ N)
    (hΔ : 1 < Δ) (hP_lo : (N : ℝ) ^ η ≤ P_max)
    (hJ_gt : (N : ℝ) < swGridPt N η Δ J_max)
    (hz_nn : 0 ≤ z) (hz_le : z ≤ (N : ℝ))
    (hW_nn : ∀ a m, 0 ≤ W a m)
    (hW_supp : ∀ a m, W a m ≠ 0 →
      (N : ℝ) ^ η ≤ (a : ℝ) ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
      (∀ p ∈ a.primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) ∧
      (N : ℝ) ^ η ≤ (m : ℝ) ∧ (m : ℝ) ≤ P_max)
    (ha : a ∈ Finset.Icc (1 : ℕ) N) (hm : m ∈ Finset.Icc (1 : ℕ) N) :
    W a m * (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
        p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p < N ∧ (N - a * p).Prime)).card : ℝ) ≤
    W a m * (∑ jl ∈ swActiveCells N η P_max Δ J_max,
        if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
           (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
        then (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter
            (fun p => p.Prime ∧ ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a))).card : ℝ)
        else 0) +
    if a ≤ ⌊(N : ℝ) ^ (1 - η)⌋₊ then W a m * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) else 0 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hΔ0 : 0 < Δ := by linarith
  have hPpos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos η) hP_lo
  by_cases hW0 : W a m = 0
  · simp only [hW0, zero_mul, ite_self, add_zero, le_rfl]
  · obtain ⟨ha_lo, ha_hi, _, hm_lo, hm_hi⟩ := hW_supp a m hW0
    have ha_le_cap : a ≤ ⌊(N : ℝ) ^ (1 - η)⌋₊ := Nat.le_floor ha_hi
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
    have ha_leN : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hm_leN : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    obtain ⟨j, hjR, hj_lo, hj_hi⟩ := swGridPt_exists_index ha_lo J_max (lt_of_le_of_lt ha_leN hJ_gt)
    obtain ⟨l, hlR, hl_lo, hl_hi⟩ := swGridPt_exists_index hm_lo J_max (lt_of_le_of_lt hm_leN hJ_gt)
    have hj_set : j ∈ swCellJSet N η Δ J_max := Finset.mem_filter.mpr ⟨hjR, hj_lo.trans ha_hi⟩
    have hl_set : l ∈ swCellLSet N η P_max Δ J_max := Finset.mem_filter.mpr ⟨hlR, hl_lo.trans hm_hi⟩
    let S_am : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
      p.Prime ∧ (m : ℝ) < (p : ℝ) ∧ (p : ℝ) < P_max ∧ a * p < N ∧ (N - a * p).Prime)
    let S_q : Finset ℕ := S_am.filter (fun p : ℕ => ((N - a * p : ℕ) : ℝ) < z)
    let S_m : Finset ℕ := S_am.filter (fun p : ℕ =>
      z ≤ ((N - a * p : ℕ) : ℝ) ∧ (p : ℝ) ≤ swGridPt N η Δ (l + 1))
    let S_a : Finset ℕ := S_am.filter (fun p : ℕ => z ≤ ((N - a * p : ℕ) : ℝ) ∧
      swGridPt N η Δ (l + 1) < (p : ℝ) ∧ (N : ℝ) / swGridPt N η Δ (j + 1) ≤ (p : ℝ))
    let S_int : Finset ℕ := S_am.filter (fun p : ℕ => z ≤ ((N - a * p : ℕ) : ℝ) ∧
      swGridPt N η Δ (l + 1) < (p : ℝ) ∧ (p : ℝ) < (N : ℝ) / swGridPt N η Δ (j + 1))
    have hcov : S_am ⊆ ((S_q ∪ S_m) ∪ S_a) ∪ S_int := by
      intro p hp
      simp only [Finset.mem_union]
      rcases lt_or_ge ((N - a * p : ℕ) : ℝ) z with hltz | hgez
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hp, hltz⟩)))
      · rcases le_or_gt (p : ℝ) (swGridPt N η Δ (l + 1)) with hlem | hgtm
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hp, hgez, hlem⟩)))
        · rcases le_or_gt ((N : ℝ) / swGridPt N η Δ (j + 1)) (p : ℝ) with hlea | hgta
          · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hp, hgez, hgtm, hlea⟩))
          · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hgez, hgtm, hgta⟩)
    have hcard_split : (S_am.card : ℝ) ≤
        (S_q.card : ℝ) + (S_m.card : ℝ) + (S_a.card : ℝ) + (S_int.card : ℝ) := by
      have h1 : S_am.card ≤ S_q.card + S_m.card + S_a.card + S_int.card :=
        (Finset.card_le_card hcov).trans
          ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right
              ((Finset.card_union_le _ _).trans
                (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
      exact_mod_cast h1
    have hSq_le : (S_q.card : ℝ) ≤ z / (a : ℝ) + 2 := by
      have hsub : S_q ⊆ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
          ((N : ℝ) - z) / (a : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) / (a : ℝ)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpam, hpz⟩
        rcases Finset.mem_filter.mp hpam with ⟨hpI, _, _, _, hap, _⟩
        have hsub_cast : ((N - a * p : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) * (p : ℝ) := by
          rw [Nat.cast_sub hap.le, Nat.cast_mul]
        rw [hsub_cast] at hpz
        have hapR : (a : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hap.le
        exact Finset.mem_filter.mpr ⟨hpI,
          (div_le_iff₀ ha_pos).mpr (by linarith only [hpz]),
          (le_div_iff₀ ha_pos).mpr (by linarith only [hapR])⟩
      have h1 : (S_q.card : ℝ) ≤
          (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
            ((N : ℝ) - z) / (a : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) / (a : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := sw_card_filter_Icc_real_le (N := N) (u := ((N : ℝ) - z) / (a : ℝ))
        (v := (N : ℝ) / (a : ℝ)) (div_nonneg (by linarith only [hz_le]) ha_pos.le)
        (div_le_div_of_nonneg_right (by linarith only [hz_nn]) ha_pos.le)
      have hdiff : (N : ℝ) / (a : ℝ) - ((N : ℝ) - z) / (a : ℝ) = z / (a : ℝ) := by
        field_simp [ha_pos.ne']; ring
      linarith only [h1, h2, hdiff]
    have hSm_le : (S_m.card : ℝ) ≤ ((N : ℝ) / (a : ℝ)) * (Δ - 1) := by
      by_cases hne : S_m.Nonempty
      · rcases hne with ⟨p₀, hp₀⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1 with ⟨_, _, hmp₀, _, hap₀, _⟩
        have hm_le_Na : (m : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]
          have h1 : (a : ℝ) * (m : ℝ) < (a : ℝ) * (p₀ : ℝ) := mul_lt_mul_of_pos_left hmp₀ ha_pos
          have h2 : (a : ℝ) * (p₀ : ℝ) < (N : ℝ) := by exact_mod_cast hap₀
          linarith only [h1, h2]
        have hsub : S_m ⊆ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
            (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpam, _, hpgrid⟩
          rcases Finset.mem_filter.mp hpam with ⟨hpI, _, hmp, _, _, _⟩
          have hgrid_le : swGridPt N η Δ (l + 1) ≤ (m : ℝ) * Δ := by
            rw [swGridPt_succ]; nlinarith only [hl_lo, hΔ]
          exact Finset.mem_filter.mpr ⟨hpI, hmp, hpgrid.trans hgrid_le⟩
        have h1 : (S_m.card : ℝ) ≤
            (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
              (m : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) * Δ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact (h1.trans (sw_card_filter_Ioc_mul_le hΔ.le)).trans
          (mul_le_mul_of_nonneg_right hm_le_Na (by linarith only [hΔ]))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ Δ - 1 := by linarith only [hΔ]
        positivity
    have hSa_le : (S_a.card : ℝ) ≤ ((N : ℝ) / (a : ℝ)) * (Δ - 1) + 2 := by
      have hsub : S_a ⊆ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
          (N : ℝ) / ((a : ℝ) * Δ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) / (a : ℝ)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpam, _, _, hpgrid⟩
        rcases Finset.mem_filter.mp hpam with ⟨hpI, _, _, _, hap, _⟩
        have hgrid_le : swGridPt N η Δ (j + 1) ≤ (a : ℝ) * Δ := by
          rw [swGridPt_succ]; nlinarith only [hj_lo, hΔ]
        have hlo : (N : ℝ) / ((a : ℝ) * Δ) ≤ (N : ℝ) / swGridPt N η Δ (j + 1) :=
          div_le_div_of_nonneg_left hNpos.le (swGridPt_pos hN1 hΔ0 _) hgrid_le
        have hapR : (a : ℝ) * (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hap.le
        exact Finset.mem_filter.mpr ⟨hpI, hlo.trans hpgrid,
          (le_div_iff₀ ha_pos).mpr (by linarith only [hapR])⟩
      have h1 : (S_a.card : ℝ) ≤
          (((Finset.Icc (1 : ℕ) N).filter (fun p : ℕ =>
            (N : ℝ) / ((a : ℝ) * Δ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) / (a : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := sw_card_filter_Icc_real_le (N := N) (u := (N : ℝ) / ((a : ℝ) * Δ))
        (v := (N : ℝ) / (a : ℝ)) (by positivity)
        (div_le_div_of_nonneg_left hNpos.le ha_pos (by nlinarith only [ha_pos, hΔ]))
      have hdiff : (N : ℝ) / (a : ℝ) - (N : ℝ) / ((a : ℝ) * Δ) ≤
          ((N : ℝ) / (a : ℝ)) * (Δ - 1) := by
        have heq : (N : ℝ) / (a : ℝ) - (N : ℝ) / ((a : ℝ) * Δ) =
            ((N : ℝ) / (a : ℝ)) * ((Δ - 1) / Δ) := by
          field_simp [ha_pos.ne', hΔ0.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (div_le_self (by linarith only [hΔ]) hΔ.le) (by positivity)
      linarith only [h1, h2, hdiff]
    let g : ℕ × ℕ → ℝ := fun jl =>
      if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
         (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
      then (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter
          (fun p => p.Prime ∧ ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a))).card : ℝ)
      else 0
    have hg_nn : ∀ jl ∈ swActiveCells N η P_max Δ J_max, 0 ≤ g jl := fun jl _ => by
      dsimp only [g]
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
    have hSint_le : (S_int.card : ℝ) ≤ ∑ jl ∈ swActiveCells N η P_max Δ J_max, g jl := by
      by_cases hne : S_int.Nonempty
      · rcases hne with ⟨p₀, hp₀⟩
        rcases Finset.mem_filter.mp hp₀ with ⟨hp₀am, _, hp₀lo, hp₀hi⟩
        rcases Finset.mem_filter.mp hp₀am with ⟨_, _, _, hp₀P, _, _⟩
        have hp₀M1 : swCellM1 N η Δ l < p₀ :=
          (Nat.floor_lt (swGridPt_pos hN1 hΔ0 _).le).mpr hp₀lo
        have hp₀M2 : p₀ ≤ swCellM2 N η P_max Δ j :=
          (sw_le_cellM2_iff hN1 hΔ0 hPpos).mpr (lt_min hp₀P hp₀hi)
        have hjl_act : (j, l) ∈ swActiveCells N η P_max Δ J_max :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj_set, hl_set⟩,
            lt_of_lt_of_le hp₀M1 hp₀M2⟩
        have hsub : S_int ⊆ (Finset.Ioc (swCellM1 N η Δ l) (swCellM2 N η P_max Δ j)).filter
            (fun p => p.Prime ∧ ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a)) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpam, hpz, hplo, hphi⟩
          rcases Finset.mem_filter.mp hpam with ⟨_, hpPrime, _, hpP, _, hqPrime⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
            ⟨(Nat.floor_lt (swGridPt_pos hN1 hΔ0 _).le).mpr hplo,
             (sw_le_cellM2_iff hN1 hΔ0 hPpos).mpr (lt_min hpP hphi)⟩, hpPrime, ?_⟩
          intro r hr hrdvd
          rw [mul_comm p a] at hrdvd
          rcases Finset.mem_filter.mp hr with ⟨hrR, hrP, _, _⟩
          have hrlt : (r : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp hrR)
          have hreq : r = N - a * p := (Nat.prime_dvd_prime_iff_eq hrP hqPrime).mp hrdvd
          subst hreq
          linarith only [hpz, hrlt]
        have hterm_ge : (S_int.card : ℝ) ≤ g (j, l) := by
          dsimp only [g]
          simp only [hj_lo, hj_hi, hl_lo, hl_hi, and_self, ↓reduceIte]
          exact_mod_cast Finset.card_le_card hsub
        exact hterm_ge.trans (Finset.single_le_sum hg_nn hjl_act)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact Finset.sum_nonneg hg_nn
    have hcomb : (S_am.card : ℝ) ≤
        (∑ jl ∈ swActiveCells N η P_max Δ J_max, g jl) +
        ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) := by
      have hrew_alg : z / (a : ℝ) + 2 + ((N : ℝ) / (a : ℝ)) * (Δ - 1) +
          (((N : ℝ) / (a : ℝ)) * (Δ - 1) + 2) =
          (z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4 := by
        field_simp [ha_pos.ne']; ring
      linarith only [hcard_split, hSq_le, hSm_le, hSa_le, hSint_le, hrew_alg]
    rw [ite_eq_left_iff.mpr (fun h => absurd ha_le_cap h)]
    have hmul := mul_le_mul_of_nonneg_left hcomb (hW_nn a m)
    rw [mul_add] at hmul
    exact hmul

private lemma switchedCount_split_le {N J_max : ℕ} {η P_max Δ C_b z : ℝ}
    {W : ℕ → ℕ → ℝ}
    (hN : 2 ≤ N) (hη : 0 < η)
    (hΔ : 1 < Δ) (hP_lo : (N : ℝ) ^ η ≤ P_max)
    (hJ_gt : (N : ℝ) < swGridPt N η Δ J_max)
    (hz_nn : 0 ≤ z) (hz_le : z ≤ (N : ℝ))
    (hCb : 0 < C_b)
    (hW_nn : ∀ a m, 0 ≤ W a m)
    (hW_supp : ∀ a m, W a m ≠ 0 →
      (N : ℝ) ^ η ≤ (a : ℝ) ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
      (∀ p ∈ a.primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) ∧
      (N : ℝ) ^ η ≤ (m : ℝ) ∧ (m : ℝ) ≤ P_max)
    (hW_sum : ∀ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m ≤ C_b) :
    switchedCount N P_max W ≤
      sieveCount (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W)
          (ChenCore.siftPrimes N 1 z) +
        C_b * (z + 2 * (N : ℝ) * (Δ - 1)) * (1 + Real.log (N : ℝ)) +
        4 * C_b * (N : ℝ) ^ (1 - η) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hΔ0 : 0 < Δ := by linarith
  have hPpos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos η) hP_lo
  have hsieve_eq :
      sieveCount (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W)
        (ChenCore.siftPrimes N 1 z) =
      ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N, W a m *
        ∑ jl ∈ swActiveCells N η P_max Δ J_max,
          if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
             (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
          then (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter
              (fun p => p.Prime ∧ ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a))).card : ℝ)
          else 0 := by
    unfold sieveCount
    rw [sw_sum_cellFiberWeight_filter hN1 hΔ0 hPpos]
    have h1 : ∀ jl ∈ swActiveCells N η P_max Δ J_max,
        (∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
          ∑ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
            if ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a) then swCellB N η Δ W jl.1 jl.2 a else 0) =
        ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N,
          if (swGridPt N η Δ jl.1 ≤ (a : ℝ) ∧ (a : ℝ) < swGridPt N η Δ (jl.1 + 1)) ∧
             (swGridPt N η Δ jl.2 ≤ (m : ℝ) ∧ (m : ℝ) < swGridPt N η Δ (jl.2 + 1))
          then W a m * (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter
              (fun p => p.Prime ∧ ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a))).card : ℝ)
          else 0 := by
      intro jl _
      rw [Finset.sum_comm]
      have hinner : ∀ a ∈ Finset.Icc (1 : ℕ) (swCellK N η Δ jl.1),
          (∑ p ∈ (Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter Nat.Prime,
            if ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a) then swCellB N η Δ W jl.1 jl.2 a else 0) =
          swCellB N η Δ W jl.1 jl.2 a *
            (((Finset.Ioc (swCellM1 N η Δ jl.2) (swCellM2 N η P_max Δ jl.1)).filter
              (fun p => p.Prime ∧ ∀ r ∈ ChenCore.siftPrimes N 1 z, ¬ r ∣ (N - p * a))).card : ℝ) := by
        intro a _
        rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hinner]
      exact swCellB_sum_over_K_eq_Icc η W hN1 hΔ0 jl.1 jl.2 _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jl _ => by split_ifs <;> ring
  let A_cap : ℕ := ⌊(N : ℝ) ^ (1 - η)⌋₊
  have hAcap_leN : A_cap ≤ N := by
    refine Nat.floor_le_of_le ?_
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith : 1 - η ≤ 1)
  have hsum_all : switchedCount N P_max W ≤
      sieveCount (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ J_max W)
          (ChenCore.siftPrimes N 1 z) +
      ∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N,
        if a ≤ A_cap then W a m * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) else 0 := by
    unfold switchedCount
    rw [hsieve_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m hm =>
      switchedCount_pt_le (J_max := J_max) (W := W) hN hΔ hP_lo hJ_gt hz_nn hz_le hW_nn hW_supp ha hm
  have herr_le :
      (∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N,
        if a ≤ A_cap then W a m * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) else 0) ≤
      C_b * (z + 2 * (N : ℝ) * (Δ - 1)) * (1 + Real.log (N : ℝ)) +
        4 * C_b * (N : ℝ) ^ (1 - η) := by
    have hfilt : (Finset.Icc (1 : ℕ) N).filter (fun a => a ≤ A_cap) = Finset.Icc (1 : ℕ) A_cap := by
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h1 : (∑ a ∈ Finset.Icc (1 : ℕ) N, ∑ m ∈ Finset.Icc (1 : ℕ) N,
        if a ≤ A_cap then W a m * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) else 0) =
        ∑ a ∈ Finset.Icc (1 : ℕ) A_cap,
          (∑ m ∈ Finset.Icc (1 : ℕ) N, W a m) * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ≤ A_cap
      · simp [ha, Finset.sum_mul]
      · simp [ha]
    rw [h1]
    have h2 : (∑ a ∈ Finset.Icc (1 : ℕ) A_cap,
        (∑ m ∈ Finset.Icc (1 : ℕ) N, W a m) * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4)) ≤
        ∑ a ∈ Finset.Icc (1 : ℕ) A_cap,
          C_b * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have haI : a ∈ Finset.Icc (1 : ℕ) N := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2.trans hAcap_leN⟩
      have hfac_nn : 0 ≤ (z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4 := by
        have : 0 ≤ Δ - 1 := by linarith
        positivity
      exact mul_le_mul_of_nonneg_right (hW_sum a haI) hfac_nn
    have h3 : (∑ a ∈ Finset.Icc (1 : ℕ) A_cap,
        C_b * ((z + 2 * (N : ℝ) * (Δ - 1)) * (1 / (a : ℝ)) + 4)) =
        C_b * (z + 2 * (N : ℝ) * (Δ - 1)) * (∑ a ∈ Finset.Icc (1 : ℕ) A_cap, (1 : ℝ) / (a : ℝ)) +
        4 * C_b * ((Finset.Icc (1 : ℕ) A_cap).card : ℝ) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => by ring
      · rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hharm : ∑ a ∈ Finset.Icc (1 : ℕ) A_cap, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hAcap_leN) fun _ _ _ => by positivity).trans ?_
      exact ExceptionalModuli.sum_inv_nat_le_one_add_log N hN1
    have hcard_cap : ((Finset.Icc (1 : ℕ) A_cap).card : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
      rw [Nat.card_Icc]
      have hle : A_cap + 1 - 1 = A_cap := by omega
      rw [hle]
      exact Nat.floor_le (by positivity)
    have hcoef_nn : 0 ≤ C_b * (z + 2 * (N : ℝ) * (Δ - 1)) := by
      have : 0 ≤ Δ - 1 := by linarith
      positivity
    have h4 := mul_le_mul_of_nonneg_left hharm hcoef_nn
    have h5 := mul_le_mul_of_nonneg_left hcard_cap (by positivity : 0 ≤ 4 * C_b)
    linarith only [h2, h3, h4, h5]
  linarith only [hsum_all, herr_le]

/-! ### 3. Unified Master Switched-Sieve Theorem -/

/-- Unified master switched-sieve upper bound covering all switched terms (`Ω₃` and `Γ₉..Γ₂₁`). -/
theorem master_switched_sieve_upper
    {η C_b A_err ε : ℝ} (hη : 0 < η) (hη_small : η ≤ 1 / 8)
    (hCb : 0 < C_b) (hA : 0 < A_err) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ (P_max : ℝ) (W : ℕ → ℕ → ℝ),
        (N : ℝ) ^ η ≤ P_max → P_max ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        (∀ a m, 0 ≤ W a m) →
        (∀ a m, W a m ≠ 0 →
          (N : ℝ) ^ η ≤ (a : ℝ) ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
          (∀ p ∈ a.primeFactors, (N : ℝ) ^ η ≤ (p : ℝ)) ∧
          (N : ℝ) ^ η ≤ (m : ℝ) ∧ (m : ℝ) ≤ P_max) →
        (∀ a ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, W a m ≤ C_b) →
        switchedCount N P_max W ≤
          (8 + ε) * ChenCore.singularFactor N 1 * switchedMass N P_max W / Real.log (N : ℝ) +
          (N : ℝ) / (Real.log (N : ℝ)) ^ A_err := by
  set δ_sw : ℝ := min (1 / 10000) (ε / 100)
  have hδ_pos : 0 < δ_sw := lt_min (by norm_num) (by positivity)
  have hδ_10k : δ_sw ≤ 1 / 10000 := min_le_left _ _
  have hδ_ε : δ_sw ≤ ε / 100 := min_le_right _ _
  set σ_sw : ℝ := 1 / 2 - δ_sw
  have hσ_lt : σ_sw < 1 / 2 := by dsimp [σ_sw]; linarith
  have hσ_ge : 4999 / 10000 ≤ σ_sw := by dsimp [σ_sw]; linarith
  have hσ_pos : 0 < σ_sw := by linarith
  set α : ℝ := min (1 / 10) (ε / 100)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_10 : α ≤ 1 / 10 := min_le_left _ _
  have hα_ε : α ≤ ε / 100 := min_le_right _ _
  set ε_bjs : ℝ := min (1 / 74) (α / (SieveDirect.bjsLyapBound + 1))
  have hε0 : 0 < ε_bjs := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε_bjs ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : ε_bjs * SieveDirect.bjsLyapBound ≤ α := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right _ _ : ε_bjs ≤ α / (SieveDirect.bjsLyapBound + 1)) hb
    have hle : SieveDirect.bjsLyapBound * (α / (SieveDirect.bjsLyapBound + 1)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hconst_le : (1 + α) * (1 + 2 * α) * (4 / σ_sw) ≤ 8 + ε := by
    have h1 : 4 / σ_sw ≤ 8 + 32 * δ_sw := by
      rw [div_le_iff₀ hσ_pos]; dsimp [σ_sw]; nlinarith [hδ_pos, hδ_10k]
    have h2 : 4 / σ_sw ≤ 9 := by linarith
    have h3 : (1 + α) * (1 + 2 * α) ≤ 1 + 4 * α := by nlinarith [hα_pos, hα_10]
    have h4 : (1 + α) * (1 + 2 * α) * (4 / σ_sw) ≤ (1 + 4 * α) * (4 / σ_sw) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith [h1, h2, h4, hδ_ε, hα_ε, hα_pos]
  obtain ⟨u₀, _, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hε0
  obtain ⟨N_V, hNV⟩ := ChenMertens.chen_eulerProd_asymp_mul α hα_pos
  set A_nat : ℕ := Nat.ceil A_err
  set B_nat : ℕ := A_nat + 6
  set A_bv_nat : ℕ := 2 * B_nat + A_nat + 4
  obtain ⟨C_bv, hCbv, hBV_ev⟩ := ConvBV.rectangular_conv_bv
    (η / 2) σ_sw 2 C_b (by positivity) hσ_lt (by norm_num) hCb.le 0
    (A_bv_nat : ℝ) (by dsimp [A_bv_nat, B_nat]; positivity)
  obtain ⟨N_bv, hNbv⟩ := Filter.eventually_atTop.mp hBV_ev
  set Δ_lim : ℝ := (α / 2) * σ_sw
  have hΔlim_pos : 0 < Δ_lim := by dsimp [Δ_lim]; positivity
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  set N_eta : ℕ := max 4 (Nat.ceil ((2 : ℝ) ^ ((η / 2)⁻¹)))
  set L_req : ℝ := max 1 (max (20 * C_b) (80 * C_bv))
  set N_log : ℕ := max 4 (Nat.ceil (Real.exp L_req))
  obtain ⟨N_r1, _, hNr1⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := 1 / (30 * C_b)) (α := η) (by positivity) hη (A_nat + 1)
  obtain ⟨N_r2, _, hNr2⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η / (40 * Real.exp 1 * C_b)) (α := η) (by positivity) hη (A_nat + 2)
  set N₀ : ℕ := max (max (max N_V N_bv) (max N_Q N_eta)) (max (max N_log N_r1) N_r2)
  have hN₀_ge4 : 4 ≤ N₀ :=
    (le_max_left 4 _).trans ((le_max_left N_Q N_eta).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨N₀, hN₀_ge4, fun N hN hEven P_max W hP_lo hP_hi hW_nn hW_supp hW_sum => ?_⟩
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_bv : N_bv ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_eta : N_eta ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_log : N_log ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r1 : N_r1 ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r2 : N_r2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hN₀_ge4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge_req : L_req ≤ Real.log (N : ℝ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_log)))
  have hlog1 : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlogN_ge_req
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_Cb : 20 * C_b ≤ Real.log (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogN_ge_req
  have hlog_Cbv : 80 * C_bv ≤ Real.log (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogN_ge_req
  have hN_eta_gap : (N : ℝ) ^ (η / 2) + 1 ≤ (N : ℝ) ^ η := by
    have hNge : (2 : ℝ) ^ ((η / 2)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_eta)
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (η / 2) :=
      calc (2 : ℝ) = ((2 : ℝ) ^ ((η / 2)⁻¹)) ^ (η / 2) := by
            rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity), Real.rpow_one]
        _ ≤ (N : ℝ) ^ (η / 2) := Real.rpow_le_rpow (by positivity) hNge (by positivity)
    have hsq : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    nlinarith
  set z : ℝ := (N : ℝ) ^ (σ_sw / 2)
  set D_sieve : ℝ := (N : ℝ) ^ σ_sw / SieveDirect.prodSmallPrimes u₀
  have hz_lo : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hNgt1.le (by unfold ChenCore.t0; linarith)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith : σ_sw / 2 ≤ 1)
  have hz_le_1mη : z ≤ (N : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hNgt1.le (by linarith : σ_sw / 2 ≤ 1 - η)
  have hΔQ_lt : Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ) < (α / 2) * σ_sw := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    rw [div_lt_iff₀ hlog_pos]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim_pos.le
    rw [mul_div_cancel₀ _ hΔlim_pos.ne'] at h
    dsimp [Δ_lim] at h; linarith
  set Δ_sw : ℝ := 1 + 1 / (Real.log (N : ℝ)) ^ B_nat
  set J_max : ℕ := Nat.ceil (Real.log (N : ℝ) / Real.log Δ_sw) + 1
  obtain ⟨hΔ1, hΔ2, hJ_gt, hJ_le⟩ := swGridPt_Jmax_props (B_nat := B_nat) hN2 hη.le hlog1
  have hPpos : 0 < P_max := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos η) hP_lo
  set X : ℝ := swInteriorMass N η P_max Δ_sw J_max W
  have hX_nn : 0 ≤ X := swInteriorMass_nonneg hW_nn
  have hX_le_mass : X ≤ switchedMass N P_max W :=
    interiorMass_le_switchedMass hN1 hΔ1 hPpos hW_nn
  -- 1. Main-term estimate + `1 < z` and `z ≤ D_sieve`
  obtain ⟨hz1, hDz, hmain_le⟩ := sw_main_term_upper hN4 hσ_pos hσ_lt hα_pos hα_10 hε
    hε0 hε74 hε_bjs hconst_le rfl rfl hΔQ_lt
    (hNV N 1 z hN_V hEven le_rfl (by omega) hz_lo hz_hi) hX_nn hX_le_mass
  -- 2. Pre-sieve split
  have hsplit := switchedCount_split_le (J_max := J_max) (W := W)
    hN2 hη hΔ1 hP_lo hJ_gt (by linarith) hz_hi hCb hW_nn hW_supp hW_sum
  -- 3. BJS upper sieve
  set Q : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩
    rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd ChenCore.chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  have hub := SieveDirect.upper_explicit_with_X (I := Finset.range (N + 1)) hdisj
    (swCellFiberWeight N η P_max Δ_sw J_max W) ChenCore.chenG hX_nn hz1 hDz hε0 hε74
    (fun n _ => swCellFiberWeight_nonneg hW_nn n) hprime hQ_V hP'_lt hg (hMert N 1 z)
  dsimp only at hub
  rw [hQP] at hub
  -- 4. Remainder reduction and 4 error bounds
  have hrem_split := sw_riRemX_cells_le (J_max := J_max) (W := W)
    hdisj hQP hQ_sub hN2 hη hΔ1 hP_lo hlog1 hσ_pos (by linarith) rfl hW_nn hW_supp
    fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
  dsimp only at hrem_split
  have hR1_le := sw_cells_conv_bv_sum_le (J_max := J_max) (B_nat := B_nat) (A_nat := A_nat)
    (σ_sw := σ_sw) (W := W) hN2 hη hη_small hΔ1 hΔ2 hP_lo hP_hi hCb hCbv hlog1 hlog_Cbv
    hN_eta_gap hJ_le hW_nn hW_sum (hNbv N hN_bv)
  have hR2_le :
      ((4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η) * X ≤
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
    have hX_ub : X ≤ 2 * C_b * (N : ℝ) * Real.log (N : ℝ) :=
      calc X ≤ switchedMass N P_max W := hX_le_mass
        _ ≤ C_b * (N : ℝ) * (1 + Real.log (N : ℝ)) := switchedMass_le hN1 hW_nn hW_sum
        _ ≤ C_b * (N : ℝ) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * C_b * (N : ℝ) * Real.log (N : ℝ) := by ring
    have hmul_r2 : (8 * Real.exp 1 * C_b / η) * (Real.log (N : ℝ)) ^ (A_nat + 2) ≤
        (1 / 5 : ℝ) * (N : ℝ) ^ η := by
      have h := mul_le_mul_of_nonneg_left (hNr2 N hN_r2) (show 0 ≤ 8 * Real.exp 1 * C_b / η by positivity)
      have hid : (8 * Real.exp 1 * C_b / η) * (η / (40 * Real.exp 1 * C_b) * (N : ℝ) ^ η) =
          (1 / 5 : ℝ) * (N : ℝ) ^ η := by
        field_simp [hη.ne', (Real.exp_pos 1).ne', hCb.ne']; ring
      linarith only [h, hid]
    calc ((4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η) * X
        ≤ ((4 * Real.exp 1 / η) * Real.log (N : ℝ) / (N : ℝ) ^ η) *
            (2 * C_b * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hX_ub (by positivity)
      _ = ((8 * Real.exp 1 * C_b / η) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ η) * (N : ℝ) := by ring
      _ ≤ ((1 / 5 : ℝ) / (Real.log (N : ℝ)) ^ A_nat) * (N : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hNpos.le
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos η) (pow_pos hlog_pos A_nat)]
          calc (8 * Real.exp 1 * C_b / η) * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ A_nat
              = (8 * Real.exp 1 * C_b / η) * (Real.log (N : ℝ)) ^ (A_nat + 2) := by
                rw [pow_add]; ring
            _ ≤ (1 / 5 : ℝ) * (N : ℝ) ^ η := hmul_r2
      _ = (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by ring
  have hBdry1_le :
      C_b * (2 * (N : ℝ) * (Δ_sw - 1)) * (1 + Real.log (N : ℝ)) ≤
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
    have hΔsub : Δ_sw - 1 = 1 / (Real.log (N : ℝ)) ^ B_nat := by dsimp [Δ_sw]; ring
    have hlog5_ge : 20 * C_b ≤ (Real.log (N : ℝ)) ^ 5 := by
      have : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 5 := by
        calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (N : ℝ)) ^ 5 := pow_le_pow_right₀ hlog1 (by omega)
      linarith only [hlog_Cb, this]
    calc C_b * (2 * (N : ℝ) * (Δ_sw - 1)) * (1 + Real.log (N : ℝ))
        ≤ C_b * (2 * (N : ℝ) * (1 / (Real.log (N : ℝ)) ^ B_nat)) * (2 * Real.log (N : ℝ)) := by
          rw [hΔsub]; exact mul_le_mul_of_nonneg_left (by linarith only [hlog1]) (by positivity)
      _ = (4 * C_b / (Real.log (N : ℝ)) ^ 5) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
          rw [show B_nat = A_nat + 5 + 1 from rfl, pow_add, pow_add, pow_one]
          field_simp [hlog_pos.ne']
          norm_num
      _ ≤ (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (pow_pos hlog_pos 5)]; linarith only [hlog5_ge]
  have hBdry2_le :
      C_b * z * (1 + Real.log (N : ℝ)) + 4 * C_b * (N : ℝ) ^ (1 - η) ≤
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
    have h1 : C_b * z * (1 + Real.log (N : ℝ)) ≤ 2 * C_b * (N : ℝ) ^ (1 - η) * Real.log (N : ℝ) := by
      calc C_b * z * (1 + Real.log (N : ℝ))
          ≤ C_b * (N : ℝ) ^ (1 - η) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_le_1mη hCb.le) (by linarith only [hlog1])
              (by linarith only [hlog1]) (by positivity)
        _ = 2 * C_b * (N : ℝ) ^ (1 - η) * Real.log (N : ℝ) := by ring
    have h2 : 4 * C_b * (N : ℝ) ^ (1 - η) ≤ 4 * C_b * (N : ℝ) ^ (1 - η) * Real.log (N : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlog1
    have hmul_r1 : 6 * C_b * (Real.log (N : ℝ)) ^ (A_nat + 1) ≤ (1 / 5 : ℝ) * (N : ℝ) ^ η := by
      have h := mul_le_mul_of_nonneg_left (hNr1 N hN_r1) (by positivity : 0 ≤ 6 * C_b)
      have hid : 6 * C_b * (1 / (30 * C_b) * (N : ℝ) ^ η) = (1 / 5 : ℝ) * (N : ℝ) ^ η := by
        field_simp [hCb.ne']; ring
      linarith only [h, hid]
    have h3 : 6 * C_b * (N : ℝ) ^ (1 - η) * Real.log (N : ℝ) ≤
        (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
      rw [show (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) =
          (1 / 5 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ A_nat by ring,
        le_div_iff₀ (pow_pos hlog_pos A_nat)]
      calc 6 * C_b * (N : ℝ) ^ (1 - η) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ A_nat
          = (N : ℝ) ^ (1 - η) * (6 * C_b * (Real.log (N : ℝ)) ^ (A_nat + 1)) := by
            rw [pow_succ]; ring
        _ ≤ (N : ℝ) ^ (1 - η) * ((1 / 5 : ℝ) * (N : ℝ) ^ η) :=
            mul_le_mul_of_nonneg_left hmul_r1 (by positivity)
        _ = (1 / 5 : ℝ) * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ η) := by ring
        _ = (1 / 5 : ℝ) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos, show (1 - η) + η = 1 by ring, Real.rpow_one]
    linarith only [h1, h2, h3]
  -- 5. Combine all bounds
  have hdiv_A_le : (N : ℝ) / (Real.log (N : ℝ)) ^ A_nat ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ A_err :=
    div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hlog_pos A_err) <| by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil A_err)
  have hbdry_split : C_b * (z + 2 * (N : ℝ) * (Δ_sw - 1)) * (1 + Real.log (N : ℝ)) =
      C_b * z * (1 + Real.log (N : ℝ)) +
      C_b * (2 * (N : ℝ) * (Δ_sw - 1)) * (1 + Real.log (N : ℝ)) := by ring
  have herr_tot :
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) +
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) +
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) +
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ A_err := by
    have hnn : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ A_nat := by positivity
    linarith only [hdiv_A_le, hnn]
  have hmain_sieve :
      sieveCount (Finset.range (N + 1)) (swCellFiberWeight N η P_max Δ_sw J_max W)
          (ChenCore.siftPrimes N 1 z) ≤
        (8 + ε) * ChenCore.singularFactor N 1 * switchedMass N P_max W / Real.log (N : ℝ) +
        (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) +
        (1 / 5 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A_nat) := by
    linarith only [hub, hmain_le, hrem_split, hR1_le, hR2_le]
  linarith only [hsplit, hmain_sieve, hbdry_split, hBdry1_le, hBdry2_le, herr_tot]

end Chen1978
