import Mathlib
import Conjectures.Goldbach.KcOmegaTargetMobiusPair.Moebius1

/-
Adapted from Conjectures.Goldbach.BinaryChowlaMoebius, Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
(commit 3f6f61a2, author xilin3), Conjectures.Goldbach.ChowlaReflectedExceptionalPairs (commit b5245cfb,
author l1ssandra), and the odd-target doubling reduction of Conjectures.Goldbach.KcRadicalChowlaMoebius
(commit cad59ee5, author furdust02), all Apache-2.0.
-/

namespace ChowlaTop

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-! ### Part 4A: Type I total bound (summing `typeI_phiJ_bound` over `s ≤ S₀, d₁ ≤ W, d₂ ≤ W`) -/

lemma typeI_total_bound {ε A_t : ℝ} {H h z S₀ W k : ℕ}
    (hH : 16 ≤ H) (hh : 1 ≤ h) (hS₀ : 1 ≤ S₀) (hW : 1 ≤ W)
    (hL_pos : 0 < Real.log (H : ℝ)) (hS₀_le_H : S₀ ≤ H) (hW_le_H : W ≤ H)
    (hprod_le : ((S₀ * W * W : ℕ) : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ))
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (J Avoid : Finset ℕ) (hJsub : J ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hJcard : J.card = 3 * k) (hAvoid : Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hTypeI :
      let L : ℝ := Real.log (H : ℝ)
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < h →
        |∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * m)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * m)))
          then (moebius (h - q * m) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (h : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (H : ℝ)
    let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let F_J : ℕ → ℝ := fun v =>
      if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then (moebius v : ℝ) else 0
    |∑ s ∈ (Icc 1 S₀).filter isGoodS,
      ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
      ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        (moebius s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
          ∑ m ∈ Ioc 0 ((h - 1) / (s * d₁ * d₂)),
            if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
              F_J (h - (s * d₁ * d₂) * m)
            else 0| ≤
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (h : ℝ) ^ (91 / 100 : ℝ) := by
  intro L P₁ isGoodS F_J
  have hL_nn : 0 ≤ L := hL_pos.le
  have hper : ∀ s ∈ (Icc 1 S₀).filter isGoodS,
      ∀ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
      ∀ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        |(moebius s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
          ∑ m ∈ Ioc 0 ((h - 1) / (s * d₁ * d₂)),
            if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
              F_J (h - (s * d₁ * d₂) * m)
            else 0| ≤
          ((h : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t + (h : ℝ) ^ (85 / 100 : ℝ) := by
    intro s hs d₁ hd₁ d₂ hd₂
    rcases mem_filter.mp hs with ⟨hsI, hs_sm, _, hs_cop, _, _⟩
    rcases mem_filter.mp hd₁ with ⟨hd₁I, hd₁_cop, hd₁_rg⟩
    rcases mem_filter.mp hd₂ with ⟨hd₂I, hd₂_cop, hd₂_rg⟩
    have hμ1 : |(moebius s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have a1 : |(moebius s : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
      have a2 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₁)
      have a3 : |(moebius d₂ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₂)
      have h12 : |(moebius s : ℝ)| * |(moebius d₁ : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (moebius s : ℝ), abs_nonneg (moebius d₁ : ℝ)]
      nlinarith [abs_nonneg (moebius d₂ : ℝ), mul_nonneg (abs_nonneg (moebius s : ℝ)) (abs_nonneg (moebius d₁ : ℝ))]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hμ1 (abs_nonneg _)).trans ?_
    rw [one_mul]
    set q := s * d₁ * d₂
    set N₂ := (h - 1) / q
    set N₁ := min (W / (d₁ * d₂)) N₂
    have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hs_sm.1 hd₁_rg.1) hd₂_rg.1
    have hq_cop : q.Coprime h := (hs_cop.mul_left hd₁_cop).mul_left hd₂_cop
    have hq_le : (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) := by
      have hnat : q ≤ S₀ * W * W := by
        have h1 := (mem_Icc.mp hsI).2; have h2 := (mem_Icc.mp hd₁I).2; have h3 := (mem_Icc.mp hd₂I).2
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      exact (Nat.cast_le.mpr hnat).trans hprod_le
    have hqN₂ : q * N₂ < h := by
      have : q * N₂ ≤ h - 1 := Nat.mul_div_le (h - 1) q
      omega
    have hsum_eq :
        (∑ m ∈ Ioc 0 N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then F_J (h - q * m) else 0) =
        ∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * m)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * m)))
          then (moebius (h - q * m) : ℝ) else 0 := by
      have hsub : Ioc N₁ N₂ ⊆ Ioc 0 N₂ := fun m hm =>
        mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le N₁) (mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2⟩
      rw [← Finset.sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        have hgtW : W < d₁ * d₂ * m := by
          have h1 : W / (d₁ * d₂) < m := by
            have := (mem_Ioc.mp hm).1; have := (mem_Ioc.mp hm).2
            have : N₁ = W / (d₁ * d₂) := min_eq_left (by omega)
            omega
          have hd12 : 0 < d₁ * d₂ := Nat.mul_pos hd₁_rg.1 hd₂_rg.1
          have := (Nat.div_lt_iff_lt_mul hd12).mp h1
          linarith
        dsimp only [F_J]
        by_cases h1 : m.Coprime h ∧ ∀ p ∈ P₁, ¬ p ∣ m
        · by_cases h2 : (∀ p ∈ g_sm, ¬ p ∣ h - q * m) ∧
            ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * m)) ∧
             (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * m)))
          · rw [if_pos ⟨h1.1, h1.2, hgtW⟩, if_pos h2, if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩]
          · rw [if_pos ⟨h1.1, h1.2, hgtW⟩, if_neg h2, if_neg (fun hc => h2 ⟨hc.2.2.1, hc.2.2.2⟩)]
        · rw [if_neg (fun hc => h1 ⟨hc.1, hc.2.1⟩), if_neg (fun hc => h1 ⟨hc.1, hc.2.1⟩)]
      · intro m hm hmnot
        have hmle : m ≤ N₁ := by
          simp only [mem_Ioc] at hm hmnot; omega
        have hnW : ¬ W < d₁ * d₂ * m := by
          have h1 : m ≤ W / (d₁ * d₂) := hmle.trans (min_le_left _ _)
          have h2 : d₁ * d₂ * m ≤ W := by
            have := (Nat.le_div_iff_mul_le (Nat.mul_pos hd₁_rg.1 hd₂_rg.1)).mp h1
            linarith
          omega
        exact if_neg fun hc => hnW hc.2.2
    rw [hsum_eq]
    have hbd := hTypeI q N₁ N₂ hq1 hq_cop hq_le (min_le_right _ _) hqN₂
    have hN2_le : ((N₂ - N₁ : ℕ) : ℝ) ≤ (h : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) := by
      have h1 : N₂ - N₁ ≤ N₂ := Nat.sub_le N₂ N₁
      have h2 : (N₂ : ℝ) ≤ (h : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq1)]
        have : N₂ * q ≤ h := by rw [mul_comm]; exact hqN₂.le
        exact_mod_cast this
      have hqR : (q : ℝ) = (s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by dsimp [q]; push_cast; rfl
      rw [← hqR]
      exact (Nat.cast_le.mpr h1).trans h2
    have hdiv_le : ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t ≤
        ((h : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t :=
      div_le_div_of_nonneg_right hN2_le (Real.rpow_nonneg hL_nn A_t)
    linarith
  -- Sum hper over s, d₁, d₂
  have hsum_tri := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₁ hd₁ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d₂ hd₂ => hper s hs d₁ hd₁ d₂ hd₂)))
  simp_rw [Finset.sum_add_distrib] at hsum_tri
  have hpart1 :
      (∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ((h : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t) ≤
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t := by
    have hfac :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ((h : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t) =
        ((h : ℝ) / L ^ A_t) *
          (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
          (∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₁ : ℝ)) *
          (∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ)) := by
      calc ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              ((h : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t
          = ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              (((h : ℝ) / L ^ A_t) * ((1 : ℝ) / (s : ℝ)) * ((1 : ℝ) / (d₁ : ℝ))) *
                ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ) :=
            sum_congr rfl fun s _ => sum_congr rfl fun d₁ _ => by
              rw [Finset.mul_sum]; exact sum_congr rfl fun d₂ _ => by ring
        _ = ∑ s ∈ (Icc 1 S₀).filter isGoodS,
              (((h : ℝ) / L ^ A_t) * ((1 : ℝ) / (s : ℝ)) *
                ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₁ : ℝ)) *
                ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ) :=
            sum_congr rfl fun s _ => by
              rw [← Finset.sum_mul]; congr 1
              rw [Finset.mul_sum]
        _ = _ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
            rw [Finset.mul_sum]
    rw [hfac]
    have hharm : ∀ N : ℕ, 1 ≤ N → N ≤ H → ∀ P : ℕ → Prop, [DecidablePred P] →
        ∑ n ∈ (Icc 1 N).filter P, (1 : ℝ) / (n : ℝ) ≤ 1 + L := fun N hN1 hNH P _ => by
      calc ∑ n ∈ (Icc 1 N).filter P, (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ ≤ 1 + Real.log (N : ℝ) := ChowlaCore.harmonic_sum_le N hN1
        _ ≤ 1 + L := by
            have := Real.log_le_log (Nat.cast_pos.mpr hN1) (by exact_mod_cast hNH : (N : ℝ) ≤ (H : ℝ))
            linarith
    have h1 := hharm S₀ hS₀ hS₀_le_H isGoodS
    have h2 := hharm W hW hW_le_H (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)
    have hprod_le3 :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
        (∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₁ : ℝ)) *
        (∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ)) ≤
        (1 + L) ^ 3 := by
      have hnn : ∀ S : Finset ℕ, 0 ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := fun S => sum_nonneg fun _ _ => by positivity
      calc _ ≤ ((1 + L) * (1 + L)) * (1 + L) :=
            mul_le_mul (mul_le_mul h1 h2 (hnn _) (by positivity)) h2 (hnn _) (by positivity)
        _ = (1 + L) ^ 3 := by ring
    calc ((h : ℝ) / L ^ A_t) * _ * _ * _
        = ((h : ℝ) / L ^ A_t) * ((∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
            (∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₁ : ℝ)) *
            (∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ))) := by ring
      _ ≤ ((h : ℝ) / L ^ A_t) * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_left hprod_le3 (div_nonneg (Nat.cast_nonneg h) (Real.rpow_nonneg hL_nn A_t))
      _ = (h : ℝ) * (1 + L) ^ 3 / L ^ A_t := by ring
  have hpart2 :
      (∑ _s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ _d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        ∑ _d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (h : ℝ) ^ (85 / 100 : ℝ)) ≤
      (h : ℝ) ^ (91 / 100 : ℝ) := by
    simp only [sum_const, nsmul_eq_mul]
    have hc1 : (((Icc 1 S₀).filter isGoodS).card : ℝ) ≤ (S₀ : ℝ) := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hc2 : (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hprod_c :
        (((Icc 1 S₀).filter isGoodS).card : ℝ) *
        ((((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ) *
          (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ)) ≤
        ((S₀ * W * W : ℕ) : ℝ) := by
      push_cast
      calc _ ≤ (S₀ : ℝ) * ((W : ℝ) * (W : ℝ)) :=
            mul_le_mul hc1 (mul_le_mul hc2 hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity) (Nat.cast_nonneg _)
        _ = (S₀ : ℝ) * (W : ℝ) * (W : ℝ) := by ring
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    calc _ = ((((Icc 1 S₀).filter isGoodS).card : ℝ) *
              ((((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ) *
                (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ))) *
              (h : ℝ) ^ (85 / 100 : ℝ) := by ring
      _ ≤ ((S₀ * W * W : ℕ) : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_c (by positivity)
      _ ≤ (h : ℝ) ^ (3 / 50 : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = (h : ℝ) ^ (91 / 100 : ℝ) := by rw [← Real.rpow_add hhpos]; congr 1; norm_num
  linarith

end
end ChowlaTop

-- ==================== chowla_top_part5.lean ====================
-- Part 5 of ChowlaTop: divisor_truncation_bound, typeII_bottom_remainder_bound,
-- and typeII_total_bound.

namespace ChowlaTop

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical

noncomputable section

/-! ### Part 4B: Global divisor-truncation bound & bottom-remainder Type I bound -/

/-- Global divisor truncation via `sum_divisors_card_cube_le`: for ANY subset `S` of pairs
`(m, n)` with `1 ≤ m`, `1 ≤ n`, `m * n < h`, the terms with `T < n.divisors.card` contribute
at most `h * (1 + log h)^7 / T`. -/
lemma divisor_truncation_bound {h T : ℕ} (hh : 1 ≤ h) (hT : 1 ≤ T)
    (S : Finset (ℕ × ℕ)) (hS : ∀ mn ∈ S, 1 ≤ mn.1 ∧ 1 ≤ mn.2 ∧ mn.1 * mn.2 < h)
    (α β F : ℕ → ℝ)
    (hα : ∀ m, |α m| ≤ 1) (hβ : ∀ n, |β n| ≤ (n.divisors.card : ℝ)) (hF : ∀ v, |F v| ≤ 1) :
    |∑ mn ∈ S, if T < mn.2.divisors.card then α mn.1 * β mn.2 * F (h - mn.1 * mn.2) else 0| ≤
      (h : ℝ) * (1 + Real.log (h : ℝ)) ^ 7 / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have htri :
      |∑ mn ∈ S, if T < mn.2.divisors.card then α mn.1 * β mn.2 * F (h - mn.1 * mn.2) else 0| ≤
      ∑ mn ∈ S, if T < mn.2.divisors.card then (mn.2.divisors.card : ℝ) else 0 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun mn _ => ?_)
    split_ifs with hc
    · rw [abs_mul, abs_mul]
      have h1 := hα mn.1; have h2 := hβ mn.2; have h3 := hF (h - mn.1 * mn.2)
      have h12 : |α mn.1| * |β mn.2| ≤ (mn.2.divisors.card : ℝ) := by
        calc |α mn.1| * |β mn.2| ≤ 1 * (mn.2.divisors.card : ℝ) :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = (mn.2.divisors.card : ℝ) := one_mul _
      calc |α mn.1| * |β mn.2| * |F (h - mn.1 * mn.2)|
          ≤ (mn.2.divisors.card : ℝ) * 1 :=
            mul_le_mul h12 h3 (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (mn.2.divisors.card : ℝ) := mul_one _
    · rw [abs_zero]
  refine htri.trans ?_
  -- Group by product r = mn.1 * mn.2 ∈ Icc 1 h
  have hfib : (∑ mn ∈ S, if T < mn.2.divisors.card then (mn.2.divisors.card : ℝ) else 0) =
      ∑ r ∈ Icc 1 h,
        ∑ mn ∈ S.filter (fun mn => mn.1 * mn.2 = r),
          if T < mn.2.divisors.card then (mn.2.divisors.card : ℝ) else 0 :=
    (Finset.sum_fiberwise_of_maps_to
      (fun mn hmn => mem_Icc.mpr ⟨Nat.mul_pos (hS mn hmn).1 (hS mn hmn).2.1, (hS mn hmn).2.2.le⟩) _).symm
  rw [hfib]
  have hper_r : ∀ r ∈ Icc 1 h,
      (∑ mn ∈ S.filter (fun mn => mn.1 * mn.2 = r),
        if T < mn.2.divisors.card then (mn.2.divisors.card : ℝ) else 0) ≤
      (r.divisors.card : ℝ) ^ 3 / (T : ℝ) := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hcard_fib : (S.filter (fun mn => mn.1 * mn.2 = r)).card ≤ r.divisors.card := by
      have hmaps : ∀ mn ∈ S.filter (fun mn => mn.1 * mn.2 = r), mn.2 ∈ r.divisors := fun mn hmn =>
        Nat.mem_divisors.mpr ⟨⟨mn.1, (mem_filter.mp hmn).2.symm.trans (mul_comm mn.1 mn.2)⟩, by omega⟩
      have hinj : Set.InjOn (fun mn : ℕ × ℕ => mn.2) ((S.filter (fun mn => mn.1 * mn.2 = r)) : Set (ℕ × ℕ)) := by
        intro a ha b hb heq
        have ha_eq := (mem_filter.mp ha).2
        have hb_eq := (mem_filter.mp hb).2
        have ha2 : 0 < a.2 := (hS a (mem_filter.mp ha).1).2.1
        have h1 : a.1 = b.1 := by
          dsimp only at heq
          exact mul_right_cancel₀ ha2.ne' (ha_eq.trans (hb_eq.symm.trans (by rw [heq])))
        exact Prod.ext h1 heq
      exact Finset.card_le_card_of_injOn _ hmaps hinj
    have hterm : ∀ mn ∈ S.filter (fun mn => mn.1 * mn.2 = r),
        (if T < mn.2.divisors.card then (mn.2.divisors.card : ℝ) else 0) ≤
          (r.divisors.card : ℝ) ^ 2 / (T : ℝ) := by
      intro mn hmn
      have hdvd : mn.2 ∣ r := ⟨mn.1, (mem_filter.mp hmn).2.symm.trans (mul_comm mn.1 mn.2)⟩
      have hsub : mn.2.divisors ⊆ r.divisors := Nat.divisors_subset_of_dvd (by omega) hdvd
      have hd_le : (mn.2.divisors.card : ℝ) ≤ (r.divisors.card : ℝ) := by exact_mod_cast card_le_card hsub
      split_ifs with hc
      · have hT_lt : (T : ℝ) ≤ (r.divisors.card : ℝ) := by
          have : (T : ℝ) ≤ (mn.2.divisors.card : ℝ) := by exact_mod_cast hc.le
          linarith
        rw [le_div_iff₀ hTpos]
        calc (mn.2.divisors.card : ℝ) * (T : ℝ) ≤ (r.divisors.card : ℝ) * (r.divisors.card : ℝ) :=
              mul_le_mul hd_le hT_lt hTpos.le (Nat.cast_nonneg _)
          _ = (r.divisors.card : ℝ) ^ 2 := (sq _).symm
      · positivity
    calc ∑ mn ∈ S.filter (fun mn => mn.1 * mn.2 = r), _
        ≤ ∑ _mn ∈ S.filter (fun mn => mn.1 * mn.2 = r), ((r.divisors.card : ℝ) ^ 2 / (T : ℝ)) :=
          sum_le_sum hterm
      _ = ((S.filter (fun mn => mn.1 * mn.2 = r)).card : ℝ) * ((r.divisors.card : ℝ) ^ 2 / (T : ℝ)) := by simp
      _ ≤ (r.divisors.card : ℝ) * ((r.divisors.card : ℝ) ^ 2 / (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
      _ = (r.divisors.card : ℝ) ^ 3 / (T : ℝ) := by ring
  calc ∑ r ∈ Icc 1 h, _ ≤ ∑ r ∈ Icc 1 h, ((r.divisors.card : ℝ) ^ 3 / (T : ℝ)) := sum_le_sum hper_r
    _ = (∑ r ∈ Icc 1 h, (r.divisors.card : ℝ) ^ 3) / (T : ℝ) := (Finset.sum_div _ _ _).symm
    _ ≤ ((h : ℝ) * (1 + Real.log (h : ℝ)) ^ 7) / (T : ℝ) :=
        div_le_div_of_nonneg_right (ChowlaCore.sum_divisors_card_cube_le h hh) hTpos.le

set_option maxHeartbeats 800000 in
/-- Type I bound on the bottom dyadic remainder `∑ b < K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b`
with `uT b < 2 * W` and `uT b * pt (b + 1) < h`, using exact telescoping over `b < K` so the
main term picks up ZERO factor of `K`! -/
lemma typeII_bottom_remainder_bound {ε A_t κ : ℝ} {H h z S₀ W K k : ℕ}
    (hH : 16 ≤ H) (hh : 1 ≤ h) (hS₀ : 1 ≤ S₀) (hW : 1 ≤ W) (hκ : 0 ≤ κ)
    (hL_pos : 0 < Real.log (H : ℝ)) (hS₀_le_H : S₀ ≤ H) (h2W_le_H : 2 * W ≤ H)
    (hprod_le : (((2 * W) * S₀ * W : ℕ) : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ))
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (J Avoid : Finset ℕ) (hJsub : J ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hJcard : J.card = 3 * k) (hAvoid : Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (uT : ℕ → ℕ) (huT_lt : ∀ b < K, uT b < 2 * W)
    (huT_prod : ∀ b < K, uT b * ChowlaBoxRamare.geomPt W κ (b + 1) < h)
    (hTypeI :
      let L : ℝ := Real.log (H : ℝ)
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < h →
        |∑ r ∈ Ioc N₁ N₂,
          if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * r) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * r)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * r)))
          then (moebius (h - q * r) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (h : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (H : ℝ)
    let pt := ChowlaBoxRamare.geomPt W κ
    let Ibox := fun b => (Ioc (pt b) (pt (b + 1))).filter (fun n => n ≤ h)
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
    let β_raw : ℕ → ℝ := fun n =>
      if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
        (moebius (ChowlaCore.smoothPart z n) : ℝ) *
          (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
      else 0
    let F_J : ℕ → ℝ := fun v =>
      if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then (moebius v : ℝ) else 0
    |∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (h - m * n)| ≤
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) := by
  intro L pt Ibox isGoodS α₀ β_raw F_J
  set P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  have hL_nn : 0 ≤ L := hL_pos.le
  have hrough_iff : ∀ r : ℕ, 1 ≤ r → r.Coprime h →
      (ChowlaCore.isRough z r ↔ ∀ p ∈ P₁, ¬ p ∣ r) := by
    intro r hr1 hrcop
    constructor
    · intro hr p hp hpr
      rcases mem_filter.mp hp with ⟨hI, hprime, _⟩
      have hgt := hr.2 p (Nat.mem_primeFactors.mpr ⟨hprime, hpr, by omega⟩)
      have hle := (mem_Icc.mp hI).2; omega
    · intro hall
      refine ⟨hr1, fun p hp => ?_⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpr := Nat.dvd_of_mem_primeFactors hp
      by_contra hle; push Not at hle
      exact hall p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime, hrcop.coprime_dvd_left hpr⟩) hpr
  -- Expand each fixed b ∈ range K and m ∈ Ioc W (uT b): rewrite ∑ n ∈ Ibox b as ∑ s, ∑ d, ∑ r ∈ Ioc N₁' N₂'
  have hinner_eq : ∀ b ∈ range K, ∀ m ∈ Ioc W (uT b),
      (∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (h - m * n)) =
      -(α₀ m *
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (moebius s : ℝ) * (moebius d : ℝ) *
            let N₂' := min (pt (b + 1)) h / (s * d)
            let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
            ∑ r ∈ Ioc N₁' N₂',
              if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - (m * s * d) * r) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)))
              then (moebius (h - (m * s * d) * r) : ℝ) else 0) := by
    intro b _ m _
    have hpull : (∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (h - m * n)) =
        α₀ m * ∑ n ∈ Ibox b, β_raw n * F_J (h - m * n) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun n _ => by ring
    rw [hpull, ← mul_neg]; congr 1
    -- Bijection between {(n, d) : n ∈ Ibox b, ..., d ∣ roughPart z n, d ≤ W} and {(s, d, r) : ...}
    let Lset : Finset (ℕ × ℕ) :=
      ((Ibox b).filter (fun n => n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n)).biUnion
        fun n => ((ChowlaCore.roughPart z n).divisors.filter (fun d => d ≤ W)).image fun d => (n, d)
    let Rset : Finset (ℕ × ℕ × ℕ) :=
      ((Icc 1 S₀).filter isGoodS).biUnion fun s =>
        ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).biUnion fun d =>
          let N₂' := min (pt (b + 1)) h / (s * d)
          let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
          ((Ioc N₁' N₂').filter (fun r => r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r))).image fun r => (s, d, r)
    have hL : (∑ n ∈ Ibox b, β_raw n * F_J (h - m * n)) =
        -(∑ x ∈ Lset, (moebius (ChowlaCore.smoothPart z x.1) : ℝ) * (moebius x.2 : ℝ) * F_J (h - m * x.1)) := by
      dsimp only [Lset, β_raw]
      have hite_mul : ∀ n : ℕ,
          (if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
              (moebius (ChowlaCore.smoothPart z n) : ℝ) *
                -(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0)
            else 0) * F_J (h - m * n) =
          if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
              ((moebius (ChowlaCore.smoothPart z n) : ℝ) *
                -(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0)) * F_J (h - m * n)
            else 0 := fun n => by split_ifs <;> ring
      simp_rw [hite_mul]
      rw [← Finset.sum_filter, Finset.sum_biUnion, ← Finset.sum_neg_distrib]
      · refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_image (fun a _ c _ h => by injection h)]
        rw [mul_neg, neg_mul, ← Finset.sum_neg_distrib]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        have hite_d : ∀ d : ℕ,
            -((moebius (ChowlaCore.smoothPart z n) : ℝ) * (if d ≤ W then (moebius d : ℝ) else 0) * F_J (h - m * n)) =
            if d ≤ W then -((moebius (ChowlaCore.smoothPart z n) : ℝ) * (moebius d : ℝ) * F_J (h - m * n)) else 0 :=
          fun d => by split_ifs <;> ring
        simp_rw [hite_d]
        rw [← Finset.sum_filter]
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    have hR :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (moebius s : ℝ) * (moebius d : ℝ) *
              let N₂' := min (pt (b + 1)) h / (s * d)
              let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
              ∑ r ∈ Ioc N₁' N₂',
                if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - (m * s * d) * r) ∧
                   ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)) ∧
                    (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)))
                then (moebius (h - (m * s * d) * r) : ℝ) else 0) =
        ∑ y ∈ Rset, (moebius y.1 : ℝ) * (moebius y.2.1 : ℝ) * F_J (h - m * (y.1 * y.2.1 * y.2.2)) := by
      dsimp only [Rset]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_biUnion]
        · refine sum_congr rfl fun d _ => ?_
          rw [Finset.sum_image (fun a _ c _ h => by injection h with _ h1; injection h1)]
          rw [Finset.sum_filter, Finset.mul_sum]
          refine sum_congr rfl fun r _ => ?_
          have hmul : (m * s * d) * r = m * (s * d * r) := by ring
          rw [hmul]; dsimp only [F_J]
          by_cases h1 : r.Coprime h ∧ ∀ p ∈ P₁, ¬ p ∣ r
          · rw [if_pos h1]
            by_cases h2 : (∀ p ∈ g_sm, ¬ p ∣ h - m * (s * d * r)) ∧
                ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - m * (s * d * r))) ∧
                 (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - m * (s * d * r))))
            · rw [if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩, if_pos h2]
            · rw [if_neg (fun hc => h2 ⟨hc.2.2.1, hc.2.2.2⟩), if_neg h2]
          · rw [if_neg (fun hc => h1 ⟨hc.1, hc.2.1⟩), if_neg h1]; ring
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
          rcases mem_image.mp hy1 with ⟨_, _, rfl⟩; rcases mem_image.mp hy2 with ⟨_, _, h⟩
          injection h with _ h1; injection h1 with h2 _; exact hne h2.symm
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases mem_biUnion.mp hy1 with ⟨_, _, hy1'⟩; rcases mem_image.mp hy1' with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩; rcases mem_image.mp hy2' with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    -- Cleanly fix the filter-inner term equality in hR above via direct rewrite before biUnion
    rw [hL, hR]; congr 1
    refine Finset.sum_nbij'
      (fun x => (ChowlaCore.smoothPart z x.1, x.2, ChowlaCore.roughPart z x.1 / x.2))
      (fun y => (y.1 * y.2.1 * y.2.2, y.2.1))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n, hn, hx1⟩
      rcases mem_image.mp hx1 with ⟨d, hd, rfl⟩
      rcases mem_filter.mp hn with ⟨hnBox, hn_cop, hs_good, hr_gt⟩
      rcases mem_filter.mp hnBox with ⟨hnI, hnh⟩
      rcases mem_Ioc.mp hnI with ⟨hpt_lt, hpt_le⟩
      rcases mem_filter.mp hd with ⟨hd_div, hd_W⟩
      have hn1 : 1 ≤ n := by
        have : W ≤ pt b := (ChowlaBoxRamare.geomPt_zero W κ).symm.le.trans (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le b))
        omega
      set s := ChowlaCore.smoothPart z n; set k0 := ChowlaCore.roughPart z n
      have hsk : s * k0 = n := ChowlaCore.smoothPart_mul_roughPart z n hn1
      have hs_sm := hs_good.1; have hk0_rg := ChowlaCore.roughPart_isRough z n
      have hd_k : d ∣ k0 := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_k hk0_rg.1
      set r := k0 / d
      have hdr : d * r = k0 := Nat.mul_div_cancel' hd_k
      have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hk0_rg.1 hd_k) hd_pos
      have hd_rg : ChowlaCore.isRough z d := ⟨hd_pos, fun p hp =>
        hk0_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd_k, by have := hk0_rg.1; omega⟩)⟩
      have hr_rg : ChowlaCore.isRough z r := ⟨hr_pos, fun p hp =>
        hk0_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd hd_k), by have := hk0_rg.1; omega⟩)⟩
      have hn_eq : (s * d) * r = n := by calc (s * d) * r = s * (d * r) := by ring
        _ = s * k0 := by rw [hdr]
        _ = n := hsk
      have hr_cop : r.Coprime h := hn_cop.coprime_dvd_left ⟨s * d, by rw [mul_comm, hn_eq]⟩
      have hd_n : d * (s * r) = n := by calc d * (s * r) = (s * d) * r := by ring
        _ = n := hn_eq
      have hd_cop : d.Coprime h := hn_cop.coprime_dvd_left ⟨s * r, hd_n.symm⟩
      have hr_le : r ≤ min (pt (b + 1)) h / (s * d) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos hs_sm.1 hd_pos)]
        rw [mul_comm, hn_eq]; exact le_min hpt_le hnh
      have hr_gt1 : W / d < r := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hdr]; exact hr_gt)
      have hr_gt2 : pt b / (s * d) < r := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hs_sm.1 hd_pos)).mpr (by rw [mul_comm, hn_eq]; exact hpt_lt)
      dsimp only [Rset]
      refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs_sm.1, hs_good.2.1⟩, hs_good⟩,
        mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_W⟩, hd_cop, hd_rg⟩,
        mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hr_le⟩,
          hr_cop, (hrough_iff r hr_pos hr_cop).mp hr_rg⟩, rfl⟩⟩⟩
    · -- Backward map
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d, hd, hy2⟩
      rcases mem_image.mp hy2 with ⟨r, hr, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_good⟩
      rcases mem_filter.mp hd with ⟨hdI, hd_cop, hd_rg⟩
      rcases mem_filter.mp hr with ⟨hrI, hr_cop, hr_P1⟩
      have hr1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hrI).1)
      have hr_rg := (hrough_iff r hr1 hr_cop).mpr hr_P1
      have hdr_rg : ChowlaCore.isRough z (d * r) := by
        refine ⟨Nat.mul_pos hd_rg.1 hr1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
        · exact hd_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hd_rg.1; omega⟩)
        · exact hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_good.1 hdr_rg
      have hn_eq : s * d * r = s * (d * r) := by ring
      have hr_gt_min := (mem_Ioc.mp hrI).1
      have hr_le_top := (mem_Ioc.mp hrI).2
      have hmax_lt : max (W / d) (pt b / (s * d)) < r := by omega
      have hdr_gt : W < d * r := by
        have := (Nat.div_lt_iff_lt_mul hd_rg.1).mp ((le_max_left _ _).trans_lt hmax_lt)
        linarith
      have hpt_lt : pt b < s * d * r := by
        have := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hs_good.1.1 hd_rg.1)).mp ((le_max_right _ _).trans_lt hmax_lt)
        linarith
      have hpt_le_min : s * d * r ≤ min (pt (b + 1)) h := by
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos hs_good.1.1 hd_rg.1)).mp hr_le_top
        linarith
      dsimp only [Lset]
      refine mem_biUnion.mpr ⟨s * d * r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpt_lt, hpt_le_min.trans (min_le_left _ _)⟩,
          hpt_le_min.trans (min_le_right _ _)⟩, (hs_good.2.2.1.mul_left hd_cop).mul_left hr_cop,
          by rw [hn_eq, huniq.1]; exact hs_good, by rw [hn_eq, huniq.2]; exact hdr_gt⟩, ?_⟩
      rw [hn_eq, huniq.2]
      exact mem_image.mpr ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d r, (Nat.mul_pos hd_rg.1 hr1).ne'⟩,
        (mem_Icc.mp hdI).2⟩, rfl⟩
    · -- Left inverse
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n, hn, hx1⟩
      rcases mem_image.mp hx1 with ⟨d, hd, rfl⟩
      have hn1 : 1 ≤ n := by
        have h1 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        have : W ≤ pt b := (ChowlaBoxRamare.geomPt_zero W κ).symm.le.trans (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le b))
        omega
      have hd_k : d ∣ ChowlaCore.roughPart z n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hmul : ChowlaCore.smoothPart z n * d * (ChowlaCore.roughPart z n / d) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hd_k, ChowlaCore.smoothPart_mul_roughPart z n hn1]
      simp only [hmul]
    · -- Right inverse
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d, hd, hy2⟩
      rcases mem_image.mp hy2 with ⟨r, hr, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_good⟩
      rcases mem_filter.mp hd with ⟨_, _, hd_rg⟩
      rcases mem_filter.mp hr with ⟨hrI, hr_cop, hr_P1⟩
      have hr1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hrI).1)
      have hr_rg := (hrough_iff r hr1 hr_cop).mpr hr_P1
      have hdr_rg : ChowlaCore.isRough z (d * r) := by
        refine ⟨Nat.mul_pos hd_rg.1 hr1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
        · exact hd_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hd_rg.1; omega⟩)
        · exact hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_good.1 hdr_rg
      have hn_eq : s * d * r = s * (d * r) := by ring
      simp only [hn_eq, huniq.1, huniq.2, Nat.mul_div_cancel_left r hd_rg.1]
    · -- Term equality
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n, hn, hx1⟩
      rcases mem_image.mp hx1 with ⟨d, hd, rfl⟩
      have hn1 : 1 ≤ n := by
        have h1 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        have : W ≤ pt b := (ChowlaBoxRamare.geomPt_zero W κ).symm.le.trans (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le b))
        omega
      have hd_k : d ∣ ChowlaCore.roughPart z n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hmul : ChowlaCore.smoothPart z n * d * (ChowlaCore.roughPart z n / d) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hd_k, ChowlaCore.smoothPart_mul_roughPart z n hn1]
      simp only [hmul]
  -- Now swap sums: outer m ∈ Ioc W (2*W), s, d, inner b ∈ range K with m ≤ uT b
  have hrewrite :
      (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (h - m * n)) =
      -(∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (moebius m : ℝ) * (moebius s : ℝ) * (moebius d : ℝ) *
            ∑ b ∈ (range K).filter (fun b => m ≤ uT b),
              let N₂' := min (pt (b + 1)) h / (s * d)
              let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
              ∑ r ∈ Ioc N₁' N₂',
                if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - (m * s * d) * r) ∧
                   ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)) ∧
                    (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)))
                then (moebius (h - (m * s * d) * r) : ℝ) else 0) := by
    rw [sum_congr rfl fun b hb => sum_congr rfl fun m hm => hinner_eq b hb m hm]
    simp_rw [Finset.sum_neg_distrib]
    congr 1
    -- Extend m ∈ Ioc W (uT b) to m ∈ Ioc W (2 * W) with indicator m ≤ uT b
    have hext : ∀ b ∈ range K,
        (∑ m ∈ Ioc W (uT b), α₀ m *
          ∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (moebius s : ℝ) * (moebius d : ℝ) *
              let N₂' := min (pt (b + 1)) h / (s * d)
              let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
              ∑ r ∈ Ioc N₁' N₂',
                if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - (m * s * d) * r) ∧
                   ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)) ∧
                    (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)))
                then (moebius (h - (m * s * d) * r) : ℝ) else 0) =
        ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
          if m ≤ uT b then
            ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              (moebius m : ℝ) * (moebius s : ℝ) * (moebius d : ℝ) *
                let N₂' := min (pt (b + 1)) h / (s * d)
                let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
                ∑ r ∈ Ioc N₁' N₂',
                  if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - (m * s * d) * r) ∧
                     ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)) ∧
                      (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)))
                  then (moebius (h - (m * s * d) * r) : ℝ) else 0
          else 0 := by
      intro b hb
      have hsub : Ioc W (uT b) ⊆ Ioc W (2 * W) := fun m hm =>
        mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans (huT_lt b (mem_range.mp hb)).le⟩
      rw [Finset.sum_filter]
      rw [← Finset.sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        have hle : m ≤ uT b := (mem_Ioc.mp hm).2
        dsimp only [α₀]
        by_cases hc : m.Coprime h ∧ ChowlaCore.isRough z m
        · rw [if_pos hc, if_pos hc, if_pos hle, Finset.mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun d _ => by ring
        · simp [hc]
      · intro m hm hnot
        have hgt : ¬ m ≤ uT b := by simp only [mem_Ioc] at hm hnot; omega
        simp [hgt]
    rw [sum_congr rfl hext, Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter]
    have hsw : ∀ (G : ℕ → ℕ → ℕ → ℝ),
        (∑ b ∈ (range K).filter (fun b => m ≤ uT b),
          ∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), G b s d) =
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ b ∈ (range K).filter (fun b => m ≤ uT b), G b s d := by
      intro G; rw [Finset.sum_comm]; refine sum_congr rfl fun s _ => Finset.sum_comm
    rw [hsw]
    refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  -- Bound each (m, s, d) using hTypeI + exact telescoping in b!
  rw [hrewrite, abs_neg]
  have hper_msd :
      ∀ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
      ∀ s ∈ (Icc 1 S₀).filter isGoodS,
      ∀ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        |(moebius m : ℝ) * (moebius s : ℝ) * (moebius d : ℝ) *
          ∑ b ∈ (range K).filter (fun b => m ≤ uT b),
            let N₂' := min (pt (b + 1)) h / (s * d)
            let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
            ∑ r ∈ Ioc N₁' N₂',
              if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - (m * s * d) * r) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - (m * s * d) * r)))
              then (moebius (h - (m * s * d) * r) : ℝ) else 0| ≤
          ((h : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t + (K : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ) := by
    intro m hm s hs d hd
    rcases mem_filter.mp hm with ⟨hmI, hm_cop, hm_rg⟩
    rcases mem_filter.mp hs with ⟨hsI, hs_sm, _, hs_cop, _, _⟩
    rcases mem_filter.mp hd with ⟨hdI, hd_cop, hd_rg⟩
    have hμ1 : |(moebius m : ℝ) * (moebius s : ℝ) * (moebius d : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have a1 : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      have a2 : |(moebius s : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
      have a3 : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have h12 : |(moebius m : ℝ)| * |(moebius s : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (moebius m : ℝ), abs_nonneg (moebius s : ℝ)]
      nlinarith [abs_nonneg (moebius d : ℝ), mul_nonneg (abs_nonneg (moebius m : ℝ)) (abs_nonneg (moebius s : ℝ))]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hμ1 (abs_nonneg _)).trans ?_
    rw [one_mul]
    set q := m * s * d
    have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hm_rg.1 hs_sm.1) hd_rg.1
    have hq_cop : q.Coprime h := (hm_cop.mul_left hs_cop).mul_left hd_cop
    have hq_le : (q : ℝ) ≤ (h : ℝ) ^ (3 / 50 : ℝ) := by
      have hnat : q ≤ (2 * W) * S₀ * W :=
        Nat.mul_le_mul (Nat.mul_le_mul (mem_Ioc.mp hmI).2 (mem_Icc.mp hsI).2) (mem_Icc.mp hdI).2
      exact (Nat.cast_le.mpr hnat).trans hprod_le
    -- Apply hTypeI per b
    have hper_b : ∀ b ∈ (range K).filter (fun b => m ≤ uT b),
        |let N₂' := min (pt (b + 1)) h / (s * d)
         let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
         ∑ r ∈ Ioc N₁' N₂',
           if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ h - q * r) ∧
              ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (h - q * r)) ∧
               (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (h - q * r)))
           then (moebius (h - q * r) : ℝ) else 0| ≤
        (((min (pt (b + 1)) ((h - 1) / m) / (s * d) - min (pt b) ((h - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t +
          (h : ℝ) ^ (85 / 100 : ℝ) := by
      intro b hb
      rcases mem_filter.mp hb with ⟨hbK, hmu⟩
      set N₂' := min (pt (b + 1)) h / (s * d)
      set N₁' := min (max (W / d) (pt b / (s * d))) N₂'
      have hprod_lt : m * pt (b + 1) < h :=
        (Nat.mul_le_mul_right _ hmu).trans_lt (huT_prod b (mem_range.mp hbK))
      have hqN₂ : q * N₂' < h := by
        have h1 : (s * d) * N₂' ≤ pt (b + 1) :=
          (Nat.mul_div_le (min (pt (b + 1)) h) (s * d)).trans (min_le_left _ _)
        calc q * N₂' = m * ((s * d) * N₂') := by dsimp [q]; ring
          _ ≤ m * pt (b + 1) := Nat.mul_le_mul_left m h1
          _ < h := hprod_lt
      have hbd := hTypeI q N₁' N₂' hq1 hq_cop hq_le (min_le_right _ _) hqN₂
      have hpt1_le : pt (b + 1) ≤ (h - 1) / m := by
        rw [Nat.le_div_iff_mul_le hm_rg.1]; rw [mul_comm]; omega
      have hpt0_le : pt b ≤ (h - 1) / m :=
        (ChowlaBoxRamare.geomPt_mono hκ (Nat.le_succ b)).trans hpt1_le
      have hmin1 : min (pt (b + 1)) ((h - 1) / m) = pt (b + 1) := min_eq_left hpt1_le
      have hmin0 : min (pt b) ((h - 1) / m) = pt b := min_eq_left hpt0_le
      have hdiff_le : N₂' - N₁' ≤ min (pt (b + 1)) ((h - 1) / m) / (s * d) - min (pt b) ((h - 1) / m) / (s * d) := by
        rw [hmin1, hmin0]
        have hN₂_le : N₂' ≤ pt (b + 1) / (s * d) := Nat.div_le_div_right (min_le_left _ _)
        by_cases hcmp : max (W / d) (pt b / (s * d)) ≤ N₂'
        · have hN₁_eq : N₁' = max (W / d) (pt b / (s * d)) := min_eq_left hcmp
          have hge : pt b / (s * d) ≤ N₁' := hN₁_eq ▸ le_max_right _ _
          omega
        · have hN₁_eq : N₁' = N₂' := min_eq_right (by omega)
          omega
      have hdiv_le : ((N₂' - N₁' : ℕ) : ℝ) / L ^ A_t ≤
          (((min (pt (b + 1)) ((h - 1) / m) / (s * d) - min (pt b) ((h - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdiff_le) (Real.rpow_nonneg hL_nn A_t)
      linarith
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hper_b).trans ?_)
    rw [Finset.sum_add_distrib]
    have htele :
        (∑ b ∈ (range K).filter (fun b => m ≤ uT b),
          (((min (pt (b + 1)) ((h - 1) / m) / (s * d) - min (pt b) ((h - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t) ≤
        ((h : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun b => (((min (pt (b + 1)) ((h - 1) / m) / (s * d) - min (pt b) ((h - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t)
        (filter_subset (fun b => m ≤ uT b) (range K))
        (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL_nn A_t))
      refine hsub.trans ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hL_nn A_t)
      let a_seq : ℕ → ℕ := fun b => min (pt b) ((h - 1) / m) / (s * d)
      have ha_mono : ∀ b, a_seq b ≤ a_seq (b + 1) := fun b =>
        Nat.div_le_div_right (min_le_min_right _ (ChowlaBoxRamare.geomPt_mono hκ (Nat.le_succ b)))
      have hsum_nat_all : ∀ n : ℕ, ∑ b ∈ range n, (a_seq (b + 1) - a_seq b) = a_seq n - a_seq 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h0n : a_seq 0 ≤ a_seq n :=
            Nat.div_le_div_right (min_le_min_right _ (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le n)))
          have hnn1 := ha_mono n
          omega
      have hsum_nat := hsum_nat_all K
      have hcast_sum : (∑ b ∈ range K, ((a_seq (b + 1) - a_seq b : ℕ) : ℝ)) = ((a_seq K - a_seq 0 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hsum_nat]
      rw [hcast_sum]
      have haK_le : a_seq K ≤ h / q := by
        dsimp [a_seq, q]
        have h1 : min (pt K) ((h - 1) / m) ≤ h / m := (min_le_right _ _).trans (Nat.div_le_div_right (Nat.sub_le h 1))
        calc min (pt K) ((h - 1) / m) / (s * d) ≤ (h / m) / (s * d) := Nat.div_le_div_right h1
          _ = h / (m * (s * d)) := Nat.div_div_eq_div_mul h m (s * d)
          _ = h / (m * s * d) := by rw [mul_assoc]
      have hdiv_q : ((a_seq K - a_seq 0 : ℕ) : ℝ) ≤ (h : ℝ) / (q : ℝ) := by
        have hle : a_seq K - a_seq 0 ≤ h / q := (Nat.sub_le _ _).trans haK_le
        calc ((a_seq K - a_seq 0 : ℕ) : ℝ) ≤ ((h / q : ℕ) : ℝ) := by exact_mod_cast hle
          _ ≤ (h : ℝ) / (q : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hq1)).mpr (by exact_mod_cast Nat.div_mul_le_self h q)
      simpa only [q, Nat.cast_mul] using hdiv_q
    have herr_K :
        (∑ _b ∈ (range K).filter (fun b => m ≤ uT b), (h : ℝ) ^ (85 / 100 : ℝ)) ≤
        (K : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    linarith
  -- Sum hper_msd over m, s, d
  have hsum_all := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => hper_msd m hm s hs d hd)))
  simp_rw [Finset.sum_add_distrib] at hsum_all
  have hpart1 :
      (∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ((h : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t) ≤
      (h : ℝ) * (1 + L) ^ 3 / L ^ A_t := by
    have hfac :
        (∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
          ∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ((h : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t) =
        ((h : ℝ) / L ^ A_t) *
          (∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m), (1 : ℝ) / (m : ℝ)) *
          (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
          (∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ)) := by
      calc ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
            ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              ((h : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t
          = ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
            ∑ s ∈ (Icc 1 S₀).filter isGoodS,
              (((h : ℝ) / L ^ A_t) * ((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (s : ℝ))) *
                ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ) :=
            sum_congr rfl fun m _ => sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; exact sum_congr rfl fun d _ => by ring
        _ = ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
              (((h : ℝ) / L ^ A_t) * ((1 : ℝ) / (m : ℝ)) *
                ∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
                ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ) :=
            sum_congr rfl fun m _ => by
              rw [← Finset.sum_mul]; congr 1
              rw [Finset.mul_sum]
        _ = _ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
            rw [Finset.mul_sum]
    rw [hfac]
    have hharm : ∀ N : ℕ, 1 ≤ N → N ≤ H → ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 1 + L := fun N hN1 hNH S hS => by
      calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
        _ ≤ 1 + Real.log (N : ℝ) := ChowlaCore.harmonic_sum_le N hN1
        _ ≤ 1 + L := by
            have := Real.log_le_log (Nat.cast_pos.mpr hN1) (by exact_mod_cast hNH : (N : ℝ) ≤ (H : ℝ))
            linarith
    have h1 := hharm (2 * W) (by omega) h2W_le_H
      ((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)) (fun m hm => by
      have := mem_Ioc.mp (mem_filter.mp hm).1; exact mem_Icc.mpr ⟨by omega, this.2⟩)
    have h2 := hharm S₀ hS₀ hS₀_le_H ((Icc 1 S₀).filter isGoodS) (filter_subset _ _)
    have h3 := hharm W hW (by omega) ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)) (filter_subset _ _)
    have hnn : ∀ S : Finset ℕ, 0 ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := fun S => sum_nonneg fun _ _ => by positivity
    have hprod3 : _ ≤ (1 + L) ^ 3 :=
      calc _ ≤ ((1 + L) * (1 + L)) * (1 + L) :=
            mul_le_mul (mul_le_mul h1 h2 (hnn _) (by positivity)) h3 (hnn _) (by positivity)
        _ = (1 + L) ^ 3 := by ring
    calc ((h : ℝ) / L ^ A_t) * _ * _ * _
        = ((h : ℝ) / L ^ A_t) * ((∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m), (1 : ℝ) / (m : ℝ)) *
            (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
            (∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ))) := by ring
      _ ≤ ((h : ℝ) / L ^ A_t) * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_left hprod3 (div_nonneg (Nat.cast_nonneg h) (Real.rpow_nonneg hL_nn A_t))
      _ = (h : ℝ) * (1 + L) ^ 3 / L ^ A_t := by ring
  have hpart2 :
      (∑ _m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
        ∑ _s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ _d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (K : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ)) ≤
      (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) := by
    simp only [sum_const, nsmul_eq_mul]
    have hc1 : (((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card : ℝ) ≤ ((2 * W : ℕ) : ℝ) := by
      have hle : ((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card ≤ (Ioc W (2 * W)).card := card_filter_le _ _
      rw [Nat.card_Ioc] at hle
      exact_mod_cast (show ((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card ≤ 2 * W by omega)
    have hc2 : (((Icc 1 S₀).filter isGoodS).card : ℝ) ≤ (S₀ : ℝ) := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hc3 : (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hprod_c :
        (((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card : ℝ) *
        ((((Icc 1 S₀).filter isGoodS).card : ℝ) *
          (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ)) ≤
        (((2 * W) * S₀ * W : ℕ) : ℝ) := by
      push_cast at hc1 ⊢
      calc _ ≤ (2 * (W : ℝ)) * ((S₀ : ℝ) * (W : ℝ)) :=
            mul_le_mul hc1 (mul_le_mul hc2 hc3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity) (by positivity)
        _ = 2 * (W : ℝ) * (S₀ : ℝ) * (W : ℝ) := by ring
    have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    calc _ = (K : ℝ) * (((((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card : ℝ) *
              ((((Icc 1 S₀).filter isGoodS).card : ℝ) *
                (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ))) * (h : ℝ) ^ (85 / 100 : ℝ)) := by ring
      _ ≤ (K : ℝ) * ((((2 * W) * S₀ * W : ℕ) : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_c (by positivity)) (Nat.cast_nonneg K)
      _ ≤ (K : ℝ) * ((h : ℝ) ^ (3 / 50 : ℝ) * (h : ℝ) ^ (85 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (Nat.cast_nonneg K)
      _ = (K : ℝ) * (h : ℝ) ^ (91 / 100 : ℝ) := by rw [← Real.rpow_add hhpos]; congr 2; norm_num
  linarith

end
end ChowlaTop
