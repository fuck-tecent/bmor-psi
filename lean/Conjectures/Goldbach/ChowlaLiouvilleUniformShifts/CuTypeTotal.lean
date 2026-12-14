import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors,
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
revision 7753c16cdc34464a4a1f5045e19d1ca793d57175, ChowlaLiouvilleTop.typeI_total_bound.
The summation endpoint X is separate from the arithmetic shift h.
The shifted argument is the product minus h in the natural numbers.
-/
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

set_option maxHeartbeats 600000 in
lemma typeI_total_bound {ε A_t : ℝ} {H X h z S₀ W k : ℕ}
    (hH : 16 ≤ H) (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hS₀ : 1 ≤ S₀) (hW : 1 ≤ W)
    (hL_pos : 0 < Real.log (H : ℝ)) (hS₀_le_H : S₀ ≤ H) (hW_le_H : W ≤ H)
    (hprod_le : ((S₀ * W * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ))
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (J Avoid : Finset ℕ) (hJsub : J ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hJcard : J.card = 3 * k) (hAvoid : Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hTypeI :
      let L : ℝ := Real.log (H : ℝ)
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < X →
        |∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ q * m - h) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
          then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (X : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (H : ℝ)
    let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let F_J : ℕ → ℝ := fun v =>
      if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then (ArithmeticFunction.liouville v : ℝ) else 0
    |∑ s ∈ (Icc 1 S₀).filter isGoodS,
      ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
      ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        (ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
          ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
            if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
              F_J ((s * d₁ * d₂) * m - h)
            else 0| ≤
      (X : ℝ) * (1 + L) ^ 3 / L ^ A_t + (X : ℝ) ^ (91 / 100 : ℝ) := by
  -- The pool and size assumptions accompany the supplied Type I bound.
  have _setup := And.intro hH (And.intro hh (And.intro hhX
    (And.intro hg_sm (And.intro hJsub (And.intro hJcard hAvoid)))))
  intro L P₁ isGoodS F_J
  have hL_nn : 0 ≤ L := hL_pos.le
  have hper : ∀ s ∈ (Icc 1 S₀).filter isGoodS,
      ∀ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
      ∀ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        |(ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
          ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
            if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
              F_J ((s * d₁ * d₂) * m - h)
            else 0| ≤
          ((X : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t + (X : ℝ) ^ (85 / 100 : ℝ) := by
    intro s hs d₁ hd₁ d₂ hd₂
    rcases mem_filter.mp hs with ⟨hsI, hs_sm, _, hs_cop, _, _⟩
    rcases mem_filter.mp hd₁ with ⟨hd₁I, hd₁_cop, hd₁_rg⟩
    rcases mem_filter.mp hd₂ with ⟨hd₂I, hd₂_cop, hd₂_rg⟩
    have hμ1 : |(ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have a1 : |(ArithmeticFunction.liouville s : ℝ)| ≤ 1 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one s
      have a2 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₁)
      have a3 : |(moebius d₂ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d₂)
      have h12 : |(ArithmeticFunction.liouville s : ℝ)| * |(moebius d₁ : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (ArithmeticFunction.liouville s : ℝ), abs_nonneg (moebius d₁ : ℝ)]
      nlinarith [abs_nonneg (moebius d₂ : ℝ), mul_nonneg (abs_nonneg (ArithmeticFunction.liouville s : ℝ)) (abs_nonneg (moebius d₁ : ℝ))]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hμ1 (abs_nonneg _)).trans ?_
    rw [one_mul]
    set q := s * d₁ * d₂
    set N₂ := (X - 1) / q
    set N₁ := min (W / (d₁ * d₂)) N₂
    have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hs_sm.1 hd₁_rg.1) hd₂_rg.1
    have hq_cop : q.Coprime h := (hs_cop.mul_left hd₁_cop).mul_left hd₂_cop
    have hq_le : (q : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) := by
      have hnat : q ≤ S₀ * W * W := by
        have h1 := (mem_Icc.mp hsI).2; have h2 := (mem_Icc.mp hd₁I).2; have h3 := (mem_Icc.mp hd₂I).2
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      exact (Nat.cast_le.mpr hnat).trans hprod_le
    have hqN₂ : q * N₂ < X := by
      have : q * N₂ ≤ X - 1 := Nat.mul_div_le (X - 1) q
      omega
    have hsum_eq :
        (∑ m ∈ Ioc 0 N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then F_J (q * m - h) else 0) =
        ∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ (∀ p ∈ g_sm, ¬ p ∣ q * m - h) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
          then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0 := by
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
        · by_cases h2 : (∀ p ∈ g_sm, ¬ p ∣ q * m - h) ∧
            ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
             (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
          · rw [ite_eq_left ⟨h1.1, h1.2, hgtW⟩, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]
          · rw [ite_eq_left ⟨h1.1, h1.2, hgtW⟩, ite_eq_right h2, ite_eq_right (fun hc => h2 ⟨hc.2.2.1, hc.2.2.2⟩)]
        · rw [ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1⟩), ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1⟩)]
      · intro m hm hmnot
        have hmle : m ≤ N₁ := by
          simp only [mem_Ioc] at hm hmnot; omega
        have hnW : ¬ W < d₁ * d₂ * m := by
          have h1 : m ≤ W / (d₁ * d₂) := hmle.trans (min_le_left _ _)
          have h2 : d₁ * d₂ * m ≤ W := by
            have := (Nat.le_div_iff_mul_le (Nat.mul_pos hd₁_rg.1 hd₂_rg.1)).mp h1
            linarith
          omega
        exact ite_eq_right fun hc => hnW hc.2.2
    rw [hsum_eq]
    have hbd := hTypeI q N₁ N₂ hq1 hq_cop hq_le (min_le_right _ _) hqN₂
    have hN2_le : ((N₂ - N₁ : ℕ) : ℝ) ≤ (X : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) := by
      have h1 : N₂ - N₁ ≤ N₂ := Nat.sub_le N₂ N₁
      have h2 : (N₂ : ℝ) ≤ (X : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq1)]
        have : N₂ * q ≤ X := by rw [mul_comm]; exact hqN₂.le
        exact_mod_cast this
      have hqR : (q : ℝ) = (s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) := by dsimp [q]; push_cast; rfl
      rw [← hqR]
      exact (Nat.cast_le.mpr h1).trans h2
    have hdiv_le : ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t ≤
        ((X : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t :=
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
          ((X : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t) ≤
      (X : ℝ) * (1 + L) ^ 3 / L ^ A_t := by
    have hfac :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ((X : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t) =
        ((X : ℝ) / L ^ A_t) *
          (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
          (∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₁ : ℝ)) *
          (∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ)) := by
      calc ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              ((X : ℝ) / ((s : ℝ) * (d₁ : ℝ) * (d₂ : ℝ))) / L ^ A_t
          = ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              (((X : ℝ) / L ^ A_t) * ((1 : ℝ) / (s : ℝ)) * ((1 : ℝ) / (d₁ : ℝ))) *
                ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ) :=
            sum_congr rfl fun s _ => sum_congr rfl fun d₁ _ => by
              rw [Finset.mul_sum]; exact sum_congr rfl fun d₂ _ => by ring
        _ = ∑ s ∈ (Icc 1 S₀).filter isGoodS,
              (((X : ℝ) / L ^ A_t) * ((1 : ℝ) / (s : ℝ)) *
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
    calc ((X : ℝ) / L ^ A_t) * _ * _ * _
        = ((X : ℝ) / L ^ A_t) * ((∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
            (∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₁ : ℝ)) *
            (∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d₂ : ℝ))) := by ring
      _ ≤ ((X : ℝ) / L ^ A_t) * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_left hprod_le3 (div_nonneg (Nat.cast_nonneg X) (Real.rpow_nonneg hL_nn A_t))
      _ = (X : ℝ) * (1 + L) ^ 3 / L ^ A_t := by ring
  have hpart2 :
      (∑ _s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ _d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        ∑ _d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (X : ℝ) ^ (85 / 100 : ℝ)) ≤
      (X : ℝ) ^ (91 / 100 : ℝ) := by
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
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    calc _ = ((((Icc 1 S₀).filter isGoodS).card : ℝ) *
              ((((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ) *
                (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ))) *
              (X : ℝ) ^ (85 / 100 : ℝ) := by ring
      _ ≤ ((S₀ * W * W : ℕ) : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_c (by positivity)
      _ ≤ (X : ℝ) ^ (3 / 50 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = (X : ℝ) ^ (91 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
  linarith

end CU
end
