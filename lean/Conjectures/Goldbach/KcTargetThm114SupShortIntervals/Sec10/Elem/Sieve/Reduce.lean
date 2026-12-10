import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.Count

/-! Block (d), KTd: `R_a([x,y]) ≤ L² (2(Z+1) + card good)`, the reduction of the weighted count to
the sieve count of `Count.lean`. -/

namespace KcSec10.SievePair

open Finset

/-- The shift `u = ⌈(N - y)/a⌉`. -/
noncomputable def shiftU (N a : ℕ) (y : ℝ) : ℕ := Nat.ceil (((N : ℝ) - y) / (a : ℝ))

/-- The number of shifts `M = ⌊(N - x)/a⌋ + 1 - u`. -/
noncomputable def shiftM (N a : ℕ) (x y : ℝ) : ℕ :=
  Nat.floor (((N : ℝ) - x) / (a : ℝ)) + 1 - shiftU N a y

lemma rsum_index_facts {N a p : ℕ} {x y : ℝ}
    (hp : p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a))) :
    1 ≤ p ∧ p ≤ N ∧ p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ y ∧ a * ((N - p) / a) = N - p ∧
      ((N - p) / a).Prime := by
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ := hp
  exact ⟨h1, h2, h3, h4, h5, Nat.mul_div_cancel' h6, h7⟩

lemma rsum_le_count (N a : ℕ) (ha : 1 ≤ a) (x y : ℝ) (Z : ℕ) :
    KcThm114.Rsum N a x y ≤ Real.log (N : ℝ) ^ 2 *
      (2 * ((Z : ℝ) + 1) + ((good N a (shiftU N a y) (shiftM N a x y) Z).card : ℝ)) := by
  classical
  set P := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)) with hP
  set u := shiftU N a y
  set M := shiftM N a x y
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  -- each term is at most `L²`
  have hterm : ∀ p ∈ P, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
      Real.log (N : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨h1, h2, _, _, _, _, hq⟩ := rsum_index_facts hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h1
    have hpN : (p : ℝ) ≤ N := by exact_mod_cast h2
    have hq1 : (1 : ℝ) ≤ (((N - p) / a : ℕ) : ℝ) := by exact_mod_cast hq.one_lt.le
    have hqN : (((N - p) / a : ℕ) : ℝ) ≤ N := by
      have : (N - p) / a ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      exact_mod_cast this
    have l1 : Real.log (p : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hpN
    have l2 : Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log (by linarith) hqN
    have l1' : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
    have l2' : 0 ≤ Real.log (((N - p) / a : ℕ) : ℝ) := Real.log_nonneg hq1
    rw [sq]
    exact mul_le_mul l1 l2 l2' (le_trans l1' l1)
  have hsum : KcThm114.Rsum N a x y ≤ (P.card : ℝ) * Real.log (N : ℝ) ^ 2 := by
    have : KcThm114.Rsum N a x y = ∑ p ∈ P, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) :=
      rfl
    rw [this]
    calc _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- splitting the index set
  set P1 := P.filter (fun p => p ≤ Z)
  set P' := P.filter (fun p => ¬ p ≤ Z)
  set P2 := P'.filter (fun p => (N - p) / a ≤ Z)
  set P3 := P'.filter (fun p => ¬ (N - p) / a ≤ Z)
  have hc1 : P1.card + P'.card = P.card := Finset.card_filter_add_card_filter_not _
  have hc2 : P2.card + P3.card = P'.card := Finset.card_filter_add_card_filter_not _
  have hb1 : P1.card ≤ Z + 1 := by
    calc P1.card ≤ (Finset.range (Z + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_range]; omega
      _ = Z + 1 := Finset.card_range _
  have hb2 : P2.card ≤ Z + 1 := by
    calc P2.card ≤ (Finset.range (Z + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun p => (N - p) / a)
          · intro p hp
            try simp only [Finset.mem_coe] at hp ⊢
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_range]; omega
          · intro p₁ hp₁ p₂ hp₂ h
            try simp only [Finset.mem_coe] at hp₁ hp₂
            have f1 := rsum_index_facts (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1
            have f2 := rsum_index_facts (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1
            simp only at h
            have e1 := f1.2.2.2.2.2.1
            have e2 := f2.2.2.2.2.2.1
            rw [h] at e1
            omega
      _ = Z + 1 := Finset.card_range _
  have hb3 : P3.card ≤ (good N a u M Z).card := by
    apply Finset.card_le_card_of_injOn (fun p => (N - p) / a - u)
    · intro p hp
      try simp only [Finset.mem_coe] at hp ⊢
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨hpP, hpZ⟩, hqZ⟩ := hp
      obtain ⟨h1, h2, hpr, hxp, hpy, hdiv, hq⟩ := rsum_index_facts hpP
      set q := (N - p) / a with hqdef
      have hqreal : (a : ℝ) * (q : ℝ) = (N : ℝ) - (p : ℝ) := by
        have : ((a * q : ℕ) : ℝ) = ((N - p : ℕ) : ℝ) := by rw [hdiv]
        rw [Nat.cast_mul, Nat.cast_sub h2] at this
        exact this
      have hu : u ≤ q := by
        apply Nat.ceil_le.mpr
        rw [div_le_iff₀ ha0]
        linarith
      have hfl : q ≤ Nat.floor (((N : ℝ) - x) / (a : ℝ)) := by
        apply Nat.le_floor
        rw [le_div_iff₀ ha0]
        linarith
      have hqu : q - u + u = q := Nat.sub_add_cancel hu
      rw [good, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · show q - u < shiftM N a x y
        unfold shiftM
        omega
      · rw [hqu]
        have hNaq : N - a * q = p := by omega
        rw [hNaq]
        exact ⟨hq, by omega, by omega, hpr, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ h
      try simp only [Finset.mem_coe] at hp₁ hp₂
      rw [Finset.mem_filter, Finset.mem_filter] at hp₁ hp₂
      have f1 := rsum_index_facts hp₁.1.1
      have f2 := rsum_index_facts hp₂.1.1
      have u1 : u ≤ (N - p₁) / a := by
        apply Nat.ceil_le.mpr
        rw [div_le_iff₀ ha0]
        have : ((a * ((N - p₁) / a) : ℕ) : ℝ) = ((N - p₁ : ℕ) : ℝ) := by rw [f1.2.2.2.2.2.1]
        rw [Nat.cast_mul, Nat.cast_sub f1.2.1] at this
        linarith [f1.2.2.2.2.1]
      have u2 : u ≤ (N - p₂) / a := by
        apply Nat.ceil_le.mpr
        rw [div_le_iff₀ ha0]
        have : ((a * ((N - p₂) / a) : ℕ) : ℝ) = ((N - p₂ : ℕ) : ℝ) := by rw [f2.2.2.2.2.2.1]
        rw [Nat.cast_mul, Nat.cast_sub f2.2.1] at this
        linarith [f2.2.2.2.2.1]
      simp only at h
      have hq : (N - p₁) / a = (N - p₂) / a := by omega
      have e1 := f1.2.2.2.2.2.1
      have e2 := f2.2.2.2.2.2.1
      rw [hq] at e1
      omega
  have hPcard : (P.card : ℝ) ≤ 2 * ((Z : ℝ) + 1) + ((good N a u M Z).card : ℝ) := by
    have : P.card ≤ 2 * (Z + 1) + (good N a u M Z).card := by omega
    exact_mod_cast this
  have hL2 : 0 ≤ Real.log (N : ℝ) ^ 2 := sq_nonneg _
  calc KcThm114.Rsum N a x y ≤ (P.card : ℝ) * Real.log (N : ℝ) ^ 2 := hsum
    _ ≤ (2 * ((Z : ℝ) + 1) + ((good N a u M Z).card : ℝ)) * Real.log (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hPcard hL2
    _ = _ := by ring

end KcSec10.SievePair
