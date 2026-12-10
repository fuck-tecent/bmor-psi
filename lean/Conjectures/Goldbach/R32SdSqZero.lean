import Mathlib

open Finset

theorem Conjectures.Goldbach.R32SdSqZero : schnirelmannDensity {k : ℕ | IsSquare k} = 0 := by
  refine le_antisymm ?_ schnirelmannDensity_nonneg
  rw [schnirelmannDensity_le_iff_forall]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ε < N := exists_nat_gt (1 / ε)
  have hNlt : (N : ℝ) < (N : ℝ) + 1 := by linarith
  have h1 : (1 : ℝ) / ((N : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    have h2 : (1 : ℝ) < ((N : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 (lt_trans hN hNlt)
    linarith
  have h2 : (1 : ℝ) < ε * ((N : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)] at h1
    linarith
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨(N + 1) ^ 2, by positivity, ?_⟩
  have hsub : {a ∈ Ioc 0 ((N + 1) ^ 2) | IsSquare a} ⊆
      (Ioc 0 (Nat.sqrt ((N + 1) ^ 2))).image (fun m => m ^ 2) := by
    intro a ha
    simp only [mem_filter, mem_Ioc] at ha
    obtain ⟨⟨ha0, han⟩, m, hm⟩ := ha
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm
        simp at hm
        omega
      · exact h
    have hle : m ≤ Nat.sqrt ((N + 1) ^ 2) := Nat.le_sqrt.2 (by rw [← hm]; exact han)
    exact mem_image.2 ⟨m, mem_Ioc.2 ⟨hm0, hle⟩, by rw [hm]; ring⟩
  have hcard : #{a ∈ Ioc 0 ((N + 1) ^ 2) | IsSquare a} ≤ N + 1 := by
    calc #{a ∈ Ioc 0 ((N + 1) ^ 2) | IsSquare a}
        ≤ #((Ioc 0 (Nat.sqrt ((N + 1) ^ 2))).image (fun m => m ^ 2)) := card_le_card hsub
      _ ≤ #(Ioc 0 (Nat.sqrt ((N + 1) ^ 2))) := card_image_le
      _ = N + 1 := by simp
  have hcardR : (↑(#{a ∈ Ioc 0 ((N + 1) ^ 2) | IsSquare a}) : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast hcard
  have hmul : (N : ℝ) + 1 < ε * ((N : ℝ) + 1) ^ 2 := by
    calc (N : ℝ) + 1 = 1 * ((N : ℝ) + 1) := by ring
      _ < (ε * ((N : ℝ) + 1)) * ((N : ℝ) + 1) := mul_lt_mul_of_pos_right h2 hpos
      _ = ε * ((N : ℝ) + 1) ^ 2 := by ring
  simp only [Set.mem_ofPred_eq, zero_add]
  push_cast
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2)]
  linarith [hmul, hcardR]
