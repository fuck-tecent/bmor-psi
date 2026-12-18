import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

namespace Z03cAux

private lemma sum_two_pow_le (K : ℕ) :
    ∑ i ∈ Finset.range K, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ K := by
  have heq : ∑ i ∈ Finset.range K, (2 : ℝ) ^ i = (2 : ℝ) ^ K - 1 := by
    induction K with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  linarith

end Z03cAux

theorem Conjectures.TriangleLogSaving.Z03c : (∀ (N K : ℕ) (C1 C2 Ccoarse : ℝ) (Λ : ℕ → ℝ) (J0 aH : ℝ),
  16 ≤ N →
  (2 : ℝ) ^ K ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 →
  0 ≤ C1 → 0 ≤ C2 → 0 ≤ Ccoarse →
  (∀ i : ℕ, i < K → 0 ≤ Λ i) →
  (|aH| + ∑ i ∈ (Finset.range K).filter
      (fun i : ℕ => Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i) ≤ J0), Λ i)
    ≤ Ccoarse * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 →
  (∀ i : ℕ, i < K → J0 < Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i) →
    Λ i ≤ C1 * (N : ℝ) * Real.log (N : ℝ) + C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4) →
  |aH| + ∑ i ∈ Finset.range K, Λ i
    ≤ (Ccoarse + 2 * C1 + C2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  intro N K C1 C2 Ccoarse Λ J0 aH hN h2K hC1 hC2 _hCc _hΛ_nn hcoarse hfine
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log ((1 : ℝ) / 2) ≤ (1 : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h16 : (2 : ℝ) ^ 4 ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      norm_num; linarith
    have h1 : Real.log ((2 : ℝ) ^ 4) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h16
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Bound K ≤ 2 * log N
  have hK_le : (K : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h2K_le_N : (2 : ℝ) ^ K ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      have h2 : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / 1 :=
        div_le_div_of_nonneg_left hN_pos.le zero_lt_one h1
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ K) h2K_le_N
    rw [Real.log_pow] at hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  -- Split ∑_{i < K} Λ i into S_lo (≤ J0) and S_hi (> J0)
  let S_lo := (Finset.range K).filter (fun i : ℕ => Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i) ≤ J0)
  let S_hi := (Finset.range K).filter (fun i : ℕ => J0 < Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i))
  have hsplit : (∑ i ∈ Finset.range K, Λ i) = (∑ i ∈ S_lo, Λ i) + (∑ i ∈ S_hi, Λ i) := by
    have hunion : Finset.range K = S_lo ∪ S_hi := by
      ext i; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hi
        by_cases h : Real.log (2 * (N : ℝ) / (2 : ℝ) ^ i) ≤ J0
        · exact Or.inl ⟨hi, h⟩
        · push Not at h; exact Or.inr ⟨hi, h⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    rw [hunion, Finset.sum_union hdisj]
  -- Bound ∑_{i ∈ S_hi} Λ i ≤ (2 * C1 + C2) * N * (log N)^2
  have hhi_bd : ∑ i ∈ S_hi, Λ i ≤ (2 * C1 + C2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : ∑ i ∈ S_hi, Λ i ≤
        ∑ i ∈ S_hi, (C1 * (N : ℝ) * Real.log (N : ℝ) + C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rcases Finset.mem_filter.mp hi with ⟨hir, hgt⟩
      exact hfine i (Finset.mem_range.mp hir) hgt
    have h2 : ∑ i ∈ S_hi, (C1 * (N : ℝ) * Real.log (N : ℝ) + C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4) ≤
        ∑ i ∈ Finset.range K, (C1 * (N : ℝ) * Real.log (N : ℝ) + C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => by positivity)
    have h2_rhs : ∑ i ∈ Finset.range K,
          (C1 * (N : ℝ) * Real.log (N : ℝ) + C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4) =
        (K : ℝ) * (C1 * (N : ℝ) * Real.log (N : ℝ)) +
          ∑ i ∈ Finset.range K, C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hterm1 : (K : ℝ) * (C1 * (N : ℝ) * Real.log (N : ℝ)) ≤
        2 * C1 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ C1 * (N : ℝ) * Real.log (N : ℝ))
      linarith
    have hterm2 : ∑ i ∈ Finset.range K, C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4 ≤
        C2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have hfac : ∑ i ∈ Finset.range K, C2 * (2 : ℝ) ^ i * (Real.log (N : ℝ)) ^ 4 =
          (C2 * (Real.log (N : ℝ)) ^ 4) * ∑ i ∈ Finset.range K, (2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac]
      have hsum2 := le_trans (Z03cAux.sum_two_pow_le K) h2K
      have hm := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ C2 * (Real.log (N : ℝ)) ^ 4)
      have hsimp : (C2 * (Real.log (N : ℝ)) ^ 4) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
          C2 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hne : (Real.log (N : ℝ)) ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    linarith
  rw [hsplit]
  linarith
