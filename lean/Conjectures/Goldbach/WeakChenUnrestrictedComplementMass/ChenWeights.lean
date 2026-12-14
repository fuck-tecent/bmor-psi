import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCases

/-! Sum the pointwise covering inequality. The fibres are disjoint. -/

namespace ChenMass
open Finset
open scoped Classical

private theorem cover_point {N p : ℕ} (hp : p ∈ picked N (1/10)) :
    (4:ℝ) ≤ (if p ∈ ordinary N then (4:ℝ) else 0) +
      (if p ∈ squareCost N then (4:ℝ) else 0) +
      2 * ((interval N (N-p) (1/10) (1/3)).card:ℝ) + ((fibre N p).card:ℝ) := by
  let b := ((interval N (N-p) (1/10) (1/3)).card:ℝ)
  let c := ((fibre N p).card:ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  by_cases ho : p ∈ ordinary N
  · rw [ite_eq_left ho]
    split <;> linarith only [hb,hc]
  by_cases hs : p ∈ squareCost N
  · rw [ite_eq_right ho,ite_eq_left hs]
    linarith only [hb,hc]
  rw [ite_eq_right ho,ite_eq_right hs]
  rcases ((survivor_cases hp).resolve_left ho).resolve_left hs with h|⟨h,g⟩
  · have h' : 2 ≤ b := by unfold b; exact_mod_cast h
    linarith only [h',hc]
  have h' : 1 ≤ b := by unfold b; exact_mod_cast h
  have g' : 2 ≤ c := by unfold c; exact_mod_cast g
  linarith only [h',g']

private theorem count_part (A B : Finset ℕ) :
    (∑ p ∈ A, if p ∈ B then (4:ℝ) else 0) ≤ (B.card:ℝ)*4 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)) (by norm_num)

private theorem count_fibres (N : ℕ) (A : Finset ℕ) :
    (∑ p ∈ A, ((fibre N p).card:ℝ)) ≤ ((switched N).card:ℝ) := by
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact (sum_card_fiberwise_eq_card_filter (switched N) A (fun v => N-value v)).le.trans
    (card_filter_le _ _)

theorem combinatorial (N : ℕ) :
    ((picked N (1/10)).card:ℝ) ≤ ((ordinary N).card:ℝ) + ((squareCost N).card:ℝ) +
      bill N (1/10) (1/10) (1/3) / 2 + ((switched N).card:ℝ) / 4 := by
  let A := picked N (1/10)
  have hs := sum_le_sum (s := A) (fun _ hp => cover_point hp)
  rw [sum_const,nsmul_eq_mul, sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum] at hs
  unfold bill
  linarith only [hs,count_part A (ordinary N),count_part A (squareCost N),count_fibres N A]

end ChenMass
