import Mathlib

namespace MovingPrime

open Finset

noncomputable def part (X : ℕ) (b : ℕ → ℕ → ℂ) (n t : ℕ) : ℂ :=
  ∑ p ∈ (Icc 1 X).filter (fun p => p ≤ t), b n p

private theorem split_part (X : ℕ) (b : ℕ → ℕ → ℂ) (n l h : ℕ) (le : l ≤ h) :
    part X b n h = part X b n l +
      ∑ p ∈ (Icc 1 X).filter (fun p => l < p ∧ p ≤ h), b n p := by
  let S := (Icc 1 X).filter (fun p => p ≤ h)
  have e : S.filter (fun p => p ≤ l) = (Icc 1 X).filter (fun p => p ≤ l) := by
    ext p
    simp only [S,mem_filter]
    simp only [mem_Icc]
    omega
  have f : S.filter (fun p => ¬ p ≤ l) = (Icc 1 X).filter (fun p => l < p ∧ p ≤ h) := by
    ext p
    simp only [S,mem_filter,not_le]
    tauto
  have z := sum_filter_add_sum_filter_not S (fun p => p ≤ l) (b n)
  rw [e,f] at z
  exact z.symm

private theorem part_clip (X : ℕ) (b : ℕ → ℕ → ℂ) (n t : ℕ) :
    part X b n t = part X b n (min t X) := by
  unfold part
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_Icc,le_min_iff]
  tauto

private theorem grid_part (X K M : ℕ) (hM : 0 < M) (hX : X ≤ K*M)
    (b : ℕ → ℕ → ℂ) (hb : ∀ n p, ‖b n p‖ ≤ 1) (n t : ℕ) :
    ‖part X b n t‖^2 ≤ 2 * (∑ i ∈ range (K+1), ‖part X b n (i*M)‖^2) + 2*(M:ℝ)^2 := by
  let u := min t X
  let j := u / M
  have hj : j ∈ range (K+1) := by
    rw [mem_range,Nat.div_lt_iff_lt_mul hM]
    exact lt_of_le_of_lt ((min_le_right _ _).trans hX) (by rw [Nat.add_mul,one_mul]; omega)
  have lo : j*M ≤ u := Nat.div_mul_le_self u M
  have hi : u - j*M ≤ M := by
    have e : u < (j+1)*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self j)
    rw [Nat.add_mul,one_mul] at e
    omega
  let S := (Icc 1 X).filter (fun p => j*M < p ∧ p ≤ u)
  have sz : S.card ≤ M := by
    have sub : S ⊆ Ioc (j*M) u := fun _ h => mem_Ioc.mpr (mem_filter.mp h).2
    exact (card_le_card sub).trans ((Nat.card_Ioc _ _).le.trans hi)
  have tail : ‖∑ p ∈ S, b n p‖ ≤ (M:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ S, (1:ℝ) := norm_sum_le_of_le _ (fun p _ => hb n p)
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast sz
  have sm : ‖part X b n (j*M)‖^2 ≤ ∑ i ∈ range (K+1), ‖part X b n (i*M)‖^2 :=
    single_le_sum (f := fun i => ‖part X b n (i*M)‖^2) (fun _ _ => sq_nonneg _) hj
  have h : ‖part X b n t‖ ≤ ‖part X b n (j*M)‖ + M := by
    rw [part_clip X b n t,split_part X b n (j*M) u lo]
    exact (norm_add_le _ _).trans (by linarith only [tail])
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  nlinarith only [sm,sq_nonneg (‖part X b n (j*M)‖ - M)]

theorem grid (X K M : ℕ) (hM : 0 < M) (hX : X ≤ K*M) (b : ℕ → ℕ → ℂ)
    (hb : ∀ n p, ‖b n p‖ ≤ 1) (l h : ℕ → ℕ) (E : ℝ)
    (he : ∀ t : ℕ, (∑ n ∈ Icc 1 (2*X), ‖part X b n t‖^2) ≤ E) :
    (∑ n ∈ Icc 1 (2*X), ‖∑ p ∈ (Icc 1 X).filter (fun p => l n < p ∧ p ≤ h n), b n p‖^2) ≤
      8*((K:ℝ)+1)*E + 16*(X:ℝ)*(M:ℝ)^2 := by
  let G (n : ℕ) := ∑ i ∈ range (K+1), ‖part X b n (i*M)‖^2
  have each (n : ℕ) :
      ‖∑ p ∈ (Icc 1 X).filter (fun p => l n < p ∧ p ≤ h n), b n p‖^2 ≤
        8*G n + 8*(M:ℝ)^2 := by
    by_cases le : l n ≤ h n
    · rw [eq_sub_of_add_eq' (split_part X b n (l n) (h n) le).symm]
      apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
      unfold G
      nlinarith only [grid_part X K M hM hX b hb n (l n),grid_part X K M hM hX b hb n (h n),
        sq_nonneg (‖part X b n (h n)‖ - ‖part X b n (l n)‖)]
    have empty : (Icc 1 X).filter (fun p => l n < p ∧ p ≤ h n) = ∅ := by
      ext p
      simp only [mem_filter,notMem_empty,iff_false]
      omega
    rw [empty,sum_empty,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    unfold G
    positivity
  have total : ∑ n ∈ Icc 1 (2*X), G n ≤ ((K:ℝ)+1)*E := by
    unfold G
    rw [sum_comm]
    refine (sum_le_sum (fun i (_ : i ∈ range (K+1)) => he (i*M))).trans_eq ?_
    simp
  apply le_trans (sum_le_sum (fun n _ => each n))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  push_cast
  linarith only [total]

end MovingPrime

