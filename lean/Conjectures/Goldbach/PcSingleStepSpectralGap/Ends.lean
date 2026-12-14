import Conjectures.Goldbach.PcSingleStepSpectralGap.Path

open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y : ℕ → ℝ}

def col (H K : ℕ) (x y : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range H, cost K x y i j

lemma single_col (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H)
    {j : ℕ} (hj : j ∈ rightPart H L) (x y : ℕ → ℝ) (c : ℝ) :
    (L:ℝ)*(y j-c)^2 ≤ 2*col H K x y j + 2*∑ i ∈ leftPart H L, (x i-c)^2 := by
  obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
  have hj3 := mem_range.mp hj1
  let m := min (j+1) (H+1-L)
  let s := Ico (m-L) m
  have hc : s.card = L := by rw [Nat.card_Ico]; unfold m; omega
  have hs : s ⊆ leftPart H L := by
    intro i hi
    simp only [s,m,mem_Ico] at hi
    simp only [leftPart,mem_filter,mem_range]
    omega
  calc
    _ = ∑ _i ∈ s, (y j-c)^2 := by rw [sum_const,hc,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (2*cost K x y i j + 2*(x i-c)^2) := by
      apply sum_le_sum
      intro i hi
      simp only [s,m,mem_Ico] at hi
      rw [cost,ite_eq_left (by omega),← neg_sq (x i-y j),neg_sub]
      exact tri _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (hs.trans (filter_subset _ _))
          (fun _ _ _ => cost_nn ..)) (by norm_num))
        (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) (by norm_num))

def pathLoss (A : ℕ) : ℝ := loss A + (2 + 2*A*loss A)

lemma pathLoss_nn (A : ℕ) : 0 ≤ pathLoss A := by
  unfold pathLoss
  have := loss_nn A
  positivity

lemma cores (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (hA : H ≤ A*L)
    (x y : ℕ → ℝ) :
    ∃ c : ℝ, (L:ℝ) * ((∑ i ∈ leftPart H L, (x i-c)^2) +
      ∑ j ∈ rightPart H L, (y j-c)^2) ≤ pathLoss A * total H K x y := by
  obtain ⟨c,hc⟩ := reach hL hK hH hA x y
  refine ⟨c,?_⟩
  have ht : ∑ j ∈ rightPart H L, col H K x y j ≤ total H K x y := by
    unfold total row
    rw [sum_comm]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg (fun _ _ => cost_nn ..))
  have hsize : ((rightPart H L).card:ℝ) ≤ (A:ℝ)*L := by
    exact_mod_cast ((card_filter_le (range H) (fun j => L ≤ j+1)).trans
      ((card_range H).le.trans hA))
  have hs := sum_le_sum (s:=rightPart H L) (fun j hj => single_col hL hK hH hj x y c)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul] at hs
  have hv := mul_le_mul_of_nonneg_right hsize (show 0 ≤ 2*∑ i ∈ leftPart H L, (x i-c)^2 by
    positivity)
  unfold pathLoss
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) A)]

end CarryGap
