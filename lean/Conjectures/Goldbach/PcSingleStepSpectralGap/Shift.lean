import Conjectures.Goldbach.PcSingleStepSpectralGap.Ends

open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y w : ℕ → ℝ}

def draw (H K : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range H, ∑ r ∈ range (K+1), if i+r < H then w r * f i (i+r) else 0

def coreSum (H L : ℕ) (x y : ℕ → ℝ) (c : ℝ) : ℝ :=
  (∑ i ∈ leftPart H L, (x i-c)^2) + ∑ j ∈ rightPart H L, (y j-c)^2

lemma shifted (hH : 2*L ≤ H) (r : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ (range H).filter (fun i => i+r < H), (x i-c)^2 ≤
    2 * coreSum H L x y c +
    2 * ∑ i ∈ (range H).filter (fun i => i+r < H), (x i-y (i+r))^2 := by
  let s := (range H).filter fun i => i+r < H
  let a := s.filter fun i => i+L ≤ H
  let b := s.filter fun i => ¬ i+L ≤ H
  have ha : a ⊆ leftPart H L := by
    intro i hi
    simp only [a,s,mem_filter,leftPart] at hi ⊢
    exact ⟨hi.1.1, hi.2⟩
  have h₁ : ∑ i ∈ a, (x i-c)^2 ≤ ∑ i ∈ leftPart H L, (x i-c)^2 :=
    sum_le_sum_of_subset_of_nonneg ha (by intros;positivity)
  have h₂ : ∑ i ∈ b, (y (i+r)-c)^2 ≤ ∑ j ∈ rightPart H L, (y j-c)^2 := by
    apply sum_le_sum_of_injOn (fun i => i+r)
    · intro i _ j _ hij
      exact Nat.add_right_cancel hij
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      simp only [b,s,rightPart,mem_filter,mem_range] at hi ⊢
      omega
    · exact fun _ _ => le_rfl
    · intros;positivity
  have h₃ : ∑ i ∈ b, (x i-y (i+r))^2 ≤ ∑ i ∈ s, (x i-y (i+r))^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)
  have ht := sum_le_sum (s:=b) (fun i _ => tri (x i) (y (i+r)) c)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  change ∑ i ∈ s, _ ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun i => i+L ≤ H)]
  change (∑ i ∈ a, (x i-c)^2) + (∑ i ∈ b, (x i-c)^2) ≤
    2 * coreSum H L x y c + 2 * ∑ i ∈ s, (x i-y (i+r))^2
  unfold coreSum
  linarith [show 0 ≤ ∑ i ∈ leftPart H L, (x i-c)^2 by positivity]

lemma shift_weight (hH : 2*L ≤ H) (hw : ∀ r ≤ K, 0 ≤ w r)
    (x y : ℕ → ℝ) (c : ℝ) :
    draw H K w (fun i _ => (x i-c)^2) ≤
    2*(∑ r ∈ range (K+1), w r)*coreSum H L x y c +
    2*draw H K w (fun i j => (x i-y j)^2) := by
  unfold draw
  rw [sum_comm, sum_comm (s:=range H) (t:=range (K+1)),mul_sum,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have hr' := mem_range.mp hr
  rw [← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (shifted hH r x y c) (hw r (by omega))]

lemma weighted_floor {a : ℝ} (hw : ∀ r ≤ K, a ≤ w r) (x y : ℕ → ℝ) (H : ℕ) :
    a * total H K x y ≤ draw H K w (fun i j => (x i-y j)^2) := by
  unfold total row cost draw
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,← sum_filter,mul_sum]
  let s := (range H).filter fun j => i ≤ j ∧ j ≤ i+K
  have he : ∑ j ∈ s, a*(x i-y j)^2 =
      ∑ r ∈ (range (K+1)).filter (fun r => i+r < H), a*(x i-y (i+r))^2 := by
    apply sum_bij' (fun j _ => j-i) (fun r _ => i+r)
    · intro j hj
      simp only [s,mem_filter,mem_range] at hj ⊢
      omega
    · intro r hr
      simp only [s,mem_filter,mem_range] at hr ⊢
      omega
    · intro j hj
      simp only [s,mem_filter,mem_range] at hj
      omega
    · intro r _; omega
    · intro j hj
      simp only [s,mem_filter,mem_range] at hj
      rw [show i+(j-i)=j by omega]
  refine he.le.trans (sum_le_sum ?_)
  intro r hr
  exact mul_le_mul_of_nonneg_right (hw r (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)))
    (sq_nonneg _)

end CarryGap
