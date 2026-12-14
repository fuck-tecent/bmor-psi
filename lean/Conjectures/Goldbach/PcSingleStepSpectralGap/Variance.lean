import Conjectures.Goldbach.PcSingleStepSpectralGap.Shift

open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y w : ℕ → ℝ} {p a : ℝ}

def price (A : ℕ) : ℝ := 2*(16*A*pathLoss A) + 2

lemma price_pos (A : ℕ) : 0 < price A := by
  have := pathLoss_nn A
  unfold price
  positivity

lemma draw_nn (hw : ∀ r ≤ K, 0 ≤ w r) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (H : ℕ) : 0 ≤ draw H K w f := by
  unfold draw
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro r hr
  split
  · exact mul_nonneg (hw r (Nat.le_of_lt_succ (mem_range.mp hr))) (hf ..)
  · exact le_rfl

lemma center (hw : ∀ r ≤ K, 0 ≤ w r) (hz : draw H K w (fun i _ => x i) = 0) (c : ℝ) :
    draw H K w (fun i _ => x i ^ 2) ≤ draw H K w (fun i _ => (x i-c)^2) := by
  have h : draw H K w (fun i _ => x i ^ 2) - 2*c*draw H K w (fun i _ => x i) ≤
      draw H K w (fun i _ => (x i-c)^2) := by
    unfold draw
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro r hr
    split
    · linarith [mul_nonneg (hw r (Nat.le_of_lt_succ (mem_range.mp hr))) (sq_nonneg c)]
    · simp
  rwa [hz,mul_zero,sub_zero] at h

lemma variance (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hw : ∀ r ≤ K, a ≤ w r)
    (hW : p*(∑ r ∈ range (K+1), w r) ≤ 16*A*L*a)
    (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (hA : H ≤ A*L)
    (hz : draw H K w (fun i _ => x i) = 0) (y : ℕ → ℝ) :
    p * draw H K w (fun i _ => x i ^ 2) ≤ price A *
      draw H K w (fun i j => (x i-y j)^2) := by
  have hw' (r) (hr : r ≤ K) := ha.trans (hw r hr)
  obtain ⟨c,hc⟩ := cores hL hK hH hA x y
  change (L:ℝ)*coreSum H L x y c ≤ _ at hc
  have hn : 0 ≤ coreSum H L x y c := by unfold coreSum; positivity
  let D := draw H K w (fun i j => (x i-y j)^2)
  have hd : 0 ≤ D := draw_nn hw' _ (fun _ _ => sq_nonneg _) H
  have hl := pathLoss_nn A
  have main : p*(∑ r ∈ range (K+1), w r)*coreSum H L x y c ≤ 16*A*pathLoss A*D := calc
    _ ≤ 16*A*L*a*coreSum H L x y c := mul_le_mul_of_nonneg_right hW hn
    _ = (16*A*a)*((L:ℝ)*coreSum H L x y c) := by ring
    _ ≤ (16*A*a)*(pathLoss A*total H K x y) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (16*A*pathLoss A)*(a*total H K x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_floor hw x y H) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((center hw' hz c).trans
    (shift_weight hH hw' x y c)) hp.le).trans ?_
  unfold price
  change p*(2*_ * coreSum H L x y c + 2*D) ≤ _*D
  linarith [mul_le_mul_of_nonneg_right hp' hd]

lemma singleton (hw : ∀ r ≤ K, 0 ≤ w r) (hz : draw H K w (fun i _ => x i) = 0)
    (hH : H ≤ 1) (p : ℝ) (A : ℕ) (y : ℕ → ℝ) :
    p * draw H K w (fun i _ => x i ^ 2) ≤ price A *
      draw H K w (fun i j => (x i-y j)^2) := by
  have he : draw H K w (fun i _ => (x i-x 0)^2) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    simp [show i=0 by omega]
  have hzero := le_antisymm ((center hw hz (x 0)).trans he.le)
    (draw_nn hw _ (fun _ _ => sq_nonneg _) H)
  rw [hzero,mul_zero]
  exact mul_nonneg (price_pos A).le (draw_nn hw _ (fun _ _ => sq_nonneg _) H)

end CarryGap
