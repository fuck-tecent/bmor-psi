import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace CarryGap

-- We use two copies of a chain. In the second copy the order is reversed.
-- A row i meets precisely the columns j between i and i + K.
variable {H K L A : ℕ} {x y : ℕ → ℝ}

def cost (K : ℕ) (x y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j ∧ j ≤ i + K then (x i - y j)^2 else 0

def row (H K : ℕ) (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range H, cost K x y i j

def total (H K : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range H, row H K x y i

lemma cost_nn (K : ℕ) (x y : ℕ → ℝ) (i j : ℕ) : 0 ≤ cost K x y i j := by
  unfold cost
  split <;> positivity

lemma row_nn (H K : ℕ) (x y : ℕ → ℝ) (i : ℕ) : 0 ≤ row H K x y i :=
  sum_nonneg fun _ _ => cost_nn _ _ _ _ _

lemma total_nn (H K : ℕ) (x y : ℕ → ℝ) : 0 ≤ total H K x y :=
  sum_nonneg fun _ _ => row_nn _ _ _ _ _

lemma tri (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
  nlinarith [sq_nonneg (x-2*y+z)]

lemma subrows {s : Finset ℕ} (h : s ⊆ range H) :
    ∑ i ∈ s, row H K x y i ≤ total H K x y :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => row_nn _ _ _ _ _

lemma local_rows (hL : 1 ≤ L) (hK : 2*L ≤ K+1)
    {i j : ℕ} (hi : i+L ≤ H) (hj : j+L ≤ H) (hij : i ≤ j+L) (hji : j ≤ i+L) :
    (L:ℝ)*(x i-x j)^2 ≤ 2 * row H K x y i + 2 * row H K x y j := by
  let s := Ico (max i j) (max i j + L)
  have hs : s ⊆ range H := by
    intro a ha
    obtain ⟨_,hu⟩ := mem_Ico.mp ha
    exact mem_range.mpr (by omega)
  have hc : s.card = L := by simp [s]
  calc
    _ = ∑ _a ∈ s, (x i-x j)^2 := by rw [sum_const,hc,nsmul_eq_mul]
    _ ≤ ∑ a ∈ s, (2*cost K x y i a + 2*cost K x y j a) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hl,hu⟩ := mem_Ico.mp ha
      rw [cost, cost, if_pos (by omega), if_pos (by omega), ← neg_sq (x j-y a), neg_sub]
      exact tri _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cost_nn ..)) (by norm_num))
        (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cost_nn ..)) (by norm_num))

def cap (H L t : ℕ) := (range H).filter fun i => i+L ≤ H ∧ i < t*L

def loss : ℕ → ℝ
  | 0 => 0
  | t+1 => 12 + 2 * loss t

lemma loss_nn (t : ℕ) : 0 ≤ loss t := by
  induction t with
  | zero => simp [loss]
  | succ t ih => rw [loss]; positivity

lemma start (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (x y : ℕ → ℝ) :
    ∃ c : ℝ, ∑ i ∈ range L, (L:ℝ)*(x i-c)^2 ≤ 4 * total H K x y := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range L) (row H K x y)
    ⟨0,mem_range.mpr hL⟩
  have hj' := mem_range.mp hj
  refine ⟨x j, ?_⟩
  calc
    _ ≤ ∑ i ∈ range L, 4 * row H K x y i := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact (local_rows (x:=x) (y:=y) (i:=i) (j:=j) hL hK
        (show i+L ≤ H by omega) (by omega) (by omega) (by omega)).trans (by linarith [hmin i hi])
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (subrows (range_mono (by omega))) (by norm_num)

end CarryGap
