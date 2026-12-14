import Conjectures.Goldbach.Ogp02GowersShort.Sieve

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def partialSum (g : ℕ → ℂ) (c : ℕ) := ∑ b ∈ range c, g b

theorem partial_sq {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (c : ℕ) :
    ‖partialSum g c‖ ^ 2 + ‖partialSum g c‖ ≤
      2 * ∑ i ∈ range c, ‖partialSum g (i + 1)‖ := by
  induction c with
  | zero => simp [partialSum]
  | succ c ih =>
    have hd : ‖partialSum g (c + 1)‖ - ‖partialSum g c‖ ≤ 1 := by
      unfold partialSum
      rw [sum_range_succ]
      linarith [hg c, norm_add_le (∑ b ∈ range c, g b) (g c)]
    rw [sum_range_succ]
    linarith [mul_le_mul_of_nonneg_right hd (add_nonneg (norm_nonneg (partialSum g (c + 1)))
      (norm_nonneg (partialSum g c)))]

theorem partial_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {c M : ℕ} (h : c ≤ M) :
    ‖partialSum g c‖ ^ 2 ≤ 2 * ∑ i ∈ range M, ‖partialSum g (i + 1)‖ := by
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans ((partial_sq hg c).trans ?_)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => norm_nonneg _)) (by norm_num)

theorem variable_ends {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {a b M : ℕ} (hab : a ≤ b) (hb : b < M) :
    ‖∑ i ∈ Ioc a b, g i‖ ^ 2 ≤ 8 * ∑ i ∈ range M, ‖partialSum g (i + 1)‖ := by
  have he : Ioc a b = Ico (a + 1) (b + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sub g (by omega : a + 1 ≤ b + 1)]
  change ‖partialSum g (b + 1) - partialSum g (a + 1)‖ ^ 2 ≤ _
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) ?_
  linarith [partial_bound hg (show a + 1 ≤ M by omega), partial_bound hg (show b + 1 ≤ M by omega),
    sq_nonneg (‖partialSum g (b + 1)‖ - ‖partialSum g (a + 1)‖)]

end OGPWindow.High
