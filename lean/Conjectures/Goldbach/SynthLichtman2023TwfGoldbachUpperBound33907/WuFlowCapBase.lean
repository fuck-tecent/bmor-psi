import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow

/-!
SPDX-License-Identifier: Apache-2.0

An explicit endpoint error for the change of variables u = R / x.
This error vanishes with the mesh width, uniformly in the path.
-/
noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh
open scoped Classical

theorem end_bound {n i : ℕ} {xs : List ℕ} {b : ℝ}
    (s : Active n xs) (hi : i ∈ Tree.next n xs) (hu : left n xs / top n i ≤ b) :
    left n xs / bot n i ≤ b + 1250 * err n := by
  have ht := h_pos.trans (mem_cells.mp hi).2.2.1
  have hb := bot_ge (edge_h n) hi
  have ht' := h_pos.trans_le hb
  have hc : left n xs / top n i ≤ 1250 := by
    rw [div_le_iff₀ ht]
    have hh := (mem_cells.mp hi).2.2.1
    have hr := s.left_le
    unfold h at hh
    unfold D at hr
    linarith only [hh,hr]
  have hd : Mesh.step n / bot n i ≤ err n :=
    div_le_div_of_nonneg_left (step_pos n).le h_pos hb
  calc
    _ = left n xs / top n i + left n xs / top n i * (Mesh.step n / bot n i) := by
      field_simp
      unfold bot
      ring
    _ ≤ _ := add_le_add hu (mul_le_mul hc hd (div_pos (step_pos n) ht').le (by norm_num))

theorem major_regular {a : ℝ} {f : ℝ → ℝ} (n j : ℕ) (hg : Tail.Regular a f) :
    Tail.Regular a (major n j f) := by
  have := err_pos n
  exact Tail.shift_regular hg (mul_nonneg (Nat.cast_nonneg j) this.le)
    (pow_nonneg (add_nonneg zero_le_one this.le) (j ^ 2))

end WuChen.Flow
end
