import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow

/- SPDX-License-Identifier: Apache-2.0
   On one cell the denominator at the upper endpoint can differ from
   the integrated one by a factor of at most one plus the mesh error. -/

open Set MeasureTheory
noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh

variable {n r i : ℕ} {xs : List ℕ}

theorem cell_log_eq (s : Active n xs) (hi : i ∈ Tree.next n xs) :
    wt n i = ∫ u in left n xs / top n i..left n xs / bot n i, 1 / u := by
  have hb := h_pos.trans_le (bot_ge (edge_h _) hi)
  have ht := hb.trans (bot_lt n i)
  have hR := s.drop_pos
  rw [wt, integral_one_div_of_pos (div_pos hR ht) (div_pos hR hb),
    show left n xs / bot n i / (left n xs / top n i) = top n i / bot n i by field_simp,
    Real.log_div ht.ne' hb.ne']

theorem cell_mesh_error (s : Active n xs) (hi : i ∈ Tree.next n xs) :
    top n i - bot n i ≤ err n * (left n xs - top n i) := by
  have hh := (s.next hi).floor.trans (s.next hi).room
  rw [left_snoc] at hh
  have he : top n i - bot n i = err n * h := by
    rw [err, div_mul_cancel₀ _ h_pos.ne', bot]
    ring
  exact he.trans_le (mul_le_mul_of_nonneg_left hh (err_pos n).le)

theorem cell_density (s : Active n xs) (hi : i ∈ Tree.next n xs) (hr : r ≤ 1)
    (ha : 2 ≤ left n xs / top n i) {u : ℝ}
    (hu : u ∈ Icc (left n xs / top n i) (left n xs / bot n i)) :
    1 / u * mult n r (xs ++ [i]) ≤ (1 + err n) * (mult n r xs / (u - 1 + r)) := by
  have h₂ := ha.trans hu.1
  have hu' : 0 < u := by linarith
  have he := err_pos n
  rcases (show r = 0 ∨ r = 1 by omega) with h|h
  · subst r
    have hb := h_pos.trans_le (bot_ge (edge_h _) hi)
    have hub := (le_div_iff₀ hb).mp hu.2
    have hm := mul_le_mul_of_nonneg_right (cell_mesh_error s hi) hu'.le
    have hq : left n xs * (u - 1) ≤ (1 + err n) * (left n xs - top n i) * u := by
      nlinarith only [hub, hm]
    have hR := s.drop_pos
    have hs := (s.next hi).drop_pos
    rw [left_snoc] at hs
    have hD : 0 < D := by norm_num [D]
    have hv : 0 < u - 1 := by linarith
    simp [mult, left_snoc]
    field_simp
    nlinarith only [hq, mul_le_mul_of_nonneg_left hq hD.le]
  · subst r
    simp only [mult, ite_eq_right (by norm_num : (1 : ℕ) ≠ 0), Nat.cast_one,
      sub_add_cancel, mul_one]
    exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem cell_integral {B : ℝ → ℝ} (s : Active n xs) (hi : i ∈ Tree.next n xs)
    (hr : r ≤ 1) (ha : 2 ≤ left n xs / top n i) (hf : Tail.Regular (left n xs / top n i) B)
    (hmono : MonotoneOn B (Ici (left n xs / top n i))) :
    wt n i * (mult n r (xs ++ [i]) * B (left n xs / top n i)) ≤
      (1 + err n) * (∫ u in left n xs / top n i..left n xs / bot n i,
        mult n r xs / (u - 1 + r) * B u) := by
  have hb := h_pos.trans_le (bot_ge (edge_h _) hi)
  have hR := s.drop_pos
  have hxy := div_le_div_of_nonneg_left hR.le hb (bot_lt n i).le
  have hp : 0 ≤ mult n r xs := by
    unfold mult
    split
    · exact div_nonneg (by norm_num [D]) hR.le
    · norm_num
  have he := err_pos n
  have h₁ : ContinuousOn (fun u : ℝ => 1 / u) (Ici (left n xs / top n i)) :=
    continuousOn_const.div continuousOn_id fun u hu =>
      show u ≠ 0 by linarith [ha.trans (show left n xs / top n i ≤ u from hu)]
  have h₂ := Tail.weight_cont ha (Nat.cast_nonneg (α := ℝ) r)
    (show ContinuousOn (fun _ : ℝ => mult n r xs) (Ici (left n xs / top n i))
      from continuousOn_const)
  have hi₁ := ContinuousOn.intervalIntegrable_of_Icc hxy (h₁.mono fun _ h => h.1) (μ := volume)
  have hi₂ := ContinuousOn.intervalIntegrable_of_Icc hxy
    ((h₂.mul hf.cont).mono fun _ h => h.1) (μ := volume)
  rw [cell_log_eq s hi, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hxy (hi₁.mul_const _) (hi₂.const_mul _) ?_
  intro u hu
  rw [← mul_assoc, ← mul_assoc]
  have hd := Tail.weight_pos ha (Nat.cast_nonneg (α := ℝ) r) hu.1
  exact mul_le_mul (cell_density s hi hr ha hu)
    (hmono (show left n xs / top n i ∈ Ici (left n xs / top n i) by simp) hu.1 hu.1) (hf.nn _ le_rfl)
    (mul_nonneg (by positivity) (div_nonneg hp hd.le))

end WuChen.Flow
