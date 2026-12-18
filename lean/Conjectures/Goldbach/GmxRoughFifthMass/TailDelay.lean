import Conjectures.Goldbach.GmxRoughFifthMass.TailContinue

/-!
The delay inequality via the intercept of a supporting line. At each
left knot, the intercept is bounded by the value one unit earlier.
Monotonicity propagates this bound across the entire closed cell, with
no need to differentiate at a breakpoint.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Set Mesh

namespace Mesh

/-- At 6 the previous unit increment is D. At later knots it is
precisely six times the next unit increment. -/
lemma previous_height (k : ℕ) :
    geometric.level (600+k) - 6 * geometric.rate (600+k) =
      geometric.value (6+(k : ℝ)-1) := by
  rw [geometric_level, geometric_rate]
  cases k with
  | zero =>
    have he : geometric.value 5 = v 500 := by
      have h := geometric.value_grid (by decide : 500 ≤ 600)
      norm_num at h
      exact h
    rw [Nat.cast_zero, add_zero, show (6 : ℝ)-1 = 5 by norm_num, he, pow_zero,
      normalizer, D_eq]
    ring
  | succ k =>
    rw [Nat.cast_succ, show 6+((k : ℝ)+1)-1 = 6+k by ring, geometric_node, pow_succ]
    ring

lemma intercept_mesh {i : ℕ} (hi : i < 600) :
    geometric.line i 0 ≤ geometric.value (node i-1) := by
  rw [Extension.line, geometric.level_of_le hi.le, geometric.rate_of_lt hi, node_of_le hi.le,
    zero_sub, mul_neg, ← sub_eq_add_neg]
  rcases lt_or_ge i 100 with h|h
  · rw [meshSlope_initial h, v_initial h.le]
    refine le_trans (le_of_eq ?_) (geometric.value_nonneg _)
    ring
  · have he : (i : ℝ)/100-1 = ((i-100 : ℕ) : ℝ)/100 := by
      rw [Nat.cast_sub h, Nat.cast_ofNat]
      ring
    rw [he, geometric.value_grid (by omega : i-100 ≤ 600)]
    exact mesh_delay h hi

lemma intercept_tail (k : ℕ) :
    geometric.line (600+k) 0 ≤ geometric.value (node (600+k)-1) := by
  rw [Extension.line, node_add, zero_sub, mul_neg, ← sub_eq_add_neg, ← previous_height]
  exact sub_le_sub le_rfl (by
    rw [mul_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (geometric.rate_nonneg _))

theorem intercept_le (i : ℕ) : geometric.line i 0 ≤ geometric.value (node i-1) := by
  rcases lt_or_ge i 600 with h|h
  · exact intercept_mesh h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    exact intercept_tail k

/-- This holds for either choice of cell at a common endpoint. -/
theorem delay_cell {i : ℕ} {u g : ℝ} (hu : u ∈ Icc (node i) (node (i+1)))
    (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    geometric.value ((1-g)*u) ≤ (1-g)*geometric.value u + g*geometric.value (u-1) := by
  have hu0 := (node_nonneg i).trans hu.1
  have h0 := (intercept_le i).trans (geometric.monotone (sub_le_sub hu.1 le_rfl))
  calc
    _ ≤ geometric.line i ((1-g)*u) :=
      geometric.value_le_line (mul_nonneg (sub_nonneg.mpr hg1) hu0) i
    _ = (1-g)*geometric.value u + g*geometric.line i 0 := by
      rw [geometric.value_cell hu]
      unfold Extension.line
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 hg)

end Mesh

/-- The finite difference bound also holds at u = 0, for negative u,
and at both extremes of the probability interval. -/
theorem delay_step (u : ℝ) {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    F ((1-g)*u) ≤ (1-g)*F u + g*F (u-1) := by
  rcases le_total u 0 with h|h
  · rw [F_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hg1) h),
      F_of_nonpos h, F_of_nonpos (by linarith : u-1 ≤ 0)]
    simp
  · rw [F, F, F, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (delay_cell (cell_mem h) hg hg1) normalizer_pos.le

/-- Form for the distribution induction. A hit shifts x by a, which may
be less than the full cell coordinate t. -/
theorem delay_scaled (x : ℝ) {g t a : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (ht : 0 < t) (ha : a ≤ t) :
    F (x / (t/(1-g))) ≤ (1-g) * F (x/t) + g * F ((x-a)/t) := by
  have he : x / (t/(1-g)) = (1-g)*(x/t) := by rw [div_div_eq_mul_div]; ring
  have hs : x/t-1 ≤ (x-a)/t := by
    rw [sub_div]
    exact sub_le_sub le_rfl ((div_le_one ht).mpr ha)
  rw [he]
  exact (delay_step _ hg hg1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (F_mono hs) hg))

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
