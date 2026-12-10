import Mathlib

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxLastPrimeLogBreakpoints : (by
  classical
  exact
    ∀ (v : ℝ) (W : Finset (ℝ × (Bool × ℚ))), 0 < v →
      let a := fun w : ℝ × (Bool × ℚ) => (if w.2.1 then (1 : ℝ) else 0)-(w.2.2 : ℝ)
      let b := fun w : ℝ × (Bool × ℚ) => w.1-(w.2.2 : ℝ)*v
      let root := ((W.filter (fun w => a w ≠ 0)).image (fun w => -(b w)/(a w)))
      let value := fun (w : ℝ × (Bool × ℚ)) (x : ℝ) =>
        (w.1+(if w.2.1 then x else 0))/(v+x)-(w.2.2 : ℝ)
      root.card ≤ W.card ∧
      ∀ (x y : ℝ), 0 < x → 0 < y →
        (∀ z ∈ root, z ∉ Set.Icc (min x y) (max x y)) →
        ∀ w ∈ W, (value w x < 0 ↔ value w y < 0) ∧
          (value w x = 0 ↔ value w y = 0)) := by

  classical
  intro v W hv a b root value
  refine ⟨Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_⟩
  intro x y hx hy hfree w hw
  -- Clearing the positive denominator gives a single affine function.
  have hval (t : ℝ) (ht : 0 < t) : value w t = (a w * t + b w) / (v+t) := by
    dsimp only [value, a, b]
    split <;> field_simp <;> ring
  rw [hval x hx, hval y hy, div_lt_iff₀ (add_pos hv hx), div_lt_iff₀ (add_pos hv hy),
    div_eq_iff (add_pos hv hx).ne', div_eq_iff (add_pos hv hy).ne', zero_mul, zero_mul]
  by_cases ha : a w = 0
  · simp [ha]
  let z := -(b w) / a w
  have hz : z ∈ root :=
    Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, rfl⟩
  have hside : 0 < (x-z) * (y-z) := by
    have ho := hfree z hz
    rw [Set.mem_Icc, not_and_or, not_le, not_le, lt_min_iff, max_lt_iff] at ho
    rcases ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂)
  have hfac (t : ℝ) : a w * t + b w = a w * (t-z) := by
    dsimp [z]
    field_simp
    ring
  have hprod : 0 < (a w*x+b w) * (a w*y+b w) := by
    rw [hfac x, hfac y, mul_mul_mul_comm, ← sq]
    exact mul_pos (sq_pos_of_ne_zero ha) hside
  rcases mul_pos_iff.mp hprod with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp [h₁.not_gt, h₂.not_gt, h₁.ne', h₂.ne']
  · simp [h₁, h₂, h₁.ne, h₂.ne]
