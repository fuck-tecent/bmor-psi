import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadTest

/-! A linear test at the relevant corner controls the entire box. -/
noncomputable section
namespace Wang2.Tail.Quad

private theorem endpoint_le (i y r v : ℕ) : endpoint i y r v ≤ 161820 := by
  unfold endpoint
  split <;> exact min_le_right _ _

private theorem corner {i : ℕ} {a : ℝ} (ha : mem i a) (y r v : ℕ) :
    ((2400+(y:ℝ))*r - v*800) * (10^6*a) ≤
      ((2400+(y:ℝ))*r - v*800) * endpoint i y r v := by
  unfold endpoint
  split
  · rename_i hp
    have h' : (v:ℝ)*800 ≤ (2400+(y:ℝ))*r := by exact_mod_cast hp
    exact mul_le_mul_of_nonneg_left (by linarith only [ha.2]) (sub_nonneg.mpr h')
  · rename_i hp
    have h' : (2400+(y:ℝ))*r < (v:ℝ)*800 := by exact_mod_cast lt_of_not_ge hp
    exact mul_le_mul_of_nonpos_left (by linarith only [ha.1]) (sub_nonpos.mpr h'.le)

theorem lin_sound {i j k y r s u v B : ℕ} {a b c t : ℝ}
    (ha : mem i a) (hb : mem j b) (hc : mem k c)
    (ht : y/800*t ≤ 0.58002-a-b-c-3*t) (h : lin i j k y r s u v B = true) :
    r*a+s*b+u*c+v*t ≤ (B:ℝ)/10^6 := by
  simp only [lin, decide_eq_true_eq] at h
  let I := endpoint i y r v
  let J := endpoint j y s v
  let K := endpoint k y u v
  have hi : I ≤ 161820 := endpoint_le _ _ _ _
  have hj : J ≤ 161820 := endpoint_le _ _ _ _
  have hk : K ≤ 161820 := endpoint_le _ _ _ _
  have he : (2400+(y:ℝ)) * (r*(I:ℝ)+s*(J:ℝ)+u*(K:ℝ)) +
      v*800*(580020-(I:ℝ)-J-K) ≤ (2400+(y:ℝ))*B := by
    have hn : (2400+y) * (r*I+s*J+u*K) + v*800*(580020-I-J-K) ≤ (2400+y)*B := h
    have hx := Nat.cast_le (α := ℝ) |>.mpr hn
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hx
    push_cast at hx
    exact hx
  have hI := corner ha y r v
  have hJ := corner hb y s v
  have hK := corner hc y u v
  change _ ≤ _ * (I:ℝ) at hI
  change _ ≤ _ * (J:ℝ) at hJ
  change _ ≤ _ * (K:ℝ) at hK
  have hT := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) v)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2400+(y:ℝ) by positivity)
  linarith only [he, hI, hJ, hK, hT]

end Wang2.Tail.Quad
end
