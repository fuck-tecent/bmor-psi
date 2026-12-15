import Conjectures.Goldbach.Ogp01Maass.CuspGradient

noncomputable section
namespace MaassReduction.Harcos
open DeltaShift

def edgeDist (q n : ℕ) : ℝ := (min n (q-1-n) : ℕ)

lemma edge_phase {q n : ℕ} (hn : n < q) :
    edgeDist q n ≤ (q:ℝ) * ‖phase q n - 1‖ := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  let x := Real.pi * n / q
  have hx : 0 ≤ x := by unfold x; positivity
  have hxp : x ≤ Real.pi := (div_le_iff₀ hq).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) Real.pi_pos.le)
  have he : phase q n = Complex.exp (Complex.I * ((2*x:ℝ):ℂ)) := by
    unfold phase x
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hq.le)
  have hpi := Real.pi_pos
  rcases le_total x (Real.pi/2) with h | h
  · have h1 := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx h) hq.le
    have heq : (q:ℝ) * (2/Real.pi * x) = 2*n := by unfold x; field_simp
    rw [heq] at h1
    have hd : edgeDist q n ≤ (n:ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (Real.mul_le_sin (sub_nonneg.mpr hxp)
      (by linarith : Real.pi-x ≤ Real.pi/2)) hq.le
    have heq : (q:ℝ) * (2/Real.pi * (Real.pi - x)) = 2*(q - (n:ℝ)) := by
      unfold x
      field_simp
    rw [heq,Real.sin_pi_sub] at h1
    have hd : edgeDist q n ≤ (q:ℝ) - n := by
      rw [← Nat.cast_sub hn.le]
      exact Nat.cast_le.mpr ((min_le_right _ _).trans (by omega))
    have hn' := Nat.cast_le (α := ℝ) |>.mpr hn.le
    linarith

end MaassReduction.Harcos
end
