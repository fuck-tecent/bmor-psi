import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Kernel

/-!
# One bilinear inverse estimate

The constant is absolute for this field, even as the prescribed modulus
and the aspect ratio X/Y² increase. We use this both on the minor arcs
and at rational frequencies with large remaining denominator.
-/
open NumberField CMGold CMGold.Slice Finset
open scoped Classical
noncomputable section
namespace SLEis

def weylC := Real.sqrt (2*corrConst K 1*82)
lemma weylC_pos : 0 < weylC := by
  have := corrConst_pos K 1
  unfold weylC
  positivity

lemma quad_weyl {f : Profile} {X Y Q : ℕ} {L : ℝ} {t : Fr K}
    (hy : 1 ≤ Y) (hh : ht (1:O) ≤ Y) (hxy : Y*Y ≤ X)
    (hl : 81 ≤ L) (hly : 8*L^5 ≤ Y) (hq : 2*L^8 ≤ Q)
    (ht : ¬ major Q (Y*Y) (f.scaleFactor • t)) :
    ‖quad f X Y t‖ ≤ weylC/Real.sqrt L := by
  have hl' : 1 ≤ L := by linarith
  have hl₀ : 0 < L := by linarith
  have hly' : L^2 ≤ (Y:ℝ) := by
    linarith [pow_le_pow_right₀ hl' (by decide : (2:ℕ) ≤ 5),show 0 ≤ L^5 by positivity]
  have hxy' : 0 < X := lt_of_lt_of_le (by positivity) hxy
  have h₁ (y : O) (hy' : y ∈ cube K Y) : ∑ z ∈ cube K Y,
      loss (f.scaleFactor • t) Y L (y-z) ≤
      (1+(9:ℝ)^deg K)*(Y:ℝ)^deg K/L := by
    refine row_minor (X:=Y*Y) (by positivity) hl' ?_ hly hly' ?_ ?_ ht hy'
    · rw [deg_eq,rankTwo]
      norm_num
      exact hl
    · rw [Nat.cast_mul]
      nlinarith [mul_le_mul_of_nonneg_right hl' (sq_nonneg (Y:ℝ))]
    · rw [deg_eq,rankTwo]
      exact hq
  have h₂ := bilinear_sq hxy' hy hh (C:=1) (by simpa using hxy) hl' 0 (f.scaleFactor • t)
    (fun x => wave t (f.val x)) (fun y => wave t (f.val y-(f.A-f.B))) h₁
  simp only [norm_wave,one_pow,sum_const,nsmul_eq_mul,mul_one,deg_eq,rankTwo] at h₂
  have hc : (Y:ℝ)^2 ≤ (#(cube K Y):ℝ) := by
    rw [card_cube,deg_eq,rankTwo]
    push_cast
    gcongr
    linarith
  have h₃ : 0 < (#(cube K Y):ℝ) := lt_of_lt_of_le (by positivity) hc
  have h₄ : 0 < corrConst K 1 := corrConst_pos K 1
  rw [quad,quad_expand,norm_div,Complex.norm_natCast,card_square,Nat.cast_pow]
  apply le_of_sq_le_sq _ (by have := weylC_pos;positivity)
  rw [div_pow,div_pow,weylC,Real.sq_sqrt hl₀.le,Real.sq_sqrt (by positivity)]
  apply (div_le_div_of_nonneg_right h₂ (by positivity)).trans
  calc
    _ ≤ (#(cube K Y):ℝ) * (2 * ((#(cube K Y):ℝ) *
          (corrConst K 1 * (#(cube K Y):ℝ) * ((1+9^2)*(#(cube K Y):ℝ)/L)))) /
          (((#(cube K Y):ℝ)^2)^2) := by gcongr
    _ = _ := by field_simp;ring

end SLEis
end
