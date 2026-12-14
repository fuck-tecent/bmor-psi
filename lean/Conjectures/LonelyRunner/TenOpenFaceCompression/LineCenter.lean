import Mathlib
namespace TFace

private lemma scaled {x y d e : ℚ} (hx : x ≠ 0) (he : 1/2 ≤ e)
    (hd : |d| ≤ 1/2) (hy : |y| ≤ 29) :
    |x * d * (1/20 - |y|/1700) / (|x| * e)| ≤ 1/20 - |y|/1700 := by
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_abs, abs_of_nonneg (show 0 ≤ (1:ℚ)/20 - |y|/1700 by linarith),
    abs_of_nonneg (show 0 ≤ e by linarith)]
  rw [div_le_iff₀ (mul_pos (abs_pos.mpr hx) (by linarith))]
  have hh := mul_le_mul_of_nonneg_left (hd.trans he)
    (mul_nonneg (abs_nonneg x) (show 0 ≤ (1:ℚ)/20 - |y|/1700 by linarith))
  linarith

lemma lineCenter (X Y p q : ℚ) (hp : p ≠ 0) (hq : q ≠ 0)
    (up : |p| ≤ 29) (uq : |q| ≤ 29) (h : 11 ≤ |p| + |q|)
    (hd : |p*X+q*Y| ≤ 1/2) :
    ∃ t : ℚ, ∀ v : ℚ, |v-t| ≤ 1/1700 →
      |X+q*v| ≤ 1/20 ∧ |Y-p*v| ≤ 1/20 := by
  let d := p*X+q*Y
  let e := |p| * (1/20 - |q|/1700)+|q| * (1/20 - |p|/1700)
  have he : 1/2 ≤ e := by
    unfold e
    nlinarith [sq_nonneg (|p| - |q|),mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (show |p| + |q| ≤ 58 by linarith))]
  let x := p*d*(1/20 - |q|/1700)/(|p| * e)
  let y := q*d*(1/20 - |p|/1700)/(|q| * e)
  have hx : |x| ≤ 1/20 - |q|/1700 := scaled hp he hd uq
  have hy : |y| ≤ 1/20 - |p|/1700 := scaled hq he hd up
  have aux (a r : ℚ) (ha : a ≠ 0) : a*(a*d*r/(|a| * e)) = |a| * r*d/e := by
    have h0 := abs_pos.mpr ha
    have h1 : 0 < e := by linarith
    field_simp
    nlinarith [congrArg (fun z : ℚ => z * d * r) (sq_abs a)]
  have heq : p*x+q*y = p*X+q*Y := by
    unfold x y
    rw [aux _ _ hp, aux _ _ hq, ← add_div, ← add_mul]
    change e*d/e = d
    exact mul_div_cancel_left₀ _ (by linarith)
  let t := (x-X)/q
  have ht : q*t = x-X := mul_div_cancel₀ _ hq
  have ht' : Y-p*t = y := by
    apply mul_left_cancel₀ hq
    linear_combination -heq - p*ht
  refine ⟨t, fun v hv => ?_⟩
  rw [show X+q*v = x+q*(v-t) by linarith, show Y-p*v = y+(-p)*(v-t) by linarith]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg q)]
  · apply (abs_add_le _ _).trans
    rw [abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg p)]
end TFace
