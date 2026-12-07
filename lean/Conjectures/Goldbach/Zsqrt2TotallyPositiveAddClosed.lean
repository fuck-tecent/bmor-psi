import Mathlib

private lemma cross_pos (a b c d : ℤ) (ha : 0 < a) (hc : 0 < c)
    (hz : 0 < a*a-2*b*b) (hw : 0 < c*c-2*d*d) :
    0 < a*c+2*b*d ∧ 0 < a*c-2*b*d := by
  have h1 := mul_pos hz (mul_pos hc hc)
  have h2 := mul_nonneg (show 0 ≤ 2*b*b by nlinarith [sq_nonneg b]) (le_of_lt hw)
  have hac := mul_pos ha hc
  have hs : (2*b*d)^2 < (a*c)^2 := by nlinarith
  have habs : |2*b*d| < a*c := (sq_lt_sq₀ (abs_nonneg _) (le_of_lt hac)).mp (by simpa only [sq_abs] using hs)
  have hh := abs_lt.mp habs
  constructor <;> omega

theorem Conjectures.Goldbach.Zsqrt2TotallyPositiveAddClosed : (by
    classical
    exact ∀ z w : Zsqrtd 2,
      (0 < z.re ∧ 0 < z.norm) → (0 < w.re ∧ 0 < w.norm) →
      (0 < (z + w).re ∧ 0 < (z + w).norm)) := by
  intro z w hz hw
  have hh := cross_pos z.re z.im w.re w.im hz.1 hw.1
    (by simpa [Zsqrtd.norm_def] using hz.2) (by simpa [Zsqrtd.norm_def] using hw.2)
  constructor
  · simpa using add_pos hz.1 hw.1
  · simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add] at *
    nlinarith [hh.2]

