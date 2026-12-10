import Mathlib
theorem Conjectures.Goldbach.AlpogeWangLowFareyNoncentralSpacing : (by
  classical
  exact
    ∀ (X : ℝ) (b ell : ℤ) (d q : ℕ) (β : ℝ),
      0 < X → 0 < d → 0 < q →
      (ell * (q : ℤ) - b * (d : ℤ)) ≠ 0 →
      |β| ≤ 1 / (2 * (d : ℝ) * (q : ℝ)) →
      X / (2 * (d : ℝ) * (q : ℝ)) ≤
        |X * ((ell : ℝ) / d - (b : ℝ) / q - β)|) := by
  intro X b ell d q β hX hd hq hdet hβ
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h1 : (1:ℤ) ≤ |ell*q-b*d| := by have := abs_pos.mpr hdet; omega
  have h1' : (1:ℝ) ≤ |(ell:ℝ)*q-b*d| := by exact_mod_cast h1
  let D := (ell:ℝ)/d-(b:ℝ)/q
  have hD : 1/((d:ℝ)*q) ≤ |D| := by
    rw [show D = ((ell:ℝ)*q-b*d)/((d:ℝ)*q) by dsimp only [D];field_simp,abs_div,abs_of_pos (mul_pos hd' hq')]
    exact div_le_div_of_nonneg_right h1' (mul_pos hd' hq').le
  have tri := abs_add_le (D-β) β
  rw [sub_add_cancel] at tri
  have half : 1/((d:ℝ)*q) = 2*(1/(2*(d:ℝ)*q)) := by ring
  rw [half] at hD
  rw [abs_mul,abs_of_pos hX,show X/(2*(d:ℝ)*q)=X*(1/(2*(d:ℝ)*q)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hD,hβ,tri] : 1/(2*(d:ℝ)*q) ≤ |D-β|) hX.le