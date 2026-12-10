import Mathlib

theorem Conjectures.Goldbach.BlueGramPositiveDiagonalUnitCombination : (by
  classical
  exact
    ∀ (d₀ d₁ off a : ℝ), a<d₀ → a<d₁ → (d₀-a)*(d₁-a)≤off^2 →
      ∃ x y : ℝ, x^2+y^2=1 ∧ x^2*d₀+2*x*y*off+y^2*d₁≤a) := by
  intro d₀ d₁ off a h₀ h₁ hdet
  let t := d₀-a
  let s := Real.sqrt (off^2+t^2)
  have ht : 0 < t := sub_pos.mpr h₀
  have hn : 0 < off^2+t^2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hn
  have hs2 : s^2 = off^2+t^2 := Real.sq_sqrt hn.le
  refine ⟨-off/s,t/s,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,neg_sq,div_eq_one_iff_eq (pow_ne_zero 2 hs.ne')]
    exact hs2.symm
  · have hraw : off^2*d₀+2*(-off)*t*off+t^2*d₁ ≤ a*(off^2+t^2) := by
      have h := mul_le_mul_of_nonneg_left hdet ht.le
      dsimp [t] at h ⊢
      nlinarith only [h]
    calc
      _ = (off^2*d₀+2*(-off)*t*off+t^2*d₁)/s^2 := by ring
      _ ≤ a := (div_le_iff₀ (sq_pos_of_pos hs)).mpr (hs2.symm ▸ hraw)
