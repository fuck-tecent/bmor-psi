import Mathlib

theorem Conjectures.Goldbach.C2portLoss : (by
  classical
  exact
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let loss := fun x : ℝ => if 2 < x then 1/(x-1)^2 else 0
    ∀ (x : ℝ) (b : Prop), (2 ≤ x ∧ (x=2 → b)) → 1-loss x ≤ sigma x b) := by
  intro sigma loss x b hb
  have hx : 2 ≤ x := hb.1
  by_cases hgt : 2 < x
  · have hx1 : (0 : ℝ) < x - 1 := by linarith
    by_cases hb' : b
    · simp only [hb', if_true, hgt, if_true, loss, sigma]
      field_simp
      linarith
    · simp only [hb', if_false, hgt, if_true, loss, sigma]
      rfl
  · have hx2 : x = 2 := by linarith
    subst hx2
    have hb' : b := hb.2 rfl
    simp [hb', sigma, loss]
    norm_num
