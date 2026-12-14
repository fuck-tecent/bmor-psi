import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Independent implementation. Mathematical source
   https://github.com/WestriverOfJLU/goldbach-1745928/blob/70e18424dccaf9bf10046fb1056d89d5220acc25/Goldbach1745928/SieveCalculus.lean -/

theorem Conjectures.Goldbach.PortScaledSieveProfileDerivative : (by
  classical
  exact
    ∀ (F G : ℝ → ℝ) (R u : ℝ), R ≠ 0 → u ≠ 0 →
      HasDerivAt (fun s => s * F s) (G (R / u - 1)) (R / u) →
      HasDerivAt (fun v => F (R / v) / v) (-G (R / u - 1) / u ^ 2) u) := by
  intro F G R u hr hu h
  have a : HasDerivAt (fun v : ℝ => R/v) (-R/u^2) u := by
    convert (hasDerivAt_id' u).inv hu |>.const_mul R using 1
    · funext v
      rw [div_eq_mul_inv]
      rfl
    · ring
  have b := (h.comp u a).div_const R
  convert b using 1
  · funext v
    change F (R/v) / v = (R/v*F (R/v))/R
    field_simp
  · field_simp
