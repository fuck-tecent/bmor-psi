import Conjectures.Goldbach.Anon12Artin.RayDetect
import Conjectures.Goldbach.Anon12Artin.WindowDistribution

open Conjectures.Goldbach.Anon12Artin_aux

theorem Conjectures.Goldbach.Anon12Artin : (by
  classical
  exact
    let F := fun p : ℕ => Nat.Prime p ∧ ∃ l m : ℕ, Nat.Prime l ∧ p = l^2+m^2
    ∀ b : ℤ, (¬ IsSquare b.natAbs) → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    c * X / (Real.log X)^2 ≤ (((Finset.Ioc (X/2) X).filter (fun p => F p ∧ IsUnit (b : ZMod p) ∧ orderOf (b : ZMod p) = p-1)).card : ℝ)) := by
  apply primitive_of_sieves _ Selberg.window_result
  intro b hb
  apply Selberg.small_result
  apply Selberg.ray_of_gaussian Ray.gaussian_fields
  have h := (nonsquare hb).1
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h
