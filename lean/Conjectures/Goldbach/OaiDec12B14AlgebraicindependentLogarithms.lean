import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Main

theorem Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms : (by
  classical
  exact
    let log := fun {p : ℕ} [Fact p.Prime] => Classical.epsilon (fun f : ℂ_[p] → ℂ_[p] =>
      f 0 = 0 ∧ (∀ {x y : ℂ_[p]}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) ∧ f p = 0 ∧
      ∀ {x : ℂ_[p]}, ‖x‖ < 1 → HasSum (fun n : ℕ => (-1)^n * x^(n+1) / ((n : ℂ_[p])+1)) (f (1+x)))
    ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
        (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
        AlgebraicIndependent (algebraicClosure ℚ ℂ_[p]) (log ∘ a)) := by
  intro log p hp ι a
  have h := OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms p ι a
  rw [PadicComplex.log_eq_b14] at h
  exact h
