import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12B16Leopoldt.UnitRank

/- The specialization argument is adapted from OpenAI/math, Apache-2.0,
OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean and
AlgebraicIndependence.lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The independence input and the identification of the chosen logarithm
are the verified B14 results. -/

open OAI.NumberTheory.Transcendence.PadicLogarithms

theorem Conjectures.Goldbach.OaiDec12B16Leopoldt : (by
  classical
  exact
    let log := fun {p : ℕ} [Fact p.Prime] => Classical.epsilon (fun f : ℂ_[p] → ℂ_[p] =>
      f 0 = 0 ∧ (∀ {x y : ℂ_[p]}, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) ∧ f p = 0 ∧
      ∀ {x : ℂ_[p]}, ‖x‖ < 1 → HasSum (fun n : ℕ => (-1)^n * x^(n+1) / ((n : ℂ_[p])+1)) (f (1+x)))
    ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
        (ι : Type) [Fintype ι] (ε : ι → (NumberField.RingOfIntegers F)ˣ)
        , letI : AddCommMonoid (Additive ((NumberField.RingOfIntegers F)ˣ ⧸ NumberField.Units.torsion F)) := AddCommGroup.toAddCommMonoid
    letI : Module ℤ (Additive ((NumberField.RingOfIntegers F)ˣ ⧸ NumberField.Units.torsion F)) := AddCommGroup.toIntModule _
    ∀ (B : Module.Basis ι ℤ (Additive ((NumberField.RingOfIntegers F)ˣ ⧸ NumberField.Units.torsion F))),
        (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
        (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = NumberField.Units.rank F) := by
  intro log F _ _ p hp ι _ ε B hB
  have h := Leopoldt.assemblyStep (Specialization.assemblyStep Independence.assembled)
    F p ι ε B hB
  rw [PadicComplex.log_eq_b14] at h
  exact h
