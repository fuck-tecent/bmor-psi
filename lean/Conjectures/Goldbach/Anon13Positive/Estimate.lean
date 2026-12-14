import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic
open OAI.NumberTheory.Transcendence.Arith (height Place)
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
namespace APos
def Estimate : Prop :=
  ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧
  ∀ (m B : ℕ) (hm : 0 < m) (K : Type) [Field K] [NumberField K]
    (H : ℝ), (bound (m,B) : ℝ) < H →
    Module.finrank ℚ K ≤ B → Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤ B →
    ∀ x : Fin m → K, x ⟨0,hm⟩ = 1 →
    (∀ i, x i ≠ 0 ∧ mean (hit (x i)) ≤ B ∧ height (x i) ≤ B * H) →
    (∀ i j, i ≠ j → H ≤ B * height (x i / x j)) →
    ∀ v : Place K, step v = 0 → (∀ a : Cost K, 0 ≤ a → a v ≤ B * mean a) →
    (∑ i, x i) ≠ 0 ∧ 0 < H + B * logAbs (∑ i, x i) v
end APos
