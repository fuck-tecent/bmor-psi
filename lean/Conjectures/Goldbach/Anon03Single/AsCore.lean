import Conjectures.Goldbach.Anon03Single.AsDefs

open Finset Filter ArithmeticFunction
open scoped Classical
namespace ASingle

/-- Typical cancellation restricted to inputs coprime to the shift. -/
def Core : Prop :=
  ∀ {ε B A : ℝ}, 0 < ε → ε < 1 → 0 < B → 0 < A →
  ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 ≤ h → h ∣ H →
    (h : ℝ) ≤ (Real.log H)^B → (H : ℝ) * Real.exp (-((Real.log H)^(3/5 : ℝ))) ≤ X → X ≤ H →
    ∀ F σ : ℕ → ℂ, Good ε H F σ →
    ‖∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n-h)),
        ((liouville n : ℤ) : ℂ) * F (n-h)‖ ≤ (X : ℝ)/(Real.log H)^A

end ASingle
