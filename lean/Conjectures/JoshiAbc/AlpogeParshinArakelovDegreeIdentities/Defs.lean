import Mathlib

/-!
Common definitions for the Arakelov degree identities (shared by all helper files).
-/

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped ENNReal

namespace ArakDeg

noncomputable section

/-- the value predicate of the statement -/
def HV {C : Scheme.{0}} [IsIntegral C] (p : Spec (.of ℂ) ⟶ C) (f : C.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ C.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

/-- `T` is generic for `σ`: no nonzero polynomial over `E` vanishes at `T` after `σ` -/
def Gen {E : Type} [Field E] (σ : E →+* ℂ) (T : ℂ) : Prop :=
  ∀ g : Polynomial E, g ≠ 0 → (g.map σ).eval T ≠ 0

/-- generic fibre integral: `∫ dT ∑_{τ : K → ℂ over σ, τ t = T} g τ` -/
def Igen {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (t : K)
    (g : (K →+* ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T}, g τ.1

/-- the integrand `|∑ c_j τ(s_j)|^p` -/
def lin {K : Type} [Field K] {n : ℕ} (c : Fin n → ℂ) (s : Fin n → K) (p : ℝ) (τ : K →+* ℂ) : ℝ≥0∞ :=
  ‖∑ j, c j * τ (s j)‖ₑ ^ p

end

end ArakDeg
