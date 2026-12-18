import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

noncomputable section
open MeasureTheory Set Filter
namespace Shift20

def poly (K : ℕ) (c : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, c n * (n:ℂ)^(-1/2-Complex.I*(y:ℂ))

def innerMass (K : ℕ) (y : ℝ) : ℝ :=
  ∫ h in Icc (-(1/20:ℝ)) (1/20), ‖Shift18.F K ((y+h:ℝ):ℂ)‖^2

def outerMass (K : ℕ) (y : ℝ) : ℝ :=
  (∫ h in Icc (-7:ℝ) 7, ‖Shift18.F K ((y+h:ℝ):ℂ)‖^2) - innerMass K y

def Reach : Prop :=
  ∀ (a b ε : ℝ), 615/100 ≤ a → a < b → b ≤ 624/100 → 0 < ε →
    ∀ᶠ K : ℕ in atTop, ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc (-b*K) (-a*K) ∧
    (K:ℝ)/(Real.log K)^ε ≤ volume.real S ∧
    ∀ y ∈ S, 1 ≤ innerMass K y ∧ 1000 * outerMass K y ≤ innerMass K y

def Tilt : Prop :=
  ∀ (a b : ℝ), 615/100 ≤ a → a < b → b ≤ 624/100 →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℕ in atTop,
      ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc (-b*K) (-a*K) ∧
      c * K * Real.log K ≤ (∫ y in S, innerMass K y) ∧
      ∀ y ∈ S, 1 ≤ innerMass K y ∧ 1000 * outerMass K y ≤ innerMass K y

def box (K : ℕ) : Set ℝ := Icc (-625/100*(K:ℝ)) (-614/100*(K:ℝ))

def LowMoments : Prop :=
  ∀ (ε ρ : ℝ), 0 < ε → 0 < ρ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      ∃ U V : ℝ → ℝ, Continuous U ∧ Continuous V ∧ (∀ t, 0 ≤ U t) ∧ (∀ t, 0 ≤ V t) ∧
      (∀ t ∈ box K, ‖Shift18.F K t‖^2 ≤ 16 * U t + V t) ∧
      (∫ t in box K, V t) ≤ ρ*K*Real.log K ∧
      (∫ h in Icc (-14:ℝ) 14, ∫ t in box K, U t * U (t+h)) ≤ C*K*(Real.log K)^(2+ε)

end Shift20
