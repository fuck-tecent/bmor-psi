import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepFourierMoments3
import Mathlib

namespace SphMS
theorem Conjectures.Goldbach.PcSingleStepFourierMoments : (by
  classical
  exact let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let G : ℕ → ℝ → ℝ := fun m u => ((m : ℝ)⁻¹) * ‖∑ j ∈ Finset.range m, e ((j : ℝ) * u)‖
  let w : ℝ → ℝ := fun u => 1 + (1 / 5 : ℝ) * |Real.sin (Real.pi * u)| ^ ((7 / 4 : ℝ))
  let validScalar : ℕ → ℕ → Prop := fun b m =>
    (100 ≤ b ∧ (m = b - 2 ∨ m = b - 1 ∨ m = b)) ∨
    (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2 * (b / 50) ≤ m ∧ m ≤ b)
  let validVector : ℕ → ℕ → Prop := fun b m =>
    (101 ≤ b ∧ Odd b ∧ (m = b - 2 ∨ m = b)) ∨
    (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2 * (b / 50) ≤ m ∧ m ≤ b)
  (∀ (b m : ℕ) (v : ℝ), validScalar b m →
    ∑ a ∈ Finset.range b, G m (((a : ℝ) + v) / (b : ℝ)) ^ ((7 / 4 : ℝ)) * w (((a : ℝ) + v) / (b : ℝ)) ≤
      (b : ℝ) ^ ((8 / 625 : ℝ)) * w v) ∧
  (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b m : ℕ) (v : ℝ) (v₀ v₁ : H),
    validVector b m →
    ∑ a ∈ Finset.range b,
      ‖((m : ℂ)⁻¹) • ∑ j ∈ Finset.range m,
        e ((j : ℝ) * (((a : ℝ) + v) / (b : ℝ))) • (if Even j then v₀ else v₁)‖ ^ ((7 / 4 : ℝ)) ≤
      (b : ℝ) ^ ((3 / 50 : ℝ)) *
        (((m : ℝ)⁻¹) * ∑ j ∈ Finset.range m, ‖if Even j then v₀ else v₁‖ ^ 2) ^ ((7 / 8 : ℝ)))) := by
  classical
  intro e G w validScalar validVector
  constructor
  · intro b m v h
    obtain ⟨hb,hs⟩ := PCMom.scalarCases (b := b) (m := m) h
    have hh := PCMom.scalarAll hb hs v
    simp only [PCMom.samples,PCMom.W,PCMom.Geq] at hh
    exact hh
  · intro H inst₁ inst₂ b m v u z h
    obtain ⟨hm,hmb,hv⟩ := PCMom.vectorCases (b := b) (m := m) h
    exact PCMom.vectorAll hm hmb hv v u z
end SphMS
