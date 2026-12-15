import Mathlib

theorem Conjectures.TwinPrimes.F3ChowlaTwoGroupWitnessVarianceAndSharedPrimes : ((∀ (v D b g h₀ : ℤ),
  0 ≤ b → b ≤ D → D ≤ v → 0 ≤ h₀ → h₀ ≤ g → g ≤ v →
  let C_plus : ℤ := v + D + b
  let C_minus : ℤ := v + D - b
  let L_plus : ℤ := max 0 (2 * v - 4 * g + 3 * b)
  let L_minus : ℤ := max 0 (2 * v - 4 * g - 3 * b)
  4 * D - 4 * b - 4 * v + 4 * h₀ - min (2 * h₀) C_plus - min (2 * h₀) C_minus ≤ 2 * (D - v) ∧
  (0 < L_plus →
    4 * D - 4 * b - 8 * v + 4 * g + 2 * h₀ + L_plus + L_minus ≤ 2 * (D - v) ∧
    4 * D - 4 * b - 6 * v + 2 * g + 2 * h₀ + L_plus ≤ 2 * (D - v)) ∧
  4 * D - 4 * b - 2 * (v + D - b) + max 0 (3 * b - 2 * v) ≤ 2 * (D - v)) ∧
((∀ (v D d₀ b : ℤ),
    0 ≤ b → b ≤ D → 0 ≤ d₀ → d₀ ≤ v - D →
    max 0 (3 * b - 2 * v + 2 * d₀) ≤ b) ∧
 (∀ (K : Type) [Field K] (c d₁ c' d₁' R₁ R₂ : K),
    ringChar K = 3 →
    ((c ^ 3 * R₁ + d₁ ^ 3 * R₂ = 0 ∧ c' ^ 3 * R₁ + d₁' ^ 3 * R₂ = 0 ∧ (R₁ ≠ 0 ∨ R₂ ≠ 0)) →
      c * d₁' - c' * d₁ = 0) ∧
    ((R₁ ≠ 0 ∧ R₂ ≠ 0) →
      ((R₂ ^ 3 * c ^ 3 = R₁ ^ 3 * c' ^ 3 ∧ R₂ ^ 3 * d₁ ^ 3 = R₁ ^ 3 * d₁' ^ 3) ↔
       (R₂ * c = R₁ * c' ∧ R₂ * d₁ = R₁ * d₁'))))) ∧
(∀ (s Δ₀ v₀ l₁ : ℚ),
  0 < Δ₀ → Δ₀ < v₀ → v₀ < (s - Δ₀ - 4 * l₁) / 5 →
  let a : ℚ := s + Δ₀ - v₀
  let d₀ : ℚ := max 0 (3 * v₀ - a / 2 + 2 * l₁)
  a > 4 * v₀ + 2 * Δ₀ + 4 * l₁ ∧
  0 ≤ d₀ ∧
  d₀ < v₀ - Δ₀)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro v D b g h h1 h2 h3 h4 h5 h6
    dsimp only
    omega
  · intros
    omega
  · intro K _ c d e f A B hK
    have : CharP K 3 := hK ▸ ringChar.charP K
    have inj : Function.Injective (fun x : K => x^3) := frobenius_inj K 3
    have eq (x y z w : K) : x^3 * y^3 = z^3 * w^3 ↔ x*y = z*w := by
      rw [← mul_pow, ← mul_pow]
      exact inj.eq_iff
    constructor
    · rintro ⟨h1,h2,hA|hB⟩ <;> apply sub_eq_zero.mpr <;> apply inj <;> dsimp only <;> rw [mul_pow,mul_pow]
      · apply mul_right_cancel₀ hA
        linear_combination f^3*h1 - d^3*h2
      · apply mul_right_cancel₀ hB
        linear_combination c^3*h2 - e^3*h1
    · intro _
      rw [eq,eq]
  · intro s d v l h1 h2 h3
    dsimp only
    exact ⟨by linarith, le_max_left _ _, max_lt (by linarith) (by linarith)⟩
