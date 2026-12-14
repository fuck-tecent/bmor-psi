import Mathlib

theorem Conjectures.JoshiAbc.LlzLocalReciprocity : (∀ (α β g u v : ℂ), u ≠ 0 →
  let P : ℂ → ℂ → ℂ := fun a b =>
    ((1 + a^2*b) * (1 + g^2*a^2*b) - g*(α + β)*a*(1 + a^2)*b) /
      ((1 - b) * (1 - α^2*a^2*b) * (1 - β^2*a^2*b) * (1 - a^4*b))
  P u v = P u⁻¹ (u^4*v)) := by
  intro α β g u v hu
  have hnum : (1 + u ^ 2 * v) * (1 + g ^ 2 * u ^ 2 * v) - g * (α + β) * u * (1 + u ^ 2) * v =
      (1 + u⁻¹ ^ 2 * (u ^ 4 * v)) * (1 + g ^ 2 * u⁻¹ ^ 2 * (u ^ 4 * v)) -
        g * (α + β) * u⁻¹ * (1 + u⁻¹ ^ 2) * (u ^ 4 * v) := by
    field_simp
    ring
  have hden : (1 - v) * (1 - α ^ 2 * u ^ 2 * v) * (1 - β ^ 2 * u ^ 2 * v) * (1 - u ^ 4 * v) =
      (1 - u ^ 4 * v) * (1 - α ^ 2 * u⁻¹ ^ 2 * (u ^ 4 * v)) * (1 - β ^ 2 * u⁻¹ ^ 2 * (u ^ 4 * v)) *
        (1 - u⁻¹ ^ 4 * (u ^ 4 * v)) := by
    field_simp <;> ring
  dsimp only
  rw [hnum, hden]
