import Mathlib

theorem Conjectures.Goldbach.ExploreShapiroTauberianChebyshevDyadicShellBounds : (letI := Classical.propDecidable;
∀ (S : ℝ → ℝ) (c₁ c₂ x₀ lam x : ℝ), 0 < c₁ → c₁ ≤ c₂ → 0 < x₀ → c₂ / c₁ < lam → x₀ ≤ x → (∀ t : ℝ, x₀ ≤ t → c₁ * t ≤ S t ∧ S t ≤ c₂ * t) → (c₁ * lam - c₂) * x ≤ S (lam * x) - S x ∧ 0 < S (lam * x) - S x) := by
  intro S c₁ c₂ x₀ lam x hc₁ hc₂ hx₀ hratio hx hbounds
  have hcross : c₂ < lam * c₁ := (div_lt_iff₀ hc₁).mp hratio
  have hlam : 1 < lam := by nlinarith
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hscale : x ≤ lam * x := by nlinarith
  have hlower := (hbounds (lam * x) (hx.trans hscale)).1
  have hupper := (hbounds x hx).2
  have hdiff : (c₁ * lam - c₂) * x ≤ S (lam * x) - S x := by
    nlinarith
  have hcoefficient : 0 < c₁ * lam - c₂ := by nlinarith
  exact ⟨hdiff, lt_of_lt_of_le (mul_pos hcoefficient hxpos) hdiff⟩
