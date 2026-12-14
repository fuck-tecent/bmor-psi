import Mathlib
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.BilinearBounds
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.PrimeTrace
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.MajorArcs
import Conjectures.Goldbach.CubicFrobeniusTraceUniformAdditiveSaving.TwistedSums

/- Vaughan.UnderShort -/
section

open NumberField CMGold
namespace CubicTrace

theorem of_short_hecke (hh : ShortHeckeHyp (CyclotomicField 3 ℚ)) : (by
  classical
  exact
    let D : ℕ → ℝ := fun p =>
      if p.Prime ∧ 3 < p ∧ p % 3 = 1 then
        if ∃ u : ℕ, u < p ∧ (u ^ (3 : ℕ)) % p = 2 then
          -(2 / 3 : ℝ) * Real.log (p : ℝ)
        else (1 / 3 : ℝ) * Real.log (p : ℝ)
      else 0
    let T : ℕ → ℝ → ℂ := fun X a =>
      ∑ p ∈ Finset.range (X + 1),
        (D p : ℂ) * Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ η < 1 ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ a : ℝ, ‖T X a‖ ≤ C * Real.rpow (X : ℝ) (1 - η)) := by
  let K := CyclotomicField 3 ℚ
  let : IsCyclotomicExtension {3} ℚ K :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  obtain ⟨σ, hσ, N, h⟩ := CubicArcs.combine (qPrimeCoeff (ξ₃ K))
    (trace_major_arc K (twisted_prime_power K hh))
    (CubicVaughan.trace_minor_arc (ξ₃ K) (norm_ξ₃_le K) (cubic_additive_saving K))
  exact trace_close K 1 σ zero_lt_one hσ N h

end CubicTrace

end
