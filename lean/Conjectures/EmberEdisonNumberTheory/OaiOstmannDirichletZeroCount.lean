import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.CharacterFullZeroCount

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterFullZeroCount.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount :
    (by
  classical
  exact
    ∀ (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ (T : ℝ) (S : Finset ℂ), 0 ≤ T →
      (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T) →
      letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
      S.sum (fun z => (MeromorphicOn.divisor χ.LFunction Set.univ z : ℝ)) ≤
        (32 / Real.log (14 / 13)) * (T + 1) * Real.log ((q : ℝ) * (T + 2))) := by
  intro q hq χ hprim hnon T S hT hS
  exact OAI.Ostmann.PrimitiveComplexCharacter.full_zero_sum_rate
    ⟨q, hq, χ, hprim, hnon⟩ T hT S hS
