import Mathlib
import Main
import Conjectures.Goldbach.MovingShiftRoughSieveDistribution.Finish

theorem Conjectures.Goldbach.MovingShiftRoughSieveDistribution : (by
  classical
  exact
    ∀ A K : ℝ, 0 < A → 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,

    ∀ X : ℕ, Y ≤ 5*X → 2*X ≤ Y →
    ∀ c s : ℤ, c ≠ 0 → Even c → c.natAbs ≤ 2*Y → (s = 1 ∨ s = -1) →
    let I := Finset.Ioc X (2*X)
    let m := fun p : ℕ => (c+s*(p:ℤ)).toNat
    (∀ p ∈ I, Y ≤ 3*m p ∧ m p ≤ 2*Y) →
    let P := I.filter Nat.Prime

    let R := (Finset.Icc 2 Y).filter fun r => Nat.Prime r ∧ ¬ r ∣ c.natAbs ∧
      r^24 ≤ Y ∧ Y ≤ r^42
    let D := fun r : ℕ => (Finset.Icc 1 Y).filter fun d =>
      d^20 ≤ Y^9 ∧ Squarefree d ∧ Nat.Coprime d (r*c.natAbs)
    let E := fun r d : ℕ => (∑ p ∈ P.filter (fun p => r*d ∣ m p), Real.log p)
      - (X : ℝ) / Nat.totient (r*d)
    (∑ r ∈ R, ∑ d ∈ D r, K^(d.primeFactors.card) * |E r d|) ≤
      C * X / (Real.log Y)^A) := by
  exact Rough.distribution LFunction_eq_zero_re


