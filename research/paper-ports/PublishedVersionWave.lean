import Mathlib

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def LinnikWeightedNineShiftSecondMoment : Prop :=
  by
    classical
    exact
      let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      let cutoff : ℕ := 1208925207928610747318272
      ∀ N : ℕ, cutoff < N → Even N →
        let L := Nat.log 2 (N / 8)
        let energy : ℝ := 3 * (N : ℝ) / 8
        let primes := (Finset.range (N + 1)).filter Nat.Prime
        let T : ℝ → ℂ := fun α =>
          ∑ p ∈ primes,
            (((Real.log (p : ℝ) * Real.sin (Real.pi * (p : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
              e ((p : ℝ) * α))
        let G : ℝ → ℂ := fun α =>
          ∑ j ∈ Finset.Icc 1 L, e (((2 : ℕ) ^ j : ℕ) * α)
        let ε : ℝ :=
          (2 * Real.pi ^ 2 / 3) * (3 / (16 * (L : ℝ)) + 9 / (2 * (L : ℝ) ^ 2)) +
            2 * Real.log (N : ℝ) ^ 2 / (Real.pi * Real.sqrt (N : ℝ))
        (∫ α in (0 : ℝ)..1, ‖T α * G α ^ 9‖ ^ 2) / (2 * energy * (L : ℝ) ^ 18) <
          2 * (1 - ε) ^ 2

def WangRefinedExcludedSemiprimeAsymptoticPremise : Prop := by
  classical
  exact
    let b : ℝ := 93241 / 125000
    let primeDefect : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universalFactor : ℝ := ∏' p : ℕ, (1 - primeDefect p)
    let divisorFactor : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let denominator : ℕ → ℝ := fun N =>
      universalFactor * divisorFactor N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let excluded : ℕ → Finset (ℕ × ℕ × ℕ) := fun N =>
      ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter
        (fun (p, r, q) => p.Prime ∧ r.Prime ∧ q.Prime ∧ p + r * q = N ∧
          (q : ℝ) ^ b < (r : ℝ) ∧ r ≤ q)
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        ((excluded N).card : ℝ) / denominator N ≤ (678273257 / 100000000 : ℝ) * Real.log (1 / b) + ε

end

end GoldbachPaperPorts
