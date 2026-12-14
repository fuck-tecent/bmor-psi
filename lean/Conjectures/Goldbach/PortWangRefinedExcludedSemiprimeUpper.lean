import Mathlib
import Main
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.Outcome
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.Bilinear
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.Unweight

/-! Count excluded semiprimes on the balanced strip. We decompose
both prime coordinates on the central bricks and use a lower level
of distribution for the two short endpoint ranges.

Uses and adapts the proofs of logtrusoul and other contributors in
our companion proof of PortWangRefinedOccupationAsymptoticUpperPremise,
PortWangSieveSbbSameBandPairLowerPremise, RoughSemiprimeJointTenth and
WeakChenLi2026S2SieveLower, Goldbach-Proofs, Apache-2.0. -/

theorem Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper : (by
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
        ((excluded N).card : ℝ) / denominator N ≤ (678273257 / 100000000 : ℝ) * Real.log (1 / b) + ε) := by

  intro _ _ _ _ _ excluded _ ε he
  have h := EX.result (fun J => EX.unweight J 31 (EX.theta_bound J 31)) he
  rw [show (6.78273257:ℝ) = 678273257/100000000 by norm_num] at h
  have hset : excluded = EX.excluded := by
    funext N
    ext t
    simp only [excluded, EX.excluded, Finset.mem_filter]
    rfl
  rw [hset]
  exact Filter.eventually_atTop.1 h
