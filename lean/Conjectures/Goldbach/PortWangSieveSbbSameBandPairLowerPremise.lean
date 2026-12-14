import Mathlib
import Main
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PairComplete
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.BBFinal

/- A two-mark lower sieve with a cutoff on the first pair of ordinary factors.
The distribution estimate uses two Fourier completions, a spectral estimate
on separated profiles and the pinned project theorem on Dirichlet zeros.
The price of the discarded branches is bounded by a finite rational grid.

Uses and adapts the work of logtrusoul and other contributors in
RoughSemiprimeJointTenth, PortWangSieveS1BaseCountLowerPremise,
WeakChenLi2026S2SieveLower and Dyadic2kLitHighModulusGhClosure,
Goldbach-Proofs, 64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The support modules give the individual sources. -/

theorem Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
      m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
    let normalizedSieve : ℕ → ℝ := fun N =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
      (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
        (Classical.propDecidable (hasSurvived N (N - p))))
        (((interval N (N - p) (31 / 200) (25 / 128)).powersetCard 2).card : ℝ) 0)) / H N
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        (228061287264107 / 1000000000000000 : ℝ) - ε ≤ normalizedSieve N) := by
  exact BB.Count.finish LFunction_eq_zero_re BB.First.good
