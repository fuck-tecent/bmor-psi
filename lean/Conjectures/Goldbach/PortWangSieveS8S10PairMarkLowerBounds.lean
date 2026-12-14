import Mathlib
import Main
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridSum

/-! Two marked prime divisors. The proof reuses the spectral and sieve estimates
of PortWangSieveSbbSameBandPairLowerPremise, with varying levels, four slices
for the loss and a separate allocation for the largest marks.

Uses and adapts work of logtrusoul and other contributors in
PortWangSieveSbbSameBandPairLowerPremise, RoughSemiprimeJointTenth and
WeakChenLi2026S2SieveLower, Goldbach-Proofs,
6e19901db9f24497b4ca988433f71cf64c686e4f, Apache-2.0. -/

theorem Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds : (by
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
    let survivedAt : ℕ → ℕ → ℝ → Prop := fun N m t =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ t → ¬ q ∣ m
    let normalized := fun (weight : ℕ → ℕ → ℝ) (N : ℕ) =>
      (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
        (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
          (Classical.propDecidable (hasSurvived N (N - p))))
        (weight N (N - p)) 0)) / H N
    let lower := fun (a : ℝ) (f : ℕ → ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → a - ε ≤ f N
    let upper := fun (a : ℝ) (f : ℕ → ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → f N ≤ a + ε
    show Prop from
      let A := fun N m : ℕ => interval N m (9 / 100) (31 / 200)
      let B := fun N m : ℕ => interval N m (31 / 200) (25 / 128)
      let C := fun N m : ℕ => interval N m (25 / 128) (29 / 125)
      (lower (872214265541087 / 500000000000000 + 1103947732167 / 62500000000000)
        (normalized fun N m => (((A N m).powersetCard 2).card : ℝ))) ∧
      (lower (1382621979308897 / 1000000000000000 + 5986965065431 / 1000000000000000)
        (normalized fun N m => (((B N m) ×ˢ (A N m)).card : ℝ))) ∧
      (lower (178112306973303 / 250000000000000)
        (normalized fun N m => (((C N m) ×ˢ (A N m)).card : ℝ)))) := by
  exact ⟨PM.Grid.lower_aa, PM.Grid.lower_ab, PM.Grid.lower_ac⟩
