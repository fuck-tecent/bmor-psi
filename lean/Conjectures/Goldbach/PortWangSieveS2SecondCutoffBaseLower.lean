import Mathlib
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Settlement
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Tail
import Main

section

theorem Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower : (by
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
      lower (215509262438483 / 31000000000000)
        (normalized fun N m => @ite ℝ (survivedAt N m (31 / 200))
          (Classical.propDecidable _) 1 0)) := by
  exact WangS2.frozen (WangS2.Tail.conclude LFunction_eq_zero_re WangS2.Tail.proved)

end
