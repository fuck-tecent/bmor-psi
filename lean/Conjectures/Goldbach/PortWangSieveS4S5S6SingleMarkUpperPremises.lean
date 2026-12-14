import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Distribution
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Main

section

theorem Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises : (by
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
    let normalizedSieve : ℝ → ℝ → ℕ → ℝ := fun a b N =>
      (∑ p ∈ Finset.range N,
        @ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
          (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
            (Classical.propDecidable (hasSurvived N (N - p))))
          ((interval N (N - p) a b).card : ℝ) 0) / H N
    let upper : ℝ → ℝ → ℝ → Prop := fun a b c =>
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → normalizedSieve a b N ≤ c + ε
    show Prop from
      upper (25 / 128) (1 / 4) (3259340659879813 / 1000000000000000) ∧
      upper (1 / 4) (57 / 224) (272399240070581 / 1000000000000000) ∧
      upper (57 / 224) (29 / 100) (459350772621713 / 200000000000000)) := by
  exact WangS4.upper_frozen (WangS4.single_mark_counts LFunction_eq_zero_re)

end
