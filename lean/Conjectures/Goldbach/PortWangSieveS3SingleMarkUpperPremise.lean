import Mathlib
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Net
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Asymptotic

section

theorem Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise : (by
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
        ((interval N (N - p) (9 / 100) (25 / 128)).card : ℝ) 0)) / H N
    show Prop from
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        normalizedSieve N ≤ (4849867909025793 / 500000000000000 - 4271466465703 / 1000000000000000 : ℝ) + ε) := by
  classical
  exact WangS3.close (T := WangS3.Slices.fees (WangS3.Slices.zones 128))
    (B := WangS3.Slices.bad (WangS3.Slices.zones 128))
    WangS3.Slices.valid WangS3.Slices.cap (WangS3.Slices.geometry (by decide))
    (WangS3.Slices.all_fit _) (WangS3.Slices.all_sharp _) WangS3.Ledger.paid

end
