import Mathlib
import Main
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Spectrum.Transform
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper.Distribution

/- Using the pinned Dirichlet GRH theorem and the high-modulus
bound of WeakChenLi2026S1SieveLower. -/
open WangS7


theorem Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper : (by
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
      upper (2207972642452751 / 1000000000000000)
        (normalized fun N m => ((interval N m (25 / 128) (29 / 125)).card : ℝ))) := by
  change WangS7.Compare.upper (25/128) (29/125) (2207972642452751/1000000000000000)
  exact WangS7.Compare.from_target (C := 22074/10000) le_rfl
    (by norm_num [WangS7.Compare.exponent]) (WangS7.single_mark_counts LFunction_eq_zero_re WeakChenS1.Geo.single_input)
