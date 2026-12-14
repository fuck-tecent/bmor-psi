import Mathlib
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.FiniteModel
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart044

/- The supporting results adapt the work of Christopher Atherfold, Maxim Gerspach,
and Jad Hamdan. Their project is distributed under Apache License Version 2.0.
The complete license is in the project root LICENSE and the source archive.
Upstream: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. -/

theorem Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture : (letI := Classical.propDecidable;
∃ (c_low c_high : ℝ) (N₀ : ℕ),
  0 < c_low ∧ c_low ≤ c_high ∧ 16 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N →
    (let P : Finset ℕ := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime);
     let avgL1 : ℝ :=
       ((1 : ℝ) / ((2 : ℝ) ^ P.card)) *
         (∑ eps : (↥P → Bool),
           |∑ n ∈ (Finset.Icc 1 N).filter
               (fun n : ℕ => ∀ p ∈ P, ¬(p ^ 2 ∣ n)),
             ∏ p ∈ P.attach.filter (fun p => (p.1 ∣ n)),
               (if eps p then (1 : ℝ) else (-1 : ℝ))|);
     c_low * Real.sqrt (N : ℝ) /
         ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 4)) ≤ avgL1 ∧
     avgL1 ≤
       c_high * Real.sqrt (N : ℝ) /
         ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 4)))) := by
  exact tested_full_harper_entry RMF.harper_low_moments_rademacher
