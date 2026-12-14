import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.SetTheory.Cardinal.Finite

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def WangSieveS1BaseCountLowerPremise : Prop :=
  by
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
      let normalizedSieve : ℕ → ℝ := fun N =>
        (∑ p ∈ Finset.range N, (@ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
        (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
          (Classical.propDecidable (hasSurvived N (N - p))))
          1 0)) / H N
      show Prop from
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
          (9356847524533 / 750000000000 : ℝ) - ε ≤ normalizedSieve N

def WangSieveS3SingleMarkUpperPremise : Prop :=
  by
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
          normalizedSieve N ≤ (4849867909025793 / 500000000000000 - 4271466465703 / 1000000000000000 : ℝ) + ε

def WangSieveSbbSameBandPairLowerPremise : Prop :=
  by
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
          (228061287264107 / 1000000000000000 : ℝ) - ε ≤ normalizedSieve N

def AllEvenWeightedCutoffConversion : Prop :=
  by
    classical
    exact
      ∀ (b : ℝ) (N : ℕ) (f : ℝ → ℝ) (s : ℝ),
        (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ s) →
        let available := fun m : ℕ =>
          m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r * q
        let admissible := fun m : ℕ =>
          m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ b
        let excluded := fun m : ℕ =>
          ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r * q ∧ (q : ℝ) ^ b < (r : ℝ)
        let primesFor := fun P : ℕ → Prop => (Finset.range N).filter (fun p => p.Prime ∧ P (N - p))
        let weight := fun p : ℕ => Real.log (p : ℝ) * f (((N - p : ℕ) : ℝ) / (N : ℝ))
        (∑ p ∈ primesFor available, weight p) ≤
          ((primesFor admissible).card : ℝ) * (Real.log (N : ℝ) * s) + ∑ p ∈ primesFor excluded, weight p

def AllEvenQuadraticExponentialTail : Prop :=
  by
    classical
    exact
      ∀ {κ L₀ L : ℝ}, 0 < L₀ → 2 ≤ κ * L₀ → L₀ ≤ L →
        L ^ 2 * Real.exp (-κ * L) ≤ L₀ ^ 2 * Real.exp (-κ * L₀)

def CharTwoShiftedPrimeDegreeBandDensity : Prop :=
  by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d a b : ℕ) (v : Polynomial K),
        v.natDegree < d → 1 ≤ a →
          let q : ℝ := (Fintype.card K : ℝ)
          let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
          let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
          (Nat.card {f : M // ∃ P ∈ support (f.1 + v), a ≤ P.natDegree ∧ P.natDegree ≤ b} : ℝ) /
            q ^ d ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ)

def CharTwoShiftedSquarefullDegreeTail : Prop :=
  by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d hstar : ℕ) (v : Polynomial K),
        v.natDegree < d →
          let q : ℝ := (Fintype.card K : ℝ)
          let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
          let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
          let mult := fun f P : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).count P
          let squarefull := fun f : Polynomial K =>
            ∏ P ∈ (support f).filter (fun P => 2 ≤ mult f P), P ^ mult f P
          (Nat.card {f : M // hstar < (squarefull (f.1 + v)).natDegree} : ℝ) /
            q ^ d ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * q ^ (-(hstar : ℝ) / 2)

def CharTwoShiftedSmoothSquarefreeRankinTail : Prop :=
  by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d j₀ D₀ : ℕ) (v : Polynomial K),
        v.natDegree < d → ∀ α : ℝ, 0 < α →
          let q : ℝ := (Fintype.card K : ℝ)
          let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
          let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
          let mult := fun f P : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).count P
          let squarefreePart := fun f : Polynomial K =>
            ∏ P ∈ (support f).filter (fun P => mult f P = 1), P
          let smallSquarefreePart := fun f : Polynomial K =>
            ∏ P ∈ (support (squarefreePart f)).filter (fun P => P.natDegree ≤ j₀), P
          (Nat.card {f : M // D₀ < (smallSquarefreePart (f.1 + v)).natDegree} : ℝ) /
            q ^ d ≤ q ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * q ^ (α * (j₀ : ℝ)))

end
end GoldbachPaperPorts
