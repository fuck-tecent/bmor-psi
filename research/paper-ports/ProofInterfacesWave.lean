import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def WangTruncatedPrimeTuplesNormalizedLimit : Prop :=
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
      show Prop from
        ∀ (boxes : ℕ → Finset (List ℕ)) (k R : ℕ), 3 ≤ k →
          (∀ N xs, xs ∈ boxes N → ∀ p ∈ xs, p.Prime) →
          (∀ N xs, xs ∈ boxes N → xs.length ≤ R) →
          (∀ N xs, xs ∈ boxes N → xs.prod ≤ Nat.floor ((N : ℝ) / Real.log (N : ℝ) ^ k)) →
          Filter.Tendsto (fun N => ((boxes N).card : ℝ) / H N) Filter.atTop (nhds (0 : ℝ))

def WangLargeExcludedSemiprimesRoughness : Prop :=
  by
    classical
    exact
      let largeExcluded : ℝ → ℕ → ℕ → Finset (ℕ × ℕ × ℕ) := fun b B N =>
          (((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter
            (fun (p, r, q) => p.Prime ∧ r.Prime ∧ q.Prime ∧ p + r * q = N ∧
              (q : ℝ) ^ b < (r : ℝ) ∧ r ≤ q)).filter
            (fun x => (N : ℝ) / Real.log (N : ℝ) ^ B ≤ (x.2.1 : ℝ) * x.2.2)
      show Prop from
        ∀ (b κ : ℝ), 0 < b → κ < b / (1 + b) →
          ∀ B : ℕ, Filter.Eventually (fun N : ℕ => ∀ x ∈ largeExcluded b B N,
            (N : ℝ) ^ κ ≤ (x.2.1 : ℝ) ∧ (N : ℝ) ^ κ ≤ (x.2.2 : ℝ)) Filter.atTop

def WangBandCorrectionDirectedIntegral : Prop :=
  by
    classical
    exact
      ∀ (d M : ℕ), 0 < M →
        ∀ (lo hi : Fin d → ℕ) (loLast hiLast : ℕ), (∀ i, 0 < lo i) → 0 < loLast →
        let band : Set (Fin d → ℝ) :=
          {t | (∀ i, t i ∈ Set.Ico ((lo i : ℝ) / M) ((hi i : ℝ) / M)) ∧
            1 - (∑ i, t i) ∈ Set.Ico ((loLast : ℝ) / M) ((hiLast : ℝ) / M)}
        let assignments : Finset ((Fin d → ℕ) × ℕ) :=
          Fintype.piFinset (fun i => Finset.Ico (lo i) (hi i)) ×ˢ Finset.Ico loLast hiLast
        let cell : (Fin d → ℕ) → ℕ → Set (Fin d → ℝ) := fun a last =>
          {t | (∀ i, t i ∈ Set.Ico ((a i : ℝ) / M) (((a i : ℝ) + 1) / M)) ∧
            1 - (∑ i, t i) ∈ Set.Ico ((last : ℝ) / M) (((last : ℝ) + 1) / M)}
        let density : (Fin d → ℝ) → ℝ := fun t =>
          (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))
        let ceiling : (Fin d → ℕ) → ℕ → ℝ := fun a last =>
          (∏ i, (M : ℝ) / a i) * ((M : ℝ) / last)
        (∫ t in band, density t) ≤
          ∑ a ∈ assignments, ceiling a.1 a.2 * MeasureTheory.volume.real (cell a.1 a.2)

def OrdinaryRosserSignedEnclosure : Prop :=
  by
    classical
    exact
      ∀ (divisors : Finset (List ℕ)) {mass : List ℕ → ℝ},
        (∀ d ∈ divisors, 0 ≤ mass d) →
        ∀ {certain actual possible : List ℕ → Prop},
        (∀ d ∈ divisors, certain d → actual d) →
        (∀ d ∈ divisors, actual d → possible d) →
        let signedSum := fun accepted : List ℕ → Prop =>
          ∑ d ∈ divisors, if accepted d then (if d.length % 2 = 0 then mass d else -mass d) else 0
        signedSum (fun d => if d.length % 2 = 0 then certain d else possible d) ≤ signedSum actual ∧
          signedSum actual ≤ signedSum (fun d => if d.length % 2 = 0 then possible d else certain d)

def MarkedBandWeightedPartition : Prop :=
  by
    classical
    exact
      ∀ {count : ℕ} (edge : ℕ → ℝ), Monotone edge →
        ∀ (marks : Finset ℕ) (weight : ℕ → ℝ),
        (∀ p ∈ marks, edge 0 < (p : ℝ) ∧ (p : ℝ) ≤ edge count) →
        (∑ p ∈ marks, weight p) =
          ∑ i : Fin count, ∑ p ∈ marks.filter
            (fun p : ℕ => edge i.val < (p : ℝ) ∧ (p : ℝ) ≤ edge (i.val + 1)), weight p

def MarkedMomentIntegerWeightTransport : Prop :=
  by
    classical
    exact
      ∀ {α : Type*} (paths : List α) (count integerWeight : α → ℕ) (weight : α → ℝ) {denominator : ℝ},
        0 < denominator →
        (∀ path ∈ paths, weight path ≤ (integerWeight path : ℝ) / denominator) →
        (paths.map fun path => (count path : ℝ) / 16 * weight path).sum ≤
          ((paths.map fun path => count path * integerWeight path).sum : ℝ) / (16 * denominator)

def CharTwoDegreeLtShiftedDivisibilityCount : Prop :=
  by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (n : ℕ) (D : Polynomial K),
        D.Monic → D.natDegree ≤ n → ∀ u : Polynomial K,
          Nat.card {F : Polynomial.degreeLT K n // D ∣ F.1 + u} =
            Fintype.card K ^ (n - D.natDegree)

def CharTwoShiftedLargeDivisorDensity : Prop :=
  (by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (d j₀ : ℕ)
          (U : Finset (Polynomial K)) (B : Polynomial K),
        B.Monic → (∀ v ∈ U, v.natDegree < d) →
          let q : ℝ := (Fintype.card K : ℝ)
          let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
          let M := {f : Polynomial K // f.Monic ∧ f.natDegree = d}
          (Nat.card {f : M // ∃ v ∈ U, ∃ P ∈ support (f.1 + v), j₀ < P.natDegree ∧ P ∣ B} : ℝ) /
            q ^ d ≤ (U.card : ℝ) * (B.natDegree : ℝ) * q ^ (-(j₀ : ℤ))) ∧
  (by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2] (D j₀ : ℕ)
          (U : Finset (Polynomial K)) (B : Polynomial K),
        B.Monic → (∀ v ∈ U, v.natDegree < D) →
          let q : ℝ := (Fintype.card K : ℝ)
          let support := fun f : Polynomial K => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
          (Nat.card {f : Polynomial.degreeLT K D //
              ∃ v ∈ U, ∃ P ∈ support (f.1 + v), j₀ < P.natDegree ∧ P ∣ B} : ℝ) /
            q ^ D ≤ (U.card : ℝ) * (B.natDegree : ℝ) * q ^ (-(j₀ : ℤ)))

def Section4Proposition41 : Prop :=
  ∀ N : ℕ, Even N → 43 ≤ Real.log (N : ℝ) → Real.log (N : ℝ) ≤ 4600 →
      ∃ p : ℕ, p.Prime ∧ p < N ∧
        ((N - p).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ N - p = q * r)

def Section4OddSieveCoefficient : Prop :=
  by
    classical
    exact
      ∀ (z y : ℝ) (N p : ℕ), Even N → p < N → p.Prime → p.Coprime N →
        let m := N - p
        let factors := m.primeFactors
        let medium := factors.filter (fun q : ℕ => z < (q : ℝ) ∧ (q : ℝ) ≤ y)
        let repeated := factors.filter (fun q : ℕ => z < (q : ℝ) ∧ q ^ 2 ∣ m)
        let weight := 1 - (medium.card : ℝ) / 2 - (repeated.card : ℝ)
        (if 2 ≤ m ∧ (∀ q ∈ factors, z < (q : ℝ)) then weight else 0) =
          (if 2 ≤ m ∧ (∀ q ∈ factors, Odd q → z < (q : ℝ)) then weight else 0)

end
end GoldbachPaperPorts
