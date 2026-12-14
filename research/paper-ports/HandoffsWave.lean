import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def WangPhysicalModuliFromLogBounds : Prop :=
  by
    classical
    exact
      let θ : ℝ := 7 / 32
      show Prop from
        ∀ (ε x a U Q₁ Q₂ Q₃ : ℝ), 1 < x → 0 < a → 0 < U → 0 < Q₁ → 0 < Q₂ → 0 < Q₃ →
          let aExp := Real.log a / Real.log x
          let u := Real.log U / Real.log x
          let q₁ := Real.log Q₁ / Real.log x
          let q₂ := Real.log Q₂ / Real.log x
          let q₃ := Real.log Q₃ / Real.log x
          (q₁ < u - ε ∧
            2 * u + q₂ + 2 * q₃ < 1 - 8 * ε ∧
            aExp * θ + u + q₁ + 5 * q₂ + 2 * q₃ < 2 - 15 * ε ∧
            (1 + 2 * θ) * u + q₁ + (5 - 2 * θ) * q₂ + (2 + 2 * θ) * q₃ < 2 - 15 * ε) →
          (Q₁ < U / x ^ ε ∧
            U ^ 2 * Q₂ * Q₃ ^ 2 < x ^ (1 - 8 * ε) ∧
            a ^ θ * U * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε) ∧
            (U * Q₃ / Q₂) ^ (2 * θ) * U * Q₁ * Q₂ ^ 5 * Q₃ ^ 2 < x ^ (2 - 15 * ε))

def WangExcludedSemiprimeTruncationReduction : Prop :=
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
      let e : ℝ → ℕ → Finset (ℕ × ℕ × ℕ) := fun b N =>
        ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter
          (fun (p, r, q) => p.Prime ∧ r.Prime ∧ q.Prime ∧ p + r * q = N ∧
            (q : ℝ) ^ b < (r : ℝ) ∧ r ≤ q)
      let upper : (ℕ → ℝ) → ℝ → Prop := fun f c =>
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → f N ≤ c + ε
      show Prop from
        ∀ (a b : ℝ) (B : ℕ), 3 ≤ B →
          upper (fun N =>
            (((e b N).filter (fun x => (N : ℝ) / Real.log (N : ℝ) ^ B ≤
               (x.2.1 : ℝ) * x.2.2)).card : ℝ) / H N) a →
          upper (fun N => ((e b N).card : ℝ) / H N) a

def WangRoughRepeatedPrimeLoss : Prop :=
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
      let roughRepeated : ℕ → Finset ℕ := fun N =>
        ((Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)).filter
          (fun p => ¬ Squarefree (N - p) ∧
            ∀ q ∈ (N - p).primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ))
      show Prop from
        Filter.Tendsto (fun N => ((roughRepeated N).card : ℝ) / H N)
          Filter.atTop (nhds (0 : ℝ))

def Section4AllOddPrimeNormalizationLower : Prop :=
  by
    classical
    exact
      ∀ (N : ℕ) (z : ℝ),
        let primes := (Finset.range (⌊z⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ 3 ≤ q ∧ (q : ℝ) ≤ z)
        let factor := fun q : ℕ => 1 - 1 / ((q : ℝ) - 1)
        (∏ q ∈ primes, factor q) ≤ ∏ q ∈ primes.filter (fun q => ¬ q ∣ N), factor q

def Section4FourFactorMediumCutoff : Prop :=
  by
    classical
    exact
      ∀ {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) {z y N b : ℝ},
        0 < z → z < y →
        (∀ i ∈ s, 1 ≤ f i) → (∀ i ∈ s, z < f i) →
        4 ≤ s.card → (∏ i ∈ s, f i) ≤ N →
        N ≤ Real.exp b → Real.exp b < z * y ^ 3 →
        2 ≤ (s.filter (fun i => f i ≤ y)).card

def Section4NormalizedBudgetFromRawComparison : Prop :=
  by
    classical
    exact
      ∀ {scale ordinary principal character endpoint desired B M R E : ℝ},
        0 < scale → B ≤ ordinary / scale →
        principal / scale ≤ M → character / scale ≤ R → endpoint / scale ≤ E →
        0 < B - M - R - E →
        ordinary - principal - character - endpoint ≤ desired →
        0 < desired

def BooleanAnfQuadraticCubeEquivalence : Prop :=
  by
    classical
    exact
      ∀ (K : Type*) [Field K] (Φ : Polynomial K → ZMod 2),
        (∀ x a b c : Polynomial K,
          Φ x + Φ (x + a) + Φ (x + b) + Φ (x + c) +
          Φ (x + a + b) + Φ (x + a + c) + Φ (x + b + c) + Φ (x + a + b + c) = 0) ↔
        (∀ (ds : Fin 3 → Polynomial K) (x : Polynomial K),
          (∑ ε : Fin 3 → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0)

def BooleanAnfAdditivePullback : Prop :=
  by
    classical
    exact
      ∀ (V W : Type*) [AddCommGroup V] [AddCommGroup W] (D : ℕ)
        (T : V →+ W) (Φ : W → ZMod 2),
        (∀ (ds : Fin (D + 1) → W) (x : W),
          (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0) →
        ∀ (ds : Fin (D + 1) → V) (x : V),
          (∑ ε : Fin (D + 1) → Bool, (Φ ∘ T) (x + ∑ i, if ε i then ds i else 0)) = 0

def BooleanAnfTranslationInvariance : Prop :=
  by
    classical
    exact
      ∀ (V : Type*) [AddCommGroup V] (D : ℕ) (Φ : V → ZMod 2),
        (∀ (ds : Fin (D + 1) → V) (x : V),
          (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0) →
        ∀ (c : V) (ds : Fin (D + 1) → V) (x : V),
          (∑ ε : Fin (D + 1) → Bool, (fun y => Φ (y + c)) (x + ∑ i, if ε i then ds i else 0)) = 0

def WangSieveNormalizationGrowth : Prop :=
  by
    classical
    exact
      let universal := ∏' p : ℕ,
        (1 - (if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0))
      let localFactor := fun N : ℕ =>
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let H := fun N : ℕ => (universal * localFactor N) * (N : ℝ) / Real.log (N : ℝ) ^ 2
      0 < universal ∧ Filter.Tendsto H Filter.atTop Filter.atTop

def ChenGlobalHandoffAssembly : Prop :=
  by
    classical
    exact
      let target := fun N : ℕ =>
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
          ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧ N = p + q * r
      ∀ handoff : ℝ,
        (∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4000000000000000000 →
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) →
        (∀ N : ℕ, Even N → (42.83 : ℝ) ≤ Real.log (N : ℝ) →
          Real.log (N : ℝ) ≤ handoff → target N) →
        (∀ N : ℕ, Even N → handoff ≤ Real.log (N : ℝ) → target N) →
        ∀ N : ℕ, 4 ≤ N → Even N → target N

end
end GoldbachPaperPorts
