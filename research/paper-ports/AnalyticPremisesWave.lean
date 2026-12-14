import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def LinnikFouradicLaplaceAnalyticPremise : Prop :=
  by
    classical
    exact
      let grh : Prop :=
          ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
            1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
      let goldbach : ℕ → Prop := fun N =>
        Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
      let exceptional : ℝ → ℕ := fun X =>
        ((Finset.range (Nat.floor X + 1)).filter
          (fun N => 4 ≤ N ∧ Even N ∧ ¬ goldbach N)).card
      show Prop from grh →
        ∀ Y : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ Y →
          (exceptional Y : ℝ) - (exceptional (Y / 4) : ℝ) ≤
            (777 / 100 : ℝ) * Real.sqrt Y * (Real.log Y) ^ 3

def LinnikEighteenAboveBridgeAnalyticPremise : Prop :=
  by
    classical
    exact
      let grh : Prop :=
          ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
            1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
      show Prop from grh →
        ∀ N : ℕ, ((2 ^ 19 - 2) * 2 ^ 61 + 4 * 10 ^ 18) < N → Even N →
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ,
            ks.length = 18 ∧ (∀ k ∈ ks, 1 ≤ k) ∧ N = p + q + (ks.map (2 ^ ·)).sum

def WangExcludedSemiprimeAsymptoticPremise : Prop :=
  by
    classical
    exact
      let b : ℝ := 37301 / 50000
      let primeDefect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
      let universalFactor : ℝ := ∏' p : ℕ, (1 - primeDefect p)
      let divisorFactor : ℕ → ℝ := fun N =>
        ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      let denominator : ℕ → ℝ := fun N =>
        universalFactor * divisorFactor N * (N : ℝ) / Real.log (N : ℝ) ^ 2
      let excluded : ℕ → Finset (ℕ × ℕ × ℕ) := fun N =>
        ((Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))).filter
          (fun (p, r, q) => p.Prime ∧ r.Prime ∧ q.Prime ∧ p + r * q = N ∧
            (q : ℝ) ^ b < (r : ℝ) ∧ r ≤ q)
      show Prop from
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
          ((excluded N).card : ℝ) / denominator N ≤ (6783 / 1000 : ℝ) * Real.log (1 / b) + ε

def ShiftTwoWuCountLower : Prop :=
  by
    classical
    exact
      let c₂ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)
        let unit := fun x : ℕ => 2 * c₂ * (x : ℝ) / (Real.log (x : ℝ)) ^ 2
        let chenCount := fun x : ℕ =>
          (@Finset.filter ℕ (fun p =>
            p.Prime ∧ ((p + 2).Prime ∨
              ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p + 2 = r * q))
          (fun p => @instDecidableAnd _ _ (Nat.decidablePrime p) (Classical.propDecidable _))
          (Finset.range (x + 1))).card
        Filter.Eventually (fun x : ℕ => (1104 / 1000 : ℝ) * unit x ≤ (chenCount x : ℝ)) Filter.atTop

def ShiftTwoWeiWedgeUpper : Prop :=
  by
    classical
    exact
      let c₂ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p.val : ℝ) - 1) ^ 2)
        let unit := fun x : ℕ => 2 * c₂ * (x : ℝ) / (Real.log (x : ℝ)) ^ 2
        let wedgeCount := fun x : ℕ =>
          ((Finset.range (x + 1)).filter (fun p =>
             p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ p + 2 = r * q ∧
               (q : ℝ) ^ (18 / 25 : ℝ) < (r : ℝ))).card
        ∀ ε : ℝ, 0 < ε → Filter.Eventually (fun x : ℕ =>
          (wedgeCount x : ℝ) ≤ (327 / 100 * Real.log (1 / (18 / 25 : ℝ)) + ε) * unit x) Filter.atTop

def ChenFactorCutoffCountSplit : Prop :=
  by
    classical
    exact
      ∀ (b : ℝ) (N : ℕ),
        let d12 := (@Finset.filter ℕ (fun p =>
          p.Prime ∧ ((N - p).Prime ∨
            ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q))
          (fun p => @instDecidableAnd _ _ (Nat.decidablePrime p) (Classical.propDecidable _))
          (Finset.range N)).card
        let d := (@Finset.filter ℕ (fun p =>
          p.Prime ∧ ((N - p).Prime ∨
            ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q ∧ (r : ℝ) ≤ (q : ℝ) ^ b))
          (fun p => @instDecidableAnd _ _ (Nat.decidablePrime p) (Classical.propDecidable _))
          (Finset.range N)).card
        let bad := ((Finset.range N).filter (fun p =>
          p.Prime ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q ∧ (q : ℝ) ^ b < (r : ℝ))).card
        d12 = d + bad

def BinaryPolynomialSquareDivisorFrobeniusGcd : Prop :=
  by
    classical
    exact
      ∀ D F : Polynomial (ZMod 2),
        let even : Polynomial (ZMod 2) :=
          ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))
        let odd : Polynomial (ZMod 2) :=
          ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))
        D ^ 2 ∣ F ↔ D ∣ EuclideanDomain.gcd even odd

def BinaryPolynomialSquareDivisorCrtClass : Prop :=
  by
    classical
    exact
      ∀ (ι : Type*) (S : Finset ι) (d h : ι → Polynomial (ZMod 2))
          (r F : Polynomial (ZMod 2)),
        (∀ i ∈ S, d i ^ 2 ∣ r + h i) →
        ((∀ i ∈ S, d i ^ 2 ∣ F + h i) ↔ (S.lcm d) ^ 2 ∣ F - r)

def BinaryPolynomialSquareClassAffineQuotient : Prop :=
  by
    classical
    exact
      ∀ (D d r h G : Polynomial (ZMod 2)),
        d.Monic → d ∣ D → d ^ 2 ∣ r + h →
        Polynomial.divByMonic (D ^ 2 * G + r + h) (d ^ 2) =
          (Polynomial.divByMonic D d) ^ 2 * G + Polynomial.divByMonic (r + h) (d ^ 2)

def WangSignedWeightAsymptoticPremise : Prop :=
  by
    classical
    exact
      let H := fun N : ℕ =>
        (∏' p : ℕ, (1 - (if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0))) *
          (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (N : ℝ) / Real.log (N : ℝ) ^ 2
      let classify := fun (N q : ℕ) =>
        (if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
         else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
         else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
         else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
         else 4 : Fin 5)
      let weight := fun (N p : ℕ) =>
        let m := N - p
        let classes := m.primeFactorsList.map (classify N)
        let a := classes.count 0
        let b := classes.count 1
        let r : ℤ := a
        let d₀ := r + (b : ℤ)
        let s := d₀ + (classes.count 2 : ℤ)
        let t := s + (classes.count 3 : ℤ)
        let admissible := p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
          (∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ))
        @ite ℤ admissible (Classical.propDecidable admissible)
          (6 + (if a = 0 then 1 else 0) - 2 * t - d₀ - s +
            r * (d₀ + s - r - 1) + (b.choose 2 : ℤ)) 0
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        (520024 / 100000 : ℝ) - ε ≤
          ((∑ p ∈ Finset.range N, weight N p : ℤ) : ℝ) / H N / 7

def WangHighRankCorrectionAsymptoticPremise : Prop :=
  by
    classical
    exact
      let H := fun N : ℕ =>
        (∏' p : ℕ, (1 - (if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0))) *
          (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (N : ℝ) / Real.log (N : ℝ) ^ 2
      let classify := fun (N q : ℕ) =>
        (if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
         else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
         else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
         else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
         else 4 : Fin 5)
      let weight := fun (N p : ℕ) =>
        let m := N - p
        let classes := m.primeFactorsList.map (classify N)
        let a := classes.count 0
        let b := classes.count 1
        let r : ℤ := a
        let d₀ := r + (b : ℤ)
        let s := d₀ + (classes.count 2 : ℤ)
        let t := s + (classes.count 3 : ℤ)
        let admissible := p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
          (∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ))
        @ite ℤ admissible (Classical.propDecidable admissible)
          (6 + (if a = 0 then 1 else 0) - 2 * t - d₀ - s +
            r * (d₀ + s - r - 1) + (b.choose 2 : ℤ)) 0
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        ((∑ p ∈ Finset.range N,
          if 3 ≤ (N - p).primeFactorsList.length then max (weight N p) 0 else 0 : ℤ) : ℝ) /
            H N / 7 ≤ (6783 / 1000 : ℝ) * (473564 / 1000000 : ℝ) + ε

end
end GoldbachPaperPorts
