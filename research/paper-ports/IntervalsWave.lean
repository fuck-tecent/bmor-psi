import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def FiniteChenTwoMissingSieveIntervals : Prop :=
  by
    classical
    exact
      let grh : Prop := RiemannHypothesis ∧
        ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 → ρ.re = 1 / 2
      let scale := fun N : ℕ =>
        ((N : ℝ) / 6) *
          ∏ p ∈ (Finset.range (⌊Real.exp ((3 / 32) * Real.log (N : ℝ))⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ 2 < p ∧ ¬ p ∣ N),
            (1 - 1 / ((p : ℝ) - 1))
      let ramp := fun (length : ℝ) (p : ℕ) =>
        min 1 (max 0 ((Real.log (p : ℝ) / length - 31 / 96) / (65 / 192 - 31 / 96)))
      let mark := fun (length : ℝ) (p : ℕ) =>
        (1 - ramp length p) / 2 +
          if (p : ℝ) ≤ Real.exp ((3 / 32) * length) then 1 / 2 else 0
      let square := fun (length : ℝ) (p : ℕ) =>
        if (p : ℝ) ≤ Real.exp ((31 / 96) * length) then (1 : ℝ) / 2 else 1
      let point := fun (length : ℝ) (m : ℕ) =>
        1 - (∑ p ∈ m.primeFactors, mark length p) -
          ∑ p ∈ m.primeFactors.filter (fun p : ℕ => p * p ∣ m), square length p
      let charge := fun (length : ℝ) (m : ℕ) =>
        if Squarefree m ∧ m.primeFactors.card = 3 ∧
            (∀ p ∈ m.primeFactors, Real.exp ((3 / 32) * length) < (p : ℝ)) then
          (∑ q ∈ m.primeFactors, ∑ r ∈ m.primeFactors, ∑ s ∈ m.primeFactors,
            if q ≠ r ∧ q ≠ s ∧ r ≠ s then
              (1 - ramp length q / 3) * ramp length r * ramp length s else 0) / 4
        else 0
      let inputs := fun N : ℕ =>
        (Finset.range N).filter (fun p : ℕ => p.Prime ∧ p.Coprime N ∧ 2 ≤ N - p ∧
          ∀ q ∈ (N - p).primeFactors, Real.exp ((3 / 32) * Real.log (N : ℝ)) < (q : ℝ))
      let weight := fun (N p : ℕ) =>
        Real.log (p : ℝ) * ((p : ℝ) / N) * (1 - (p : ℝ) / N)
      let margin := fun left right : ℝ =>
        ∀ N : ℕ, Even N → left ≤ Real.log (N : ℝ) → Real.log (N : ℝ) ≤ right →
          (3 / 10000 : ℝ) * scale N <
            (∑ p ∈ inputs N, weight N p * point (Real.log (N : ℝ)) (N - p)) -
            ∑ p ∈ inputs N, weight N p * charge (Real.log (N : ℝ)) (N - p)
      grh → margin 60 (121 / 2) ∧ margin (123 / 2) 62 ∧ margin (249 / 4) 65

def MarkedPrimeBandRealIntegerBridge : Prop :=
  by
    classical
    exact
      ∀ {cap edgeLower edgeUpper prime : ℕ} {lower upper : ℝ},
        0 ≤ lower → 0 ≤ upper → ⌊lower⌋₊ = edgeLower → ⌊upper⌋₊ = edgeUpper →
        let first := max cap edgeLower + 1
        let primes := (List.range' first (edgeUpper + 1 - first)).filter (fun candidate => decide candidate.Prime)
        prime ∈ primes ↔ cap < prime ∧ lower < (prime : ℝ) ∧ (prime : ℝ) ≤ upper ∧ prime.Prime

def MarkedBandReciprocalTicksUpper : Prop :=
  by
    classical
    exact
      ∀ (cap edgeLower edgeUpper : ℕ),
        let first := max cap edgeLower + 1
        let primes := (List.range' first (edgeUpper + 1 - first)).filter (fun candidate => decide candidate.Prime)
        let scale : ℕ := 10 ^ 14
        let ticks := fun prime : ℕ => (scale + prime - 2) / (prime - 1)
        (primes.map (fun prime : ℕ => 1 / ((prime : ℝ) - 1))).sum ≤
          ((primes.map ticks).sum : ℝ) / scale

def Row074SpectralWindowBlockAssembly : Prop :=
  by
    classical
    exact
      ∀ (windowCheck : Fin 384 → Prop),
        (∀ (block : Fin 24) (localIndex : Fin 16),
          windowCheck ⟨16 * block.val + localIndex.val, by omega⟩) →
        ∀ index : Fin 384, windowCheck index

def LinnikFejerShortIntervalAnalyticPremise : Prop :=
  by
    classical
    exact
      let goldbach : ℕ → Prop := fun N =>
          Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q
      let indicator : ℕ → ℝ := fun N =>
        @ite ℝ (goldbach N) (Classical.propDecidable (goldbach N)) 1 0
      show Prop from RiemannHypothesis →
        ∀ X : ℝ, ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ X →
          ∃ W : ℕ → ℝ, (∀ N, 0 ≤ W N) ∧
            0 < ∑ N ∈ Finset.Icc (Nat.ceil X) (Nat.floor (X + 8 * (Real.log X) ^ 2)),
              W N * indicator N

def LinnikEmpiricalGoldbachBaseCertificate : Prop :=
  by
    classical
    exact
      ∀ N : ℕ, 4 ≤ N → N ≤ 4 * 10 ^ 18 → Even N →
        Even N ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q

def CharTwoMovingShiftDegreeSplit : Prop :=
  (by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2]
          (m : ℕ), 1 ≤ m → ∀ p : Polynomial K, p.natDegree < 2 * m →
          let sqrtK : K →+* K :=
            (RingEquiv.ofBijective (frobenius K 2)
              ((Finite.injective_iff_bijective).mp (frobenius_inj K 2))).symm.toRingHom
          let u := ∑ j ∈ Finset.range (p.natDegree / 2 + 1),
            Polynomial.C (sqrtK (p.coeff (2 * j))) * Polynomial.X ^ j
          let v := ∑ j ∈ Finset.range ((p.natDegree + 1) / 2),
            Polynomial.C (sqrtK (p.coeff (2 * j + 1))) * Polynomial.X ^ j
          u.natDegree < m ∧ v.natDegree < m) ∧
  (by
    classical
    exact
      ∀ (K : Type*) [Field K] [Fintype K] [CharP K 2]
          (m : ℕ), 1 ≤ m → ∀ p : Polynomial K, p.natDegree < 2 * m + 1 →
          let sqrtK : K →+* K :=
            (RingEquiv.ofBijective (frobenius K 2)
              ((Finite.injective_iff_bijective).mp (frobenius_inj K 2))).symm.toRingHom
          let u := ∑ j ∈ Finset.range (p.natDegree / 2 + 1),
            Polynomial.C (sqrtK (p.coeff (2 * j))) * Polynomial.X ^ j
          let v := ∑ j ∈ Finset.range ((p.natDegree + 1) / 2),
            Polynomial.C (sqrtK (p.coeff (2 * j + 1))) * Polynomial.X ^ j
          u.natDegree ≤ m ∧ v.natDegree < m)

def CorradiReflectedOpenIntervalInvolution : Prop :=
  by
    classical
    exact
      ∀ (H : ℕ) (f : ℕ → ℝ) (P : ℕ → Prop) [DecidablePred P],
        (∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P n), f n * f (H - n)) =
          ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => P (H - n)), f n * f (H - n)

end
end GoldbachPaperPorts
