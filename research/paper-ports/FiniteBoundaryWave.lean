import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.ZMod.Basic

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def ChenDirectedDyadicRationalLogBounds : Prop := by
  classical
  exact
    ∀ {input scale : ℕ}, 2 ^ scale ≤ input → ∀ terms : ℕ,
      let logStep := fun (numerator denominator : ℕ) =>
        if numerator = denominator then ((0 : ℚ), (0 : ℚ)) else
          let y : ℚ := ((numerator : ℚ) - denominator) / (numerator + denominator)
          let series := ∑ k ∈ Finset.range terms, (2 : ℚ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)
          (series, series + 2 / (2 * terms + 1) * y ^ (2 * terms + 1) / (1 - y ^ 2))
      let logTwo := logStep 2 1
      let remainder := logStep input (2 ^ scale)
      let interval := ((scale : ℚ) * logTwo.1 + remainder.1, (scale : ℚ) * logTwo.2 + remainder.2)
      (interval.1 : ℝ) ≤ Real.log (input : ℝ) ∧ Real.log (input : ℝ) ≤ (interval.2 : ℝ)

def ChenBinaryCutoffLogBound : Prop :=
  (42.83 : ℝ) < Real.log (4000000000000000000 : ℝ)

def WangCorrectionGridOccupationEnumeration : Prop := by
  classical
  exact
    let compositions : ℕ → ℕ → List (List ℕ) := fun total width =>
        (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
          (fun t => if t = 0 then [[]] else [])
          (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
          width) total
    let cases : List (ℕ × List ℕ) :=
      (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))
    show Prop from
      (∀ (rank : ℕ) (v : List ℕ),
        (rank, v) ∈ cases ↔ 3 ≤ rank ∧ rank ≤ 11 ∧ v.length = 5 ∧ v.sum = rank) ∧ cases.Nodup

def BinaryPolynomialFrobeniusOddProduct : Prop :=
  by
    classical
    exact
      let evenPart := fun F : Polynomial (ZMod 2) =>
        ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i))
      let oddPart := fun F : Polynomial (ZMod 2) =>
        ∑ i ∈ Finset.range (F.natDegree + 1), Polynomial.monomial i (F.coeff (2 * i + 1))
      ∀ A B : Polynomial (ZMod 2),
        oddPart (A * B) = evenPart A * oddPart B + oddPart A * evenPart B

end

end GoldbachPaperPorts
