import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def CorradiReflectedLiouvilleAllTargets : Prop :=
  by
    classical
    exact
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |∑ n ∈ Finset.range N,
          (ArithmeticFunction.liouville n : ℝ) *
          (ArithmeticFunction.liouville (N - n) : ℝ)| ≤ δ * (N : ℝ)

def CorradiReflectedMoebiusAllTargets : Prop :=
  by
    classical
    exact
      ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |∑ n ∈ Finset.range N,
          (ArithmeticFunction.moebius n : ℝ) *
          (ArithmeticFunction.moebius (N - n) : ℝ)| ≤ δ * (N : ℝ)

def WangSquarefreeOccupationFactorialMultiplicity : Prop := by
  classical
  exact
    let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
        if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
        else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
        else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
        else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
        else 4
    let factorClasses : ℕ → ℕ → List (Fin 5) := fun N m =>
      m.primeFactorsList.map (factorClass N)
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := factorClasses N m
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let occupancyFactors : ℕ → ℕ → Fin 5 → List ℕ := fun N m i =>
      m.primeFactorsList.filter (fun q => factorClass N q == i)
    let arrangements : ℕ → ℕ → Finset (Fin 5 → List ℕ) := fun N m =>
      Fintype.piFinset (fun i => (occupancyFactors N m i).permutations.toFinset)
    let labelled : ℕ → ℕ → Finset (List ℕ) := fun N m =>
      (arrangements N m).image (fun f => f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0)
    show Prop from
      ∀ N m : ℕ, Squarefree m → (labelled N m).card = ((occupation N m).map Nat.factorial).prod

def Section4IntegerCertificateMarginCast : Prop := by
  classical
  exact
    ∀ (ordinary principal character endpoint : ℤ) (scale : ℕ),
      0 < scale → 0 < ordinary - principal - character - endpoint →
      0 < (ordinary : ℝ) / scale - (principal : ℝ) / scale -
        (character : ℝ) / scale - (endpoint : ℝ) / scale

end

end GoldbachPaperPorts
