import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace GoldbachPaperPorts
open scoped BigOperators

noncomputable section

def DirectedExponentialEndpointFloor : Prop := by
  classical
  exact
    ∀ {argument : ℚ} {scale terms index : ℕ},
      0 ≤ argument → argument ≤ (scale : ℚ) → 0 < scale → 0 < terms →
      let reduced := argument / scale
      let series := ∑ k ∈ Finset.range terms, reduced ^ k / k.factorial
      let lower := series ^ scale
      let upper := (series + reduced ^ terms * (terms + 1) / ((terms.factorial : ℚ) * terms)) ^ scale
      (index : ℚ) ≤ lower → upper < (index : ℚ) + 1 →
      ⌊Real.exp (argument : ℝ)⌋₊ = index

def WangRefinedOccupationAsymptoticUpperPremise : Prop := by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let factorClass : ℕ → ℕ → Fin 5 := fun N q =>
      if (q : ℝ) < (N : ℝ) ^ (31 / 200 : ℝ) then 0
      else if (q : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) then 1
      else if (q : ℝ) < (N : ℝ) ^ (29 / 125 : ℝ) then 2
      else if (q : ℝ) < (N : ℝ) ^ (29 / 100 : ℝ) then 3
      else 4
    let occupation : ℕ → ℕ → List ℕ := fun N m =>
      let c := m.primeFactorsList.map (factorClass N)
      [c.count 0, c.count 1, c.count 2, c.count 3, c.count 4]
    let applies : ℕ → ℕ → Prop := fun N p =>
      let m := N - p
      p.Prime ∧ ¬ p ∣ N ∧ 2 ≤ m ∧ Squarefree m ∧
        ∀ q ∈ m.primeFactorsList, (N : ℝ) ^ (9 / 100 : ℝ) ≤ (q : ℝ)
    let normalized : (ℕ × List ℕ) → ℕ → ℝ := fun c N =>
      ((Finset.range N).filter (fun p =>
        applies N p ∧ ((N - p).primeFactorsList.length, occupation N (N - p)) = c)).card / H N
    let compositions : ℕ → ℕ → List (List ℕ) := fun total width =>
      (Nat.rec (motive := fun _ => ℕ → List (List ℕ))
        (fun t => if t = 0 then [[]] else [])
        (fun _ prev t => (List.range (t + 1)).flatMap (fun k => (prev (t - k)).map (k :: ·)))
        width) total
    let cases : List (ℕ × List ℕ) :=
      (List.range 9).flatMap (fun k => (compositions (k + 3) 5).map (k + 3, ·))
    let endpoints : Array ℕ := #[2880, 4960, 6250, 7424, 9280, 32000]
    let mass : ℕ → List ℕ → ℝ := fun rank v =>
      let d := rank - 1
      let slots := ([4, 3, 2, 1, 0] : List ℕ).flatMap (fun i => List.replicate (v[i]?.getD 0) i)
      let slot : Fin (d + 1) → ℕ := fun i => slots[i.val]?.getD 0
      let band : ℕ → Set ℝ := fun g =>
        Set.Ico ((endpoints[g]?.getD 0 : ℝ) / 32000) ((endpoints[g + 1]?.getD 0 : ℝ) / 32000)
      let region : Set (Fin d → ℝ) :=
        {t | (∀ i : Fin d, t i ∈ band (slot i.castSucc)) ∧
          1 - (∑ i, t i) ∈ band (slot (Fin.last d))}
      ∫ t in region, (∏ i, 1 / t i) * (1 / (1 - ∑ i, t i))
    show Prop from
      ∀ c ∈ cases, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
        normalized c N ≤
          (678273257 / 100000000 : ℝ) * mass c.1 c.2 / ((c.2.map Nat.factorial).prod : ℝ) + ε

def BinaryPolynomialCompatibleTupleLcmCardinality : Prop :=
  by
    classical
    exact
      ∀ (L : ℕ) (h : Fin L → Polynomial (ZMod 2)), Function.Injective h → ∀ k : ℕ,
        let indices : Finset (Fin L) := Finset.univ
        let support := fun f : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).toFinset
        let mult := fun f P : Polynomial (ZMod 2) => (UniqueFactorizationMonoid.normalizedFactors f).count P
        let tupleLcm := fun d : Fin L → Polynomial (ZMod 2) =>
          ∏ P ∈ indices.biUnion (fun i => support (d i)), P ^ (indices.sup (fun i => mult (d i) P))
        let B := ∑ p ∈ (indices ×ˢ indices).filter (fun p => p.1 < p.2),
          (h p.1 + h p.2).natDegree / 2
        Nat.card {d : Fin L → Polynomial (ZMod 2) //
          ((∀ i, (d i).Monic) ∧ ∃ r : Polynomial (ZMod 2), ∀ i, (d i) ^ 2 ∣ r + h i) ∧
            (tupleLcm d).natDegree = k} ≤
          (k + B + 1) ^ L * 2 ^ (k + B)

end

end GoldbachPaperPorts
