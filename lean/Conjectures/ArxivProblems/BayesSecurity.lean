import Conjectures.ArxivProblems.BayesSecurity.Bridge
import Conjectures.ArxivProblems.BayesSecurity.Perturbation
import Conjectures.ArxivProblems.BayesSecurity.Ellipsoid
import Conjectures.ArxivProblems.BayesSecurity.LinearComposition
import Conjectures.ArxivProblems.BayesSecurity.Decoding
import Conjectures.ArxivProblems.BayesSecurity.Allocation
import Conjectures.ArxivProblems.BayesSecurity.Grouping
import Conjectures.ArxivProblems.BayesSecurity.QuotaComposition
import Conjectures.ArxivProblems.BayesSecurity.Search

/- Combine the linear feasibility algorithm, exact pattern recovery, quota sweep
   and multiplicative weight search. The bridge checks both binary encodings
   and the requirements on every attacker type, including those of zero prior.
   Based on the Open Math Agents formalization of Kintali's algorithm.
   See the corresponding files for the individual sources. -/

theorem Conjectures.ArxivProblems.BayesSecurity : (
by
  classical
  exact
    let D := fun l : List Bool => l.flatMap (fun b => [true,b]) ++ [false]
    let B := Computability.encodeNat
    let R := fun q : ℚ => D (D (B q.num.toNat) ++ B (-q.num).toNat) ++ B q.den
    let P := fun p : ℚ × ℚ => D (R p.1) ++ R p.2
    let T := fun l : List (ℚ × ℚ) => l.flatMap (fun p => D (P p))
    let Q := fun l : List ℚ => l.flatMap (fun q => D (R q))
    let I := ℕ × List (ℚ × ℚ) × List (ℚ × List (ℚ × ℚ))
    let O := List ℚ × List (List ℚ)
    let input := fun g : I => D (B g.1) ++ D (T g.2.1) ++ g.2.2.flatMap (fun p => D (D (R p.1) ++ T p.2))
    let output := fun e : O => D (Q e.1) ++ e.2.flatMap (fun l => D (Q l))
    ∃ f : I → O, Nonempty (Turing.TM2ComputableInPolyTime input output f) ∧ ∀ g : I,
    let n := g.2.1.length
    let k := g.2.2.length
    let p := fun i : Fin k => (g.2.2.get i).1
    let d := fun j : Fin n => g.2.1.get j
    let u := fun (i : Fin k) (j : Fin n) => (g.2.2.get i).2[j.val]?.getD (0,0)
    0 < n → g.1 ≤ n → ∑ i, p i = 1 → (∀ j, (d j).1 ≤ (d j).2) →
    (∀ i, 0 ≤ p i ∧ (g.2.2.get i).2.length = n ∧ ∀ j, (u i j).2 ≤ (u i j).1) →
    let e := f g
    let x := fun j : Fin n => e.1[j.val]?.getD 0
    let row := fun i : Fin k => e.2[i.val]?.getD []
    let y := fun (i : Fin k) (j : Fin n) => (row i)[j.val]?.getD 0
    let v := fun i j => (1-x j)*(u i j).1 + x j*(u i j).2
    let b := fun j => (∑ i, p i * y i j)*((d j).2-(d j).1)
    e.1.length = n ∧ e.2.length = k ∧ (∑ j, x j) = g.1 ∧ (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    (∀ i, (row i).length = n ∧ (∑ j, y i j) = 1 ∧ ∀ j, 0 ≤ y i j) ∧
    (∀ i j s, 0 < y i j → v i s ≤ v i j) ∧ (∀ j s, 0 < x j → x s < 1 → b s ≤ b j)) := by
  apply bayesFromGame
  apply OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3.main
  · exact OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H1_R1.main
      Perturbation.OMA.solution Ellipsoid.OMA.solution OMA.LinearComposition
  · exact OMA.patternRecovery
  · exact OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.main
      BidMarket.OMA.solution BidGrouping.OMA.solution OMA.QuotaComposition
  · exact BayesSearch.OMA.solution
