import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
namespace Goldbach.PaperPorts
noncomputable section

/-- L-goldbach-port-chen-quadratic-retained-margins -/
def ChenQuadraticRetainedMargins : Prop :=
  by
    classical
    exact
      let L : ℝ := 520025515/100000000
        let K : ℝ := 678273257/100000000
        let J : ℝ := 473563690/1000000000
        (198819/100000 : ℝ) < L-K*J ∧
        (1/400000 : ℝ) < L-K*J-K*Real.log (1/(93241/125000 : ℝ)) ∧
        (3/5000 : ℝ) < L-K*J-K*Real.log (1/(372997/500000 : ℝ))


/-- L-goldbach-port-chen-signed-weight-count -/
def ChenSignedWeightCount : Prop :=
  by
    classical
    exact
      let twoFactor : ℕ → Prop := fun m =>
          m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q
        ∀ (N : ℕ) (w : ℕ → ℝ), (∀ m, twoFactor m → w m ≤ 18) →
          let p := (Finset.range N).filter Nat.Prime
          let good := p.filter (fun q => twoFactor (N-q))
          let bad := p.filter (fun q => ¬ twoFactor (N-q))
          (∑ q ∈ p, w (N-q)) - (∑ q ∈ bad, max (w (N-q)) 0) ≤ 18*(good.card : ℝ)


/-- L-goldbach-port-linnik-eighteen-all-range-assembly -/
def LinnikEighteenAllRangeAssembly : Prop :=
  by
    classical
    exact
      let binary : ℕ → Prop := fun n => Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q
        let exactRep : ℕ → Prop := fun n =>
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ, ks.length=18 ∧
            (∀ k ∈ ks, 1 ≤ k) ∧ n=p+q+(ks.map (fun k => (2 : ℕ)^k)).sum
        let atMost : ℕ → Prop := fun n =>
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ, ks.length≤18 ∧
            (∀ k ∈ ks, 1 ≤ k) ∧ n=p+q+(ks.map (fun k => (2 : ℕ)^k)).sum
        let cutoff : ℕ := (2^19-2)*2^61+4*10^18
        (∀ n : ℕ, 4 ≤ n → n ≤ 4*10^18 → Even n → binary n) →
        (∀ n : ℕ, cutoff < n → Even n → exactRep n) →
        (∀ n : ℕ, 40 ≤ n → Even n → exactRep n) ∧
        (∀ n : ℕ, 4 ≤ n → Even n → atMost n)

end
end Goldbach.PaperPorts
