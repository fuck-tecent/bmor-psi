import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Additional port propositions, checked against the target toolchain. -/
namespace Goldbach.PaperPorts
noncomputable section
open scoped BigOperators

/-- L-goldbach-port-linnik-eighteen-empirical-bridge -/
def LinnikEighteenEmpiricalBridge : Prop :=
  by
    classical
    exact
      let binary : ℕ → Prop := fun n => Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q
      let exactRep : ℕ → Prop := fun n =>
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ ks : List ℕ, ks.length=18 ∧
          (∀ k ∈ ks, 1 ≤ k) ∧ n=p+q+(ks.map (fun k => (2 : ℕ)^k)).sum
      (∀ n : ℕ, 4 ≤ n → n ≤ 4*10^18 → Even n → binary n) →
        ∀ n : ℕ, Even n → 40 ≤ n → n ≤ (2^19-2)*2^61+4*10^18 → exactRep n

/-- L-goldbach-port-corradi-exceptional-doubling -/
def CorradiExceptionalDoubling : Prop :=
  by
    classical
    exact
      let scale : ℕ → ℝ := fun H => Real.log (H : ℝ)^((1/2 : ℝ)/8)
      let bands : ℕ → ℕ := fun H =>
        Nat.floor (((1/2 : ℝ)-(1/2 : ℝ)/4)*Real.log (Real.log (H : ℝ))/Real.log 2)
      let hits : ℕ → ℕ → ℕ → Prop := fun H j n =>
        ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
          Real.exp ((2 : ℝ)^j*scale H) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2*((2 : ℝ)^j*scale H)) ∧ p ∣ n
      let typical : ℕ → ℕ → ℕ → Prop := fun H k n =>
        3*k ≤ ((Finset.range (bands H)).filter (fun j => hits H j n)).card
      let bad : ℕ → ℕ → Finset ℕ := fun H k =>
        (Finset.Ioo 0 H).filter (fun n => ¬ typical H k n ∧ ¬ typical H k (H-n))
      ∀ H : ℕ, 4 ≤ H → ∀ k : ℕ, (bad H k).card ≤ (bad (2*H) (2*k+2)).card

/-- L-goldbach-port-polynomial-residue-pairing -/
def PolynomialResiduePairing : Prop :=
  by
    classical
    exact
      ∀ (K : Type) [Field K] (M p : Polynomial K), M.Monic →
        p %ₘ M ≠ 0 →
        ∃ j : ℕ, ((p * Polynomial.X^j) %ₘ M).coeff (M.natDegree-1) ≠ 0

/-- L-goldbach-port-restore-small-prime-chains -/
def RestoreSmallPrimeChains : Prop :=
  by
    classical
    exact
      ∀ (N : ℕ), 0 < N → ∀ (S P : Finset ℕ) (term : ℕ → ℝ),
        (∀ n ∈ S, n < N) → (∀ p ∈ P, p.Prime) →
        (∀ n ∈ S,
          term n ≤ ArithmeticFunction.vonMangoldt n * ((n : ℝ) / N) *
            (1 - (n : ℝ) / N)) →
        (∑ n ∈ S, term n) ≤
          (∑ n ∈ S.filter (fun n => ∀ p ∈ P, ¬ p ∣ n), term n) +
            (P.card : ℝ) * (Real.log N / 4)

/-- L-goldbach-port-signed-weight-triple-deduction -/
def SignedWeightTripleDeduction : Prop :=
  by
    classical
    exact
      ∀ (α : Type) (indices : Finset α)
        (good triple : α → Prop) (coefficient weight : α → ℝ),
        (∀ i ∈ indices, 0 ≤ weight i) →
        (∀ i ∈ indices, coefficient i ≤ 1) →
        (∀ i ∈ indices, ¬ good i → ¬ triple i → coefficient i ≤ 0) →
        (∑ i ∈ indices, coefficient i * weight i) -
          (∑ i ∈ indices, if triple i then max (coefficient i) 0 * weight i else 0) ≤
          ∑ i ∈ indices, if good i then weight i else 0

/-- L-goldbach-port-labelled-three-mark-buchstab -/
def LabelledThreeMarkBuchstab : Prop :=
  by
    classical
    exact
      ∀ (α : Type) (source : Finset α) (value : α → ℕ)
          (primes : Finset ℕ) (h z : ℝ), h ≤ z →
        let survives := fun (w : ℝ) (n : ℕ) =>
          ∀ p ∈ primes, (p : ℝ) < w → ¬ p ∣ n
        let count := fun (s : Finset α) (w : ℝ) =>
          ∑ x ∈ s, if survives w (value x) then (1 : ℤ) else 0
        let interval := fun (w v : ℝ) => primes.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v)
        let mark := fun (s : Finset α) (p : ℕ) => s.filter (fun x => p ∣ value x)
        count source z = count source h -
          (∑ p ∈ interval h z, count (mark source p) h) +
          (∑ p ∈ interval h z, ∑ q ∈ interval h p, count (mark (mark source p) q) h) -
          ∑ p ∈ interval h z, ∑ q ∈ interval h p, ∑ r ∈ interval h q,
            count (mark (mark (mark source p) q) r) r

/-- L-goldbach-port-chen-sieve-euler-product-identity -/
def ChenSieveEulerProductIdentity : Prop :=
  by
    classical
    exact
      ∀ (B N : ℕ), 2 ∣ B*N → B*N ≠ 0 → ∀ z : ℝ,
        let oddPrimesBelow := (Finset.range ⌈z⌉₊).filter (fun p : ℕ => p.Prime ∧ 2 < p)
        let oddFactors := (B*N).primeFactors.filter (fun p : ℕ => 2 < p)
        let twinFactor := fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ)-1)^2
        let C₂ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, twinFactor p.val
        let ratio := fun p : ℕ => ((p : ℝ)-1)/((p : ℝ)-2)
        let C := C₂ * ∏ p ∈ oddFactors, ratio p
        (∏ p ∈ oddPrimesBelow.filter (fun p => ¬ p ∣ B*N), (1 - 1 / ((p : ℝ)-1))) *
          C₂ * (∏ p ∈ oddFactors.filter (fun p : ℕ => ¬ (p : ℝ) < z), ratio p) =
        C * (∏ p ∈ oddPrimesBelow, (1 - 1/(p : ℝ))) *
          ∏ p ∈ oddPrimesBelow, twinFactor p

end
end Goldbach.PaperPorts
