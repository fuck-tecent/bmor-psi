import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Divisors

namespace GoldbachPaperPorts
open scoped BigOperators

def LabelledDirichletTripleConvolution : Prop :=
  by
    classical
    exact
      ∀ (α β γ : Type) (s : Finset α) (t : Finset β) (u : Finset γ)
        (a : α → ℕ) (b : β → ℕ) (c : γ → ℕ) (d : ℕ), d ≠ 0 →
        ((s ×ˢ (t ×ˢ u)).filter (fun x => a x.1 * (b x.2.1 * c x.2.2) = d)).card =
          ∑ qr ∈ d.divisorsAntidiagonal,
            (s.filter (fun x => a x = qr.1)).card *
              (∑ ij ∈ qr.2.divisorsAntidiagonal,
                (t.filter (fun x => b x = ij.1)).card *
                  (u.filter (fun x => c x = ij.2)).card)

def LinnikBinaryExponentList : Prop :=
  by
    classical
    exact
      let binaryExponents : ℕ → ℕ → List ℕ :=
          (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ : ℕ => [])
            (fun _ digits M =>
              let rest := (digits (M / 2)).map (fun j => j + 1)
              if M % 2 = 1 then 0 :: rest else rest))
        show Prop from
        show Prop from (∀ b M : ℕ, M < 2 ^ b → ((binaryExponents b M).map (fun j => (2 : ℕ)^j)).sum = M) ∧
        (∀ b M : ℕ, (binaryExponents b M).length ≤ b) ∧
        (∀ b M : ℕ, 1 ≤ b → M ≤ 2 ^ b - 2 → (binaryExponents b M).length ≤ b - 1)

def PolynomialCompanionEulerTrace : Prop :=
  by
    classical
    exact
      ∀ (R : Type) [CommRing R] (A P : Polynomial R), A.Monic → 1 ≤ A.natDegree →
        let C : Matrix (Fin A.natDegree) (Fin A.natDegree) R :=
          Matrix.of fun i j =>
            (if i.val = j.val + 1 then 1 else 0) -
            (if j.val = A.natDegree - 1 then A.coeff i.val else 0)
        Matrix.trace (Polynomial.aeval C P) =
          ((Polynomial.derivative A * P) %ₘ A).coeff (A.natDegree - 1)

def CrtLocalProductAverage : Prop :=
  by
    classical
    exact
      ∀ (ι X : Type) [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
          (E : ι → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
          (Φ : X → ∀ i, E i × E i) (c : ℕ),
        (∀ y, Fintype.card {x : X // Φ x = y} = c) →
        ∀ (g : ∀ i, E i × E i → ℝ) (bnd : ι → ℝ),
          (∀ i, 0 ≤ bnd i) → (∀ i p, 0 ≤ g i p) →
          (∀ i, (∑ p : E i × E i, g i p) / (Fintype.card (E i) : ℝ)^2 ≤ bnd i) →
          (∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ) ≤ ∏ i, bnd i

def PointwiseChenSwitch : Prop :=
  by
    classical
    exact
      ∀ (m : ℕ) (z y : ℝ), 0 < m → 1 ≤ y →
        (∀ q ∈ m.primeFactors, z < (q : ℝ)) → (m : ℝ) < y ^ 3 →
        let medium := m.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ y)
        let large := m.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ y)
        let coeff : ℝ := 1 -
          ((medium.card : ℝ) + ((medium.filter (fun q => q*q ∣ m)).card : ℝ)) / 2 -
          ((large.filter (fun q => q*q ∣ m)).card : ℝ)
        let triple := ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
          z < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ y < (r : ℝ) ∧ y < (s : ℝ) ∧ r ≠ s ∧ m = q*r*s
        coeff ≤ (if Squarefree m ∧ m.primeFactors.card ≤ 2 then (1 : ℝ) else 0) +
          (if triple then (1/2 : ℝ) else 0)

def HarmonicDivisorMoment : Prop :=
  by
    classical
    exact
      ∀ r N : ℕ,
        (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^r / (n : ℝ)) ≤
          (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r : ℕ)

def Section4SquarefreeThreeFactorClassification : Prop :=
  ∀ (m : ℕ), 2 ≤ m → Squarefree m → m.primeFactors.card ≤ 3 →
        (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ m = q * r) ∨
        ∃ q r s : ℕ, q.Prime ∧ r.Prime ∧ s.Prime ∧
          q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ m = q * r * s

def Section4RepeatedPrimeFactorizationNonzero : Prop :=
  by
    classical
    exact ∀ (z : ℝ) (m q : ℕ), m ≠ 0 →
      (q ∈ m.primeFactors.filter (fun (p : ℕ) => z < (p : ℝ) ∧ p ^ 2 ∣ m) ↔
        q.Prime ∧ z < (q : ℝ) ∧ 2 ≤ m.factorization q)

end GoldbachPaperPorts
