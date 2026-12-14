import Mathlib
import Conjectures.Goldbach.RedTeamAGeometryProgressionShadow
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.C01

-- TH-8004. Geometric proof via finite field traces and symmetric powers.
-- Modular and elliptic curve ingredients adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- This includes contributions from TauCetiProject/TauCeti.
-- Discrepancy arguments adapted from Goldbach-Proofs, RedTeamAGeometryProgressionShadow, f1758c5f0dad6ec2f83b2d058f9811c584eaab21.
-- Those sources are distributed under Apache-2.0.
-- Related mathematical arguments include Zhang, arXiv 2611.30749, and Alpöge et al., 2611.00789.
-- The supporting files identify the upstream components and reflect local modifications.

theorem Conjectures.Goldbach.RedTeamAHeckeProgressionMoments : (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let prog := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun p => p % q=r)
    let x := fun p : ℕ => (tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n-p ∉ U) ∧
          ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let A := E ∩ prog l u q r
            let err := |2*((U ∩ prog l u q r).card:ℝ)-(A.card:ℝ)|
            err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ) ∧
                  ∀ j : ℕ, j ≤ 2*⌊(Real.log n)^(1/8:ℝ)⌋₊ →
                    |∑ p ∈ A, (2*(if p ∈ U then (1:ℝ) else 0)-1)*Real.log p*(x p)^j|
                      ≤ C*(n:ℝ)^(1/4:ℝ)*(Real.log n)^(7/8:ℝ))) := R67.th8004
