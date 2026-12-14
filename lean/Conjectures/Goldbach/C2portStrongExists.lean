import Mathlib
import Conjectures.Goldbach.F2tChar2StrongGoldbach

/- Changlong Du, OurGoldbachProofs/char2-twin-primes-goldbach, 2e6d1e78.
   Results.uniform_strong_binary_goldbach_existence maps to C2portStrongExists.
   This wrapper applies the existing Part64 projection and unpacks admissibility.
   Upstream MIT (copyright 2026 Changlong Du), Mathlib Apache-2.0.
   All implementation code and its notices remain in the verified dependency. -/

theorem Conjectures.Goldbach.C2portStrongExists : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ h : Polynomial K, M n h → A h → ∃ P Q : Polynomial K, P.Monic ∧ Q.Monic ∧ Irreducible P ∧ Irreducible Q ∧ P.natDegree=n ∧ Q.natDegree=n-1 ∧ h=P+Q) := by
  intro K _ _ _
  obtain ⟨N, hN, witnesses⟩ :=
    SuperPolyChar2.Part64.eventually_witnesses_of_uniformLimit
      (SuperPolyChar2.Part64.even_strong_goldbach_asymptotic K)
  exact ⟨N, hN, fun n hn H hm ha => witnesses n hn H ⟨hm.1, hm.2, ha⟩⟩
