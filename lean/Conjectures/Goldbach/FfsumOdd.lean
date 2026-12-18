import Mathlib
import Conjectures.Goldbach.FfsumOdd.WideFinish

theorem Conjectures.Goldbach.FfsumOdd : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K], let M := fun (j : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = j
    Odd (Fintype.card K) → ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    ∃ P Q, M n P ∧ M (n-1) Q ∧ Irreducible P ∧ Irreducible Q ∧ H = P + Q) := by
  intro K field ft M ho
  let : OddCarrier.Data (ringChar K) := ⟨K,field,ft,ho,rfl⟩
  exact OddGoldbach.Critical.Wide.complete
