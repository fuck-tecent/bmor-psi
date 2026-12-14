import Mathlib
import Conjectures.Erdos.Cn1084Increments

theorem Conjectures.Erdos.Cn1084Deletion : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let δ := fun m : ℕ => 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
    ∀ (A : Finset E), A.Nonempty → sep A → ∀ m : ℕ, 1 ≤ m →
      ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
        ((e A : ℝ) - e (A \ B)) * A.card ≤ (1 + δ m) * (e A : ℝ) * B.card) := by
  intro d hd E sep e δ A hA hs m hm
  exact IrisContact.window d hd A hA hs m hm false
