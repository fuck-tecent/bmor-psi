import Mathlib

theorem Conjectures.Cuts.Refute9ddeff0f8228e637fb4df806 : ¬ (by
  classical
  exact
    let A := fun i : ℕ => (Nat.rec (motive := fun _ => ℕ × ℕ) (1,1) (fun _ z => (z.2,2*z.2+z.1)) i).1
    let V := fun S : Finset ℕ => ∑ i ∈ S, A i
    ∀ S : Finset ℕ, V S % 8=(S.card+2*(S.filter (fun i => 2 ≤ i % 4)).card) % 8) := by
  intro h
  have e := h {3}
  simp only [Finset.sum_singleton, Finset.card_singleton] at e
  revert e
  decide
