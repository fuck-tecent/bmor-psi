import Mathlib

theorem Conjectures.Goldbach.Wave15Phase : (by
  classical
  exact
    let I := Finset.range 5
    let F := fun (S : Finset ℕ) (w : ℂ) (k : ℕ) => ∑ j ∈ S, w^(j*k)
    let C := fun S : Finset ℕ => (S.filter (fun j => 4-j ∈ S)).card
    ∃ S T : Finset ℕ, S ⊆ I ∧ T ⊆ I ∧ S.card = T.card ∧ C S ≠ C T ∧
     ∀ w : ℂ, ‖w‖ = 1 → ∀ k ∈ I, ‖F S w k‖ = ‖F T w k‖) := by
  classical
  intro I F C
  refine ⟨{2}, {1}, ?_, ?_, ?_, ?_, ?_⟩
  · simp [I]
  · simp [I]
  · simp
  · simp [C, Finset.filter_singleton]
  · intro w hw k hk
    simp [F, norm_pow, hw]
