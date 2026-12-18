import Mathlib

theorem Conjectures.Goldbach.Gs06IncidenceTotal : (by
  classical
  exact
    ∀ F : Finset (Finset ℕ), let U := F.biUnion (fun S => S)
    let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
    (∀ S∈F, S.card=5) → (∑ i∈U,d i)=5*F.card) := by
  classical
  intro F U d h
  calc
    ∑ i ∈ U, d i = ∑ S ∈ F, (U.filter (fun i => i ∈ S)).card := by
      exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (i : ℕ) (S : Finset ℕ) => i ∈ S)
    _ = ∑ _S ∈ F, 5 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have he : U.filter (fun i => i ∈ S) = S := by
        ext i
        exact Finset.mem_filter.trans ⟨And.right, fun hi =>
          ⟨Finset.mem_biUnion.mpr ⟨S, hS, hi⟩, hi⟩⟩
      rw [he, h S hS]
    _ = 5 * F.card := by simp [Nat.mul_comm]
