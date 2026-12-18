import Mathlib

theorem Conjectures.Goldbach.Gs06CollisionSquare : (by
  classical
  exact
    ∀ F : Finset (Finset ℕ), let U := F.biUnion (fun S => S)
    let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
    (∑ i∈U,(d i)^2)=∑ S∈F, ∑ T∈F,(S∩T).card) := by
  classical
  intro F U d
  have hd (i : ℕ) : d i = ∑ S ∈ F, if i ∈ S then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [d]
  simp only [hd, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h : U.filter (fun i => i ∈ S ∧ i ∈ T) = S ∩ T := by
    ext i
    rw [Finset.mem_filter, Finset.mem_inter]
    exact ⟨And.right, fun hi => ⟨Finset.mem_biUnion.mpr ⟨S, hS, hi.1⟩, hi⟩⟩
  rw [← h, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi]
