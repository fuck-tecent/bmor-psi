import Mathlib

theorem Conjectures.Erdos.Ea14WindowCharge : (by
  classical
  exact
    ∀ (G : Type) [CommGroup G] [Finite G],
    letI := Fintype.ofFinite (Subgroup G)
    ∀ T : ℝ, 1 ≤ T →
    (∀ B : Subgroup G, (Nat.card B : ℝ) ≤ T →
      ∃ A : Subgroup G, B ≤ A ∧ T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2) →
    ∀ a : Subgroup G → ℂ,
    1 + ‖∑ B : Subgroup G, if (Nat.card B : ℝ) ≤ T then a B else 0‖ ≤
      ∑ A : Subgroup G, if T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2 then
        2 + ∑ B : Subgroup G, if B ≤ A then ‖a B‖ else 0
      else 0) := by
  classical
  intro G _ _ T hT he a
  letI := Fintype.ofFinite (Subgroup G)
  let W (A : Subgroup G) := T < (Nat.card A : ℝ) ∧ (Nat.card A : ℝ) ≤ T^2
  let b (A B : Subgroup G) := if W A ∧ B ≤ A then ‖a B‖ else (0 : ℝ)
  have h (B : Subgroup G) :
      ‖if (Nat.card B : ℝ) ≤ T then a B else 0‖ ≤ ∑ A, b A B := by
    have hp (A : Subgroup G) (_ : A ∈ Finset.univ) : 0 ≤ b A B := by
      unfold b
      split <;> positivity
    by_cases hB : (Nat.card B : ℝ) ≤ T
    · rw [ite_eq_left hB]
      obtain ⟨A,hA,hw⟩ := he B hB
      exact le_trans (le_of_eq (ite_eq_left (show W A ∧ B ≤ A from ⟨hw,hA⟩)).symm)
        (Finset.single_le_sum hp (Finset.mem_univ A))
    · rw [ite_eq_right hB, norm_zero]; exact Finset.sum_nonneg hp
  have hc : (1 : ℝ) ≤ ∑ A, if W A then (2 : ℝ) else 0 := by
    obtain ⟨A,_,hA⟩ := he ⊥ (by simpa using hT)
    refine le_trans ?_ (Finset.single_le_sum (f := fun B => if W B then (2 : ℝ) else 0)
      (fun B _ => by split <;> norm_num) (Finset.mem_univ A))
    rw [ite_eq_left (show W A from hA)]
    norm_num
  refine (add_le_add hc ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun B _ => h B)))).trans ?_
  rw [Finset.sum_comm (f := fun B A => b A B), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  change (if W A then (2 : ℝ) else 0) + _ ≤ if W A then (2 : ℝ) + _ else 0
  by_cases hw : W A <;> simp [b,hw]
