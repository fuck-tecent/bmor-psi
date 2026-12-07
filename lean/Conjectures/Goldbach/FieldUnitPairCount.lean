import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.FieldUnitPairCount : (by
    classical
    exact ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : K),
      (Finset.univ.filter (fun pq : K × K => pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = a)).card =
        if a = 0 then Fintype.card K - 1 else Fintype.card K - 2) := by
  classical
  intro K _ _ _ a
  have hbij :
      (Finset.univ.filter (fun pq : K × K => pq.1 ≠ 0 ∧ pq.2 ≠ 0 ∧ pq.1 + pq.2 = a)).card =
      (((Finset.univ : Finset K).erase 0).erase a).card := by
    symm
    refine Finset.card_bij (fun x _ => (x, a - x)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.2, sub_ne_zero.mpr (Ne.symm hx.1), by ring⟩
    · intro x₁ _ x₂ _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨?_, hxy.1⟩
        intro hxa
        apply hxy.2.1
        have h1 : x + y = x + 0 := by
          rw [hxy.2.2, hxa, add_zero]
        exact add_left_cancel h1
      · exact Prod.ext rfl (by rw [← hxy.2.2]; ring)
  rw [hbij]
  split_ifs with ha
  · subst ha
    rw [Finset.erase_eq_of_notMem (Finset.notMem_erase (0 : K) Finset.univ),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
    omega
