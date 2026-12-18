import Mathlib

theorem Conjectures.Goldbach.Gs06DoubleCountDefect : (by
  classical
  exact
    ∀ F : Finset (Finset ℕ), let U := F.biUnion (fun S => S)
    let d := fun i : ℕ => (F.filter (fun S => i∈S)).card
    ∀ T : Finset ℕ, (∑ i∈T,d i) + (F.filter (fun S => Disjoint S T)).card = F.card + ∑ S∈F, ((S∩T).card-1)) := by
  classical
  intro F U d T
  have count : (∑ i ∈ T, d i) = ∑ S ∈ F, (S ∩ T).card := by
    simp only [d, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp [and_comm]
  have ones : F.card = ∑ _S ∈ F, (1 : ℕ) := by simp
  rw [count, Finset.card_filter, ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  have hz : (S ∩ T).card = 0 ↔ Disjoint S T := by
    rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]
  by_cases h : Disjoint S T
  · rw [if_pos h, hz.mpr h]
  · rw [if_neg h]
    have hn := mt hz.mp h
    omega
