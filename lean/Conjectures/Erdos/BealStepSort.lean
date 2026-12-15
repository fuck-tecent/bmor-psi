import Mathlib

theorem Conjectures.Erdos.BealStepSort : ((∀ x y z : ℕ, ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ ({x,y,z} : Multiset ℕ) = {a,b,c} ∧ a = min x (min y z) ∧ c = max x (max y z))) := by
  intro x y z
  rcases le_total x y with xy | yx
  · rcases le_total y z with yz | zy
    · refine ⟨x, y, z, xy, yz, rfl, ?_, ?_⟩ <;> omega
    · rcases le_total x z with xz | zx
      · refine ⟨x, z, y, xz, zy, ?_, ?_, ?_⟩ <;> first | omega | (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
      · refine ⟨z, x, y, zx, xy, ?_, ?_, ?_⟩ <;> first | omega | (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
  · rcases le_total x z with xz | zx
    · refine ⟨y, x, z, yx, xz, ?_, ?_, ?_⟩ <;> first | omega | (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    · rcases le_total y z with yz | zy
      · refine ⟨y, z, x, yz, zx, ?_, ?_, ?_⟩ <;> first | omega | (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
      · refine ⟨z, y, x, zy, yx, ?_, ?_, ?_⟩ <;> first | omega | (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
