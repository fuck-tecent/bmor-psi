import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Max

theorem Conjectures.Goldbach.Gs04SortedCoverage : (by
  classical
  exact
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    ∀ A : Finset ℕ, (C A ↔ ∀ r ∈ A, r ≤ 1 + ∑ x ∈ A.filter (fun x => x<r), x)) := by
  classical
  dsimp only
  intro A
  constructor
  · intro h r hr
    by_contra bad
    have hrA : r ≤ ∑ a ∈ A, a :=
      Finset.single_le_sum (f := fun n : ℕ => n) (fun n _ => Nat.zero_le n) hr
    obtain ⟨S, hS, he⟩ := h (1 + ∑ x ∈ A.filter (fun x => x < r), x) (by omega)
    have sub : S ⊆ A.filter (fun x => x < r) := by
      intro x hx
      have hxS : x ≤ ∑ a ∈ S, a :=
        Finset.single_le_sum (f := fun n : ℕ => n) (fun n _ => Nat.zero_le n) hx
      exact Finset.mem_filter.mpr ⟨hS hx, by omega⟩
    have le : (∑ x ∈ S, x) ≤ ∑ x ∈ A.filter (fun x => x < r), x :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => Nat.zero_le x)
    omega
  · induction A using Finset.induction_on_max with
    | empty =>
      intro _ t ht
      exact ⟨∅, Finset.Subset.refl _, Nat.le_zero.mp (by simpa using ht) |>.symm⟩
    | insert m B hm ih =>
      intro h t ht
      have hn : m ∉ B := fun hb => (lt_irrefl m) (hm m hb)
      have hb := ih (by
        intro r hr
        have hmr := not_lt_of_ge (hm r hr).le
        simpa only [Finset.filter_insert, ite_eq_right hmr] using
          h r (Finset.mem_insert_of_mem hr))
      have bound := h m (Finset.mem_insert_self m B)
      rw [Finset.filter_insert, ite_eq_right (lt_irrefl m), Finset.filter_eq_self.mpr hm] at bound
      rw [Finset.sum_insert hn] at ht
      by_cases small : t ≤ ∑ x ∈ B, x
      · obtain ⟨S, hs, eq⟩ := hb t small
        exact ⟨S, fun _ hx => Finset.mem_insert_of_mem (hs hx), eq⟩
      · obtain ⟨S, hs, eq⟩ := hb (t - m) (by omega)
        refine ⟨insert m S, Finset.insert_subset_insert m hs, ?_⟩
        rw [Finset.sum_insert (show m ∉ S from fun hx => hn (hs hx)), eq]
        omega
