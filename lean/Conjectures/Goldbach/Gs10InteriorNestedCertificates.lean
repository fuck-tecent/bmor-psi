import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.Gs10InteriorNestedCertificates : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ j : ℕ, (((F^[j]) T).Nonempty ↔ (
        ∃ A : ℕ → Finset ℕ, A 0=T ∧ (A j).Nonempty ∧ ∀ i < j, A (i+1) ⊆ F (A i)))) := by
  classical
  intro u H F T j
  constructor
  · intro h
    refine ⟨fun i => F^[i] T, rfl, h, ?_⟩
    intro i _
    exact (Function.iterate_succ_apply' F i T).le
  · rintro ⟨A, h0, ⟨x, hx⟩, step⟩
    have monoF : ∀ {S R : Finset ℕ}, S ⊆ R → F S ⊆ F R := by
      intro S R sub z hz
      obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨sub hs, ?_⟩
      intro a b hab
      obtain ⟨y, hy, lt⟩ := hp a b hab
      exact ⟨y, sub hy, lt⟩
    have bound : ∀ i ≤ j, A i ⊆ F^[i] T := by
      intro i hi
      induction i with
      | zero => rw [h0]; exact Finset.Subset.refl _
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact Finset.Subset.trans (step i hi) (monoF (ih (Nat.le_of_succ_le hi)))
    exact ⟨x, bound j (Nat.le_refl _) hx⟩
