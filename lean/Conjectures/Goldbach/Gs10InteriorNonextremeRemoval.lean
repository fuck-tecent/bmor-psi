import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.Gs10InteriorNonextremeRemoval : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ x ∈ F T, F (T.erase x)=(F T).erase x) := by
  classical
  intro u H F T x hx
  have hx' := (Finset.mem_filter.mp hx).2
  apply Finset.ext
  intro z
  simp only [F, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hzx, hz⟩, h⟩
    refine ⟨hzx, hz, ?_⟩
    intro a b hab
    obtain ⟨y, hy, hzy⟩ := h a b hab
    exact ⟨y, hy.2, hzy⟩
  · rintro ⟨hzx, hz, h⟩
    refine ⟨⟨hzx, hz⟩, ?_⟩
    intro a b hab
    obtain ⟨y, hy, hzy⟩ := h a b hab
    by_cases he : y = x
    · subst y
      obtain ⟨w, hw, hxw⟩ := hx' a b hab
      have hwx : w ≠ x := by
        intro hwe
        subst w
        exact (lt_irrefl _) hxw
      exact ⟨w, ⟨hwx, hw⟩, lt_trans hzy hxw⟩
    · exact ⟨y, ⟨he, hy⟩, hzy⟩
