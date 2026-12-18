import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Int.Basic

theorem Conjectures.Goldbach.Gs10InteriorSquareLoss : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ x : ℕ, (F (F T)).erase x ⊆ F (T.erase x)) := by
  intro u H F T x z hz
  classical
  obtain ⟨hne, hz'⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzT, h⟩ := Finset.mem_filter.mp hz'
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hzT).1⟩, ?_⟩
  intro a b hab
  obtain ⟨y, hy, hzy⟩ := h a b hab
  obtain ⟨hyT, hy'⟩ := Finset.mem_filter.mp hy
  by_cases e : y = x
  · obtain ⟨w, hw, hyw⟩ := hy' a b hab
    have hwx : w ≠ x := by
      intro eq
      rw [eq, e] at hyw
      exact (lt_irrefl _) hyw
    exact ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩, lt_trans hzy hyw⟩
  · exact ⟨y, Finset.mem_erase.mpr ⟨e, hyT⟩, hzy⟩
