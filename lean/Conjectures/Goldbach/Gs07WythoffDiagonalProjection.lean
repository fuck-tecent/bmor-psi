import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Set.Function

theorem Conjectures.Goldbach.Gs07WythoffDiagonalProjection : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ j : ℕ, Set.InjOn (fun z : ℕ × ℕ => (z.1 : ℤ)-z.2) ↑(S.filter (fun z => g z=j))) := by
  classical
  intro S N H g hg j x hx y hy eq
  obtain ⟨sx,gx⟩ := Finset.mem_filter.mp hx
  obtain ⟨sy,gy⟩ := Finset.mem_filter.mp hy
  change (x.1:ℤ)-x.2 = (y.1:ℤ)-y.2 at eq
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact ((hg y sy).1 (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
      ⟨sx, Or.inr (Or.inr ⟨h, by omega, by omega⟩)⟩, gx.trans gy.symm⟩)).elim
  · exact Prod.ext h (by omega)
  · exact ((hg x sx).1 (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
      ⟨sy, Or.inr (Or.inr ⟨h, by omega, by omega⟩)⟩, gy.trans gx.symm⟩)).elim
