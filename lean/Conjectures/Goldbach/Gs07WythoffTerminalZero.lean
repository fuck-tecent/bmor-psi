import Mathlib.Data.Finset.Image

theorem Conjectures.Goldbach.Gs07WythoffTerminalZero : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ z ∈ S, (g z=0 ↔ ∀ w ∈ N z, g w ≠ 0)) := by
  intro S N H g hg z hz
  obtain ⟨exclude, cover⟩ := hg z hz
  constructor
  · intro hzero w hw hwzero
    exact exclude (Finset.mem_image.mpr ⟨w, hw, hwzero.trans hzero.symm⟩)
  · intro h
    by_contra hne
    obtain ⟨w, hw, hwzero⟩ := Finset.mem_image.mp (cover 0 (Nat.pos_of_ne_zero hne))
    exact h w hw hwzero
