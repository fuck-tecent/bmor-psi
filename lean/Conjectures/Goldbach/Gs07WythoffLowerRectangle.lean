import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs07WythoffLowerRectangle : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ z ∈ S, ∀ j < g z, ∃ w ∈ S, w.1 ≤ z.1 ∧ w.2 ≤ z.2 ∧ g w=j) := by
  intro S N H g hg z hz j hj
  obtain ⟨w,hw,e⟩ := Finset.mem_image.mp ((hg z hz).2 j hj)
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hw
  exact ⟨w,hs,by omega,by omega,e⟩
