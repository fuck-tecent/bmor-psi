import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffConeLocality : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → ∀ z ∈ S, ∀ h : ℕ × ℕ → ℕ,
        (∀ x ∈ S, x.1≤z.1 → x.2≤z.2 →
          h x ∉ (N x).image h ∧ ∀ j < h x, j ∈ (N x).image h) → h z=g z) := by
  classical
  intro S N H g hg z hz h hh
  suffices ∀ n : ℕ, ∀ x ∈ S, x.1 ≤ z.1 → x.2 ≤ z.2 →
      x.1 + x.2 < n → h x = g x from
    this (z.1 + z.2 + 1) z hz le_rfl le_rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx hx₁ hx₂ hn
    omega
  | succ n ih =>
    intro x hx hx₁ hx₂ hn
    have he : (N x).image h = (N x).image g := by
      apply Finset.image_congr
      intro y hy
      obtain ⟨hys, hm⟩ := Finset.mem_filter.mp hy
      exact ih y hys (by omega) (by omega) (by omega)
    have ha := hh x hx hx₁ hx₂
    rw [he] at ha
    have hb := hg x hx
    exact le_antisymm (le_of_not_gt fun lt => hb.1 (ha.2 _ lt))
      (le_of_not_gt fun lt => ha.1 (hb.2 _ lt))
