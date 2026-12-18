import Mathlib.Data.Finset.Image

theorem Conjectures.Goldbach.Gs07WythoffValuesAgree : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g h, H g → H h → ∀ z ∈ S, g z=h z) := by
  classical
  intro S N H g h hg hh z
  induction z using (measure (fun w : ℕ × ℕ => w.1 + w.2)).wf.induction with
  | h z ih =>
    intro hz
    have images : (N z).image g = (N z).image h := by
      apply Finset.image_congr
      intro w hw
      obtain ⟨hwS, step⟩ := Finset.mem_filter.mp hw
      apply ih w _ hwS
      change w.1 + w.2 < z.1 + z.2
      rcases step with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, _⟩ <;> omega
    obtain ⟨ng, lg⟩ := hg z hz
    obtain ⟨nh, lh⟩ := hh z hz
    rw [images] at ng lg
    exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => nh (lg _ lt))
      (Nat.le_of_not_gt fun lt => ng (lh _ lt))
