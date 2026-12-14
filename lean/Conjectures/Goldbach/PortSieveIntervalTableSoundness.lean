import Mathlib

theorem Conjectures.Goldbach.PortSieveIntervalTableSoundness : (by
  classical
  exact
    let rowValid : ℕ → (ℕ × ℕ × ℕ × ℕ) → Prop := fun margin r =>
        r.1 < r.2.1 ∧ r.2.2.2 + margin ≤ r.2.2.1
      let checks := fun (last margin : ℕ) =>
        List.rec (motive := fun _ : List (ℕ × ℕ × ℕ × ℕ) => ℕ → Prop) (fun first : ℕ => first = last)
          (fun r _ ih first => first = r.1 ∧ rowValid margin r ∧ ih r.2.1)
      ∀ rows : List (ℕ × ℕ × ℕ × ℕ), ∀ first last margin x : ℕ,
        checks last margin rows first → first < last → first ≤ x → x ≤ last →
        ∃ r ∈ rows, r.1 ≤ x ∧ x ≤ r.2.1 ∧ r.2.2.2 + margin ≤ r.2.2.1) := by
  intro rowValid checks rows
  induction rows with
  | nil =>
    intro first last margin x h hlt _ _
    change first = last at h
    omega
  | cons r rs ih =>
    intro first last margin x h hlt hfx hxl
    change first = r.1 ∧ (r.1 < r.2.1 ∧ r.2.2.2 + margin ≤ r.2.2.1) ∧ checks last margin rs r.2.1 at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    by_cases hx : x ≤ r.2.1
    · exact ⟨r, by simp, by omega, hx, h3⟩
    · obtain ⟨r', hr', h5⟩ := ih r.2.1 last margin x h4 (by omega) (by omega) hxl
      exact ⟨r', by simp [hr'], h5⟩
