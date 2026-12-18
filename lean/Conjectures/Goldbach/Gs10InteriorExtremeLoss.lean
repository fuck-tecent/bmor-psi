import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.Gs10InteriorExtremeLoss : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, 2 ≤ T.card → (F T).card+2 ≤ T.card) := by
  classical
  intro u H F T h
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  have hd : T.min' hn ≠ T.max' hn := by
    intro he
    have hs : T ⊆ {T.max' hn} := by
      intro x hx
      exact Finset.mem_singleton.mpr (le_antisymm (T.le_max' x hx)
        (he ▸ T.min'_le x hx))
    have hc := Finset.card_le_card hs
    rw [Finset.card_singleton] at hc
    omega
  have hs : F T ⊆ (T.erase (T.min' hn)).erase (T.max' hn) := by
    intro x hx
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨y, hy, hxy⟩ := hp 1 0 (Or.inl one_ne_zero)
    obtain ⟨z, hz, hxz⟩ := hp (-1) 0 (Or.inl (by decide))
    simp [H] at hxy hxz
    have := T.le_max' y hy
    have hm := T.min'_le z hz
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, ht⟩⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hd.symm, T.max'_mem hn⟩),
    Finset.card_erase_of_mem (T.min'_mem hn)] at hc
  omega
