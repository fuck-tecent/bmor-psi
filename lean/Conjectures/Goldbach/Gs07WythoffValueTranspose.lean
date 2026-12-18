import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffValueTranspose : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      let H := fun g : ℕ × ℕ → ℕ => ∀ z ∈ S,
        g z ∉ (N z).image g ∧ ∀ j < g z, j ∈ (N z).image g
      ∀ g : ℕ × ℕ → ℕ, H g → (∀ z ∈ S, z.swap ∈ S) → ∀ z ∈ S, g z=g z.swap) := by
  classical
  intro S N H g hg hs
  suffices ∀ n : ℕ, ∀ z ∈ S, z.1 + z.2 = n → g z = g z.swap from
    fun z hz => this _ z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have transport : ∀ x : ℕ × ℕ, x.1 + x.2 = n →
        ∀ j ∈ (N x).image g, j ∈ (N x.swap).image g := by
      intro x hx j hj
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hwS, hm⟩ := Finset.mem_filter.mp hw
      have lt : w.1 + w.2 < n := by omega
      refine Finset.mem_image.mpr ⟨w.swap, Finset.mem_filter.mpr ⟨hs w hwS, ?_⟩,
        (ih _ lt w hwS rfl).symm⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      omega
    intro z hz hn
    have h₁ := hg z hz
    have h₂ := hg z.swap (hs z hz)
    apply le_antisymm
    · by_contra! h
      exact h₂.1 (transport z hn _ (h₁.2 _ h))
    · by_contra! h
      have he : z.swap.1 + z.swap.2 = n := (Nat.add_comm z.2 z.1).trans hn
      exact h₁.1 (transport z.swap he _ (h₂.2 _ h))
