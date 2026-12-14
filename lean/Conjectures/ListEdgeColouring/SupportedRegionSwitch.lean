import Mathlib

theorem Conjectures.ListEdgeColouring.SupportedRegionSwitch : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    let SwapLists : SetE → Lists → ℕ → ℕ → Lists := fun T L a b e => if e ∈ T then (L e).image (Equiv.swap a b) else L e
    (∀ S L a b T, Closed (Supp S L a ∪ Supp S L b) T → (Sol S (SwapLists T L a b) ↔ Sol S L))) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Supp Closed SwapLists
    S L a b T closed
  let changeColor (c : Color) : Color :=
    fun e => if e ∈ T then Equiv.swap a b (c e) else c e
  have preserve (c : Color) (proper : Proper S c)
      (fits : ∀ e ∈ S, e ∉ T → c e ∈ L e) : Proper S (changeColor c) := by
    have outside (e f : E) (he : e ∈ T) (hf : f ∈ S) (hft : f ∉ T) (hadj : Adj e f) :
        Equiv.swap a b (c f) = c f := by
      have absent : f ∉ Supp S L a ∪ Supp S L b := fun h => hft (closed.2 e he f h hadj)
      have ha : c f ≠ a := fun h =>
        absent (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h ▸ fits f hf hft⟩))
      have hb : c f ≠ b := fun h =>
        absent (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, h ▸ fits f hf hft⟩))
      exact Equiv.swap_apply_of_ne_of_ne ha hb
    intro e he f hf hadj
    have ne := proper e he f hf hadj
    dsimp only [changeColor]
    by_cases et : e ∈ T
    · rw [ite_eq_left et]
      by_cases ft : f ∈ T
      · rw [ite_eq_left ft]
        exact (Equiv.swap a b).injective.ne ne
      · rw [ite_eq_right ft, ← outside e f et hf ft hadj]
        exact (Equiv.swap a b).injective.ne ne
    · rw [ite_eq_right et]
      by_cases ft : f ∈ T
      · have symm : Adj f e := by
          obtain ⟨h, v, hv, hw⟩ := hadj
          exact ⟨h.symm, v, hw, hv⟩
        rw [ite_eq_left ft, ← outside f e ft he et symm]
        exact (Equiv.swap a b).injective.ne ne
      · rw [ite_eq_right ft]
        exact ne
  constructor
  · rintro ⟨c, hp, fits⟩
    have outside : ∀ e ∈ S, e ∉ T → c e ∈ L e := by
      intro e he het
      have h := fits e he
      simpa only [SwapLists, ite_eq_right het] using h
    refine ⟨changeColor c, preserve c hp outside, ?_⟩
    intro e he
    dsimp only [changeColor]
    by_cases het : e ∈ T
    · rw [ite_eq_left het]
      have h := fits e he
      simp only [SwapLists, ite_eq_left het] at h
      obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h
      rw [← ex, Equiv.swap_apply_self]
      exact hx
    · rw [ite_eq_right het]
      exact outside e he het
  · rintro ⟨c, hp, fits⟩
    refine ⟨changeColor c, preserve c hp (fun e he _ => fits e he), ?_⟩
    intro e he
    dsimp only [changeColor, SwapLists]
    by_cases het : e ∈ T
    · rw [ite_eq_left het, ite_eq_left het]
      exact Finset.mem_image_of_mem _ (fits e he)
    · rw [ite_eq_right het, ite_eq_right het]
      exact fits e he
