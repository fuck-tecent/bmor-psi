import Mathlib

theorem Conjectures.ListEdgeColouring.TwoColorSwitch : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Band : SetE → Color → ℕ → ℕ → SetE := fun S c a b => S.filter (fun e => c e = a ∨ c e = b)
    let Switch : SetE → Color → ℕ → ℕ → Color := fun T c a b e => if e ∈ T then Equiv.swap a b (c e) else c e
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    (∀ S c a b T, Proper S c → Closed (Band S c a b) T → Proper S (Switch T c a b))) := by
  classical
  intro V E _ ends SetE Color Adj Proper Band Switch Closed S c a b T proper closed
  have outside (e f : E) (he : e ∈ T) (hf : f ∈ S) (hft : f ∉ T) (hadj : Adj e f) :
      Equiv.swap a b (c f) = c f := by
    have notBand : ¬ (c f = a ∨ c f = b) :=
      fun h => hft (closed.2 e he f (Finset.mem_filter.mpr ⟨hf, h⟩) hadj)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => notBand (.inl h)) (fun h => notBand (.inr h))
  intro e he f hf hadj
  have ne := proper e he f hf hadj
  dsimp only [Switch]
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
