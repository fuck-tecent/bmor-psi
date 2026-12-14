import Conjectures.FiveFlow.FoldedCompletion

theorem Conjectures.FiveFlow.PrivateFromContraction : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    let Fold : E → V → V := fun d x => if x = h d then t d else x
    let Private : E → (E → K) → Prop := fun d f => Circ t h f ∧ ∀ e, (f e = 0 ↔ e = d)
    (∀ d ∈ Long t h, Full (Fold d ∘ t) (Fold d ∘ h) → Full t h ∨ ∃ f, Private d f)) := by
  classical
  intro V E _ _ _ _ t h K BI Long Circ Full Fold Private d hd
  rintro ⟨f, hf, hnz⟩
  obtain ⟨g, ⟨hg, heq⟩, _⟩ := Conjectures.FiveFlow.FoldedCompletion V E t h d hd f hf
  have hne (e : E) (he : e ≠ d) : g e ≠ 0 := by
    rw [heq e he]
    exact hnz e
  by_cases h0 : g d = 0
  · right
    refine ⟨g, hg, fun e => ⟨fun hz => ?_, fun he => he.symm ▸ h0⟩⟩
    exact Classical.byContradiction fun h => hne e h hz
  · left
    refine ⟨g, hg, fun e => ?_⟩
    by_cases he : e = d
    · exact he.symm ▸ h0
    · exact hne e he
