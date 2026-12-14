import Conjectures.FiveFlow.PrivateMinimization
import Conjectures.FiveFlow.FoldedCompletion

theorem Conjectures.FiveFlow.SimultaneousPrivateReduction : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Long : (E → V) → (E → V) → Finset E := fun t h => Finset.univ.filter (fun e => t e ≠ h e)
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    (Closed t h → ¬ Full t h → ∃ p : V → V, Closed (p ∘ t) (p ∘ h) ∧ ¬ Full (p ∘ t) (p ∘ h) ∧ (Long (p ∘ t) (p ∘ h)).Nonempty ∧ ∀ d ∈ Long (p ∘ t) (p ∘ h), ∃ f, Circ (p ∘ t) (p ∘ h) f ∧ ∀ e, (f e = 0 ↔ e = d))) := by
  classical
  intro V E _ _ _ _ t h K BI Cut Closed Long Circ Full hc hf
  obtain ⟨p, hp, hbad, hne, hmin⟩ := Conjectures.FiveFlow.PrivateMinimization V E t h hc hf
  refine ⟨p, hp, hbad, hne, ?_⟩
  intro d hd
  obtain ⟨f, hf', hnz⟩ := hmin d hd
  obtain ⟨g, ⟨hg, heq⟩, _⟩ := Conjectures.FiveFlow.FoldedCompletion V E (p ∘ t) (p ∘ h) d hd f hf'
  have hzero (e : E) (hz : g e = 0) : e = d := by
    by_contra hne'
    exact hnz e ((heq e hne').symm.trans hz)
  have hd0 : g d = 0 := by
    by_contra hn
    exact hbad ⟨g, hg, fun e hz => hn (hzero e hz ▸ hz)⟩
  exact ⟨g, hg, fun e => ⟨hzero e, fun he => he.symm ▸ hd0⟩⟩
