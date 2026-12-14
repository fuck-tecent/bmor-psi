import Mathlib

theorem Conjectures.FiveFlow.OppositeWallDuality : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    (∀ d f a S, Wall d f a S → ∀ e ∈ Rim d S, ∀ b T, Wall d f b T → e ∈ Rim d T → (if (t e ∈ S ↔ t e ∈ T) then a = b else a = -b))) := by
  classical
  intro V E _ _ _ _ t h K Cut Rim Wall d f a S ws e hs b T wt ht
  have p := ws.2.2 e hs
  have q := wt.2.2 e ht
  by_cases s : t e ∈ S <;> by_cases u : t e ∈ T <;> simp only [s,u,ite_true,
    ite_false,iff_true,iff_false,not_true_eq_false] at p q ⊢
  · exact neg_injective (p.symm.trans q)
  · rw [← neg_inj,← p,neg_neg]
    exact neg_injective q
  · exact (neg_injective p).symm.trans q
  · exact neg_injective (p.symm.trans q)
