import Mathlib


theorem Conjectures.FiveFlow.BridgeObstruction : (
by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    (∀ f, Circ t h f → ∀ d, f d ≠ 0 → Reach (fun e => e ≠ d ∧ f e ≠ 0) (fun e => e ≠ d ∧ f e ≠ 0) (h d) (t d))
  ) := by
  classical
  intro V E _ _ _ _ t h K BI Circ Arc Reach f hc d hd
  let U : E → Prop := fun e => e ≠ d ∧ f e ≠ 0
  let S : Finset V := Finset.univ.filter (Reach U U (h d))
  have hm : ∀ x, x ∈ S ↔ Reach U U (h d) x := by
    intro x
    simp [S]
  by_contra hn
  have ht : t d ∉ S := fun he => hn ((hm _).mp he)
  have hh : h d ∈ S := (hm _).mpr Relation.ReflTransGen.refl
  have he : ∀ e, U e → (t e ∈ S ↔ h e ∈ S) := by
    intro e hue
    rw [hm, hm]
    constructor
    · intro hp
      exact Relation.ReflTransGen.tail hp ⟨e, Or.inl ⟨hue, rfl, rfl⟩⟩
    · intro hp
      exact Relation.ReflTransGen.tail hp ⟨e, Or.inr ⟨hue, rfl, rfl⟩⟩
  have hs : ∑ x ∈ S, BI t h f x = 0 := Finset.sum_eq_zero (fun x _ => hc x)
  dsimp only [BI] at hs
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq] at hs
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem d (Finset.mem_univ _)] at hs
  · simp [ht, hh, hd] at hs
  · intro e _ hed
    by_cases hf : f e = 0
    · simp [hf]
    · simp [he e ⟨hed, hf⟩]
