import Mathlib

theorem Conjectures.FiveFlow.BridgeCutEquivalence : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Closed : (E → V) → (E → V) → Prop := fun t h => ∀ S, (Cut t h S).card ≠ 1
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Alt : Prop := ∀ d, Reach (fun e => e ≠ d) (fun e => e ≠ d) (h d) (t d)
    (Alt ↔ Closed t h)) := by
  classical
  intro V E _ _ _ _ t h
  dsimp only
  constructor
  · intro hAlt S hcard
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
    have hd_mem : d ∈ Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S)) := by
      rw [hd]; exact Finset.mem_singleton_self d
    have hd_cross : ¬(t d ∈ S ↔ h d ∈ S) := (Finset.mem_filter.mp hd_mem).2
    have hstep : ∀ x y,
        (∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨ (e ≠ d ∧ h e = x ∧ t e = y)) →
        (x ∈ S ↔ y ∈ S) := by
      rintro x y ⟨e, ⟨hne, rfl, rfl⟩ | ⟨hne, rfl, rfl⟩⟩
      · have hnot : e ∉ Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S)) := by
          rw [hd, Finset.mem_singleton]; exact hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot
      · have hnot : e ∉ Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S)) := by
          rw [hd, Finset.mem_singleton]; exact hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        exact hnot.symm
    have hreach : ∀ x y,
        Relation.ReflTransGen
          (fun x y => ∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨ (e ≠ d ∧ h e = x ∧ t e = y)) x y →
        (x ∈ S ↔ y ∈ S) := by
      intro x y hr
      induction hr with
      | refl => exact Iff.rfl
      | tail _ hxy ih => exact ih.trans (hstep _ _ hxy)
    exact hd_cross (hreach (h d) (t d) (hAlt d)).symm
  · intro hClosed d
    by_contra hno
    let R := Relation.ReflTransGen
      (fun x y => ∃ e, (e ≠ d ∧ t e = x ∧ h e = y) ∨ (e ≠ d ∧ h e = x ∧ t e = y))
    let S : Finset V := Finset.univ.filter (fun v => R (h d) v)
    have hcut : Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S)) = {d} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, S]
      constructor
      · intro hcross
        by_contra hne
        apply hcross
        constructor
        · intro ht
          exact Relation.ReflTransGen.tail ht ⟨e, Or.inl ⟨hne, rfl, rfl⟩⟩
        · intro hh
          exact Relation.ReflTransGen.tail hh ⟨e, Or.inr ⟨hne, rfl, rfl⟩⟩
      · rintro rfl hiff
        exact hno (hiff.mpr Relation.ReflTransGen.refl)
    exact hClosed S (by rw [hcut, Finset.card_singleton])
