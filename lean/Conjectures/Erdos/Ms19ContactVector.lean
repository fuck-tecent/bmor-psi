import Mathlib

theorem Conjectures.Erdos.Ms19ContactVector : (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (m : ℕ) (t : Fin m → K), (∀ i, t i ≠ 0 ∧ t i ≠ 1) →
    let y := fun j : Fin (m * 3) =>
      let p := (finProdFinEquiv : Fin m × Fin 3 ≃ Fin (m * 3)).symm j
      ![t p.1, t p.1 - 1, (1 : K)] p.2
    (∀ j, y j ≠ 0) ∧
    (∀ w : NumberField.FinitePlace K, (∃ i, w (t i) ≠ 1 ∨ w (t i - 1) < 1) ↔
      (∃ j k, w (y j) ≠ w (y k)))
) := by
  classical
  intro K _ _ m t ht y
  let e : Fin m × Fin 3 ≃ Fin (m * 3) := finProdFinEquiv
  have he (i : Fin m) (c : Fin 3) : y (e (i,c)) = ![t i,t i-1,(1:K)] c := by
    change ![t (e.symm (e (i,c))).1, t (e.symm (e (i,c))).1 - 1, (1:K)] (e.symm (e (i,c))).2 = _
    rw [e.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · intro j
    obtain ⟨⟨i,c⟩,rfl⟩ := e.surjective j
    rw [he]
    fin_cases c
    · exact (ht i).1
    · exact sub_ne_zero.mpr (ht i).2
    · exact one_ne_zero
  · intro w
    constructor
    · rintro ⟨i,h | h⟩
      · exact ⟨e (i,0),e (i,2),by simpa [he] using h⟩
      · exact ⟨e (i,1),e (i,2),by simpa [he] using h.ne⟩
    · contrapose!
      intro h j k
      have he1 (i : Fin m) : w (t i - 1) = 1 := by
        apply le_antisymm _ (h i).2
        simpa [sub_eq_add_neg, (h i).1] using w.add_le (t i) (-1)
      have hall (z : Fin (m*3)) : w (y z) = 1 := by
        obtain ⟨⟨i,c⟩,rfl⟩ := e.surjective z
        rw [he]
        fin_cases c
        · exact (h i).1
        · exact he1 i
        · exact map_one w
      rw [hall j,hall k]
