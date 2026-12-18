import Mathlib

theorem Conjectures.Goldbach.Gs03JumpPathLength : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      ∀ X Y : Finset ℕ, Relation.ReflTransGen J X Y →
        Y.card ≤ X.card ∧ ∃ f : ℕ → Finset ℕ, f 0=X ∧ f (X.card-Y.card)=Y ∧
          ∀ i < X.card-Y.card, J (f i) (f (i+1))) := by
  intro d hd I J X Y path
  have drop : ∀ {A B}, J A B → B.card + 1 = A.card := by
    intro A B h
    obtain ⟨i, _, s, _, hi, hj, hz, rfl⟩ := h
    let j := (i+s) % d
    have ne : j ≠ i := by
      intro e
      change (j+s) % d ∉ A at hz
      rw [e] at hz
      exact hz hj
    have hm : j ∈ A.erase i := Finset.mem_erase.mpr ⟨ne, hj⟩
    have hn : (j+s) % d ∉ (A.erase i).erase j :=
      fun h' => hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hm,
      Finset.card_erase_add_one hi]
  induction path with
  | refl => exact ⟨le_rfl, fun _ => X, rfl, rfl, by simp⟩
  | @tail A B _ step ih =>
    obtain ⟨hle, f, hf, he, hp⟩ := ih
    have h := drop step
    let n := X.card - A.card
    have len : X.card - B.card = n + 1 := by omega
    rw [len]
    refine ⟨by omega, fun k => if k ≤ n then f k else B, by simp [hf], by simp, ?_⟩
    intro k hk
    by_cases e : k = n
    · subst k
      change f n = A at he
      simp [he, step]
    · simp only [ite_eq_left (show k ≤ n by omega), ite_eq_left (show k+1 ≤ n by omega)]
      exact hp k (by omega)
