import Mathlib

theorem Conjectures.Goldbach.Gs03SingletonBackwardSearch : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      ∀ X : Finset ℕ, X ⊆ I → ∀ i ∈ I,
        (i ∈ F X ↔ Relation.ReflTransGen J (I.erase i) (I \ X))) := by
  classical
  intro d hd I J F X hX i hi
  have step : ∀ {A B : Finset ℕ}, J A B → J (I \ B) (I \ A) := by
    intro A B h
    obtain ⟨a, ha, s, hs, h1, h2, h3, rfl⟩ := h
    let b := (a+s) % d
    let c := (b+s) % d
    change b ∈ A at h2
    change c ∉ A at h3
    have hb : b ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    have hc : c ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    let D := I \ insert c ((A.erase a).erase b)
    refine ⟨a, ha, s, hs, ?_⟩
    change a ∈ D ∧ b ∈ D ∧ c ∉ D ∧ I \ A = insert c ((D.erase a).erase b)
    have hac : a ≠ c := fun e => h3 (e ▸ h1)
    have hbc : b ≠ c := fun e => h3 (e ▸ h2)
    refine ⟨by simp [D, ha, hac], by simp [D, hb, hbc], by simp [D], ?_⟩
    ext x
    by_cases xa : x = a
    · subst x
      simp [D, hac, h1]
    by_cases xb : x = b
    · subst x
      simp [D, hbc, h2]
    by_cases xc : x = c
    · subst x
      simp [hc, h3]
    simp [D, xa, xb, xc]
  have rev : ∀ {A B : Finset ℕ}, Relation.ReflTransGen J A B →
      Relation.ReflTransGen J (I \ B) (I \ A) := by
    intro A B h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (step h) ih
  unfold F
  rw [Finset.mem_filter, and_iff_right hi, ← Finset.sdiff_singleton_eq_erase]
  exact ⟨fun h => rev h, fun h => by
    simpa only [Finset.sdiff_sdiff_eq_self hX,
      Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr hi)] using rev h⟩
