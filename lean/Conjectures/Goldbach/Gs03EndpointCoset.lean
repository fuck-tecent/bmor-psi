import Mathlib

theorem Conjectures.Goldbach.Gs03EndpointCoset : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      3 ∣ d → ∀ X : Finset ℕ, X ⊆ I → ∀ i ∈ F X, ∀ j ∈ F X, i % 3=j % 3) := by
  classical
  intro d hd I J F hdiv X _ i hi j hj
  let w := fun a : ℕ => if a % 3 = i % 3 then 0 else 1
  have step : ∀ A B, J A B → (∑ a ∈ A, w a) % 2 = (∑ a ∈ B, w a) % 2 := by
    intro A B h
    obtain ⟨a, _, s, hs, h⟩ := h
    let b := (a+s) % d
    let c := (b+s) % d
    change a ∈ A ∧ b ∈ A ∧ c ∉ A ∧ B = insert c ((A.erase a).erase b) at h
    obtain ⟨ha,hb,hc,rfl⟩ := h
    have hs' : s % 3 = 1 ∨ s % 3 = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      omega
    have h₁ : b % 3 = (a+s) % 3 := Nat.mod_mod_of_dvd _ hdiv
    have h₂ : c % 3 = (b+s) % 3 := Nat.mod_mod_of_dvd _ hdiv
    have hab : b ≠ a := by omega
    have hb' := Finset.mem_erase.mpr ⟨hab,hb⟩
    have hc' : c ∉ (A.erase a).erase b := fun h =>
      hc (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [Finset.sum_insert hc', ← Finset.add_sum_erase A w ha,
      ← Finset.add_sum_erase (A.erase a) w hb']
    generalize (∑ x ∈ (A.erase a).erase b, w x) = n
    unfold w
    split_ifs <;> omega
  have inv : ∀ A, Relation.ReflTransGen J X A →
      (∑ a ∈ X, w a) % 2 = (∑ a ∈ A, w a) % 2 := by
    intro A h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step _ _ h)
  have e := (inv _ (Finset.mem_filter.mp hi).2).symm.trans (inv _ (Finset.mem_filter.mp hj).2)
  by_contra h
  simp [w, Ne.symm h] at e
