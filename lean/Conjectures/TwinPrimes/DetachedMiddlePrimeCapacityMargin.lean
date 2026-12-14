import Mathlib

theorem Conjectures.TwinPrimes.DetachedMiddlePrimeCapacityMargin : (by
  classical
  exact
    ∀ (n : ℕ) (v : Fin n → ℝ) (u p : ℝ), 2/1000000 ≤ u → u ≤ 1/3+1/1000000 →
    2499/10000 < p → p ≤ 2501/10000 → (∀ i, 0 ≤ v i) → Antitone v →
    (∀ i, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), v j)+2*v i ≤ 37451/100000) →
    (∃ s : Finset (Fin n), let x := ∑ i ∈ s, v i
                          let z := ∑ i ∈ sᶜ, v i
                          x ≤ u-1/1000000 ∧ 2*u+p+2*z ≤ 999302/1000000 ∧
                          2*u+5*p+2*z ≤ 1999702/1000000) ∧
    (∃ c : Fin 3 → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j) = 5/8 ∧ ∀ j, c j < p)) := by
  classical
  intro n v u p hu hU hp hP hv _ hprefix
  constructor
  · let A := u - 1/1000000
    let B := 37451/100000 - A
    have hA : 0 ≤ A := by unfold A; linarith
    have hB : 0 ≤ B := by unfold B A; linarith
    -- Insert indices in increasing order. If the new term fits in neither
    -- bin, the preceding weight plus twice the term exceeds total capacity.
    have pack (T : Finset (Fin n)) : ∃ s ⊆ T, (∑ i ∈ s, v i) ≤ A ∧
        (∑ i ∈ T, v i) - (∑ i ∈ s, v i) ≤ B := by
      induction T using Finset.induction_on_max with
      | empty => exact ⟨∅, Finset.empty_subset _, by simpa using hA, by simpa using hB⟩
      | insert i T hlt ih =>
        obtain ⟨s, hs, hx, hz⟩ := ih
        have hi : i ∉ T := fun e => (lt_irrefl i) (hlt i e)
        have his : i ∉ s := fun e => hi (hs e)
        rw [Finset.sum_insert hi]
        by_cases hf : v i + (∑ j ∈ s, v j) ≤ A
        · refine ⟨insert i s, Finset.insert_subset_insert i hs, ?_, ?_⟩
          · rwa [Finset.sum_insert his]
          · rw [Finset.sum_insert his]
            linarith
        · have sub : T ⊆ Finset.univ.filter (fun j : Fin n => j < i) := by
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt j hj⟩
          have le := Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hv j)
          refine ⟨s, hs.trans (Finset.subset_insert _ _), hx, ?_⟩
          unfold B
          linarith [hprefix i]
    obtain ⟨s, _, hx, hz⟩ := pack Finset.univ
    refine ⟨s, hx, ?_, ?_⟩
    · unfold B A at hz
      linarith [Finset.sum_add_sum_compl s v]
    · unfold B A at hz
      linarith [Finset.sum_add_sum_compl s v]
  · refine ⟨fun _ => 5/24, fun _ => by norm_num, ?_, fun _ => by linarith⟩
    norm_num
