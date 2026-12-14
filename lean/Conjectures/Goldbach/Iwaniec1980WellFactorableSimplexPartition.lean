import Mathlib



theorem Conjectures.Goldbach.Iwaniec1980WellFactorableSimplexPartition : (letI := Classical.propDecidable;
∀ (r : ℕ) (D U V : ℝ) (f : Fin r → ℝ),
  1 ≤ D → 1 ≤ U → 1 ≤ V → U * V = D →
  (∀ i : Fin r, 1 ≤ f i) →
  (∀ i j : Fin r, i ≤ j → f j ≤ f i) →
  (∀ k : Fin r,
    ((∏ i ∈ (Finset.univ : Finset (Fin r)).filter (fun i => i < k), f i) *
      ((f k) ^ 2)) ≤ D) →
  ∃ (I : Finset (Fin r)),
    (∏ i ∈ I, f i) ≤ U ∧
    (∏ i ∈ (Finset.univ : Finset (Fin r)) \ I, f i) ≤ V) := by
  classical
  intro r D U V f _ hU hV hUV hf _ hprefix
  letI := Classical.propDecidable
  have pack (s : Finset (Fin r)) : ∃ I ⊆ s, (∏ i ∈ I, f i) ≤ U ∧ (∏ i ∈ s \ I, f i) ≤ V := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨∅, by simp, by simpa using hU, by simpa using hV⟩
    | insert k s hmax ih =>
      obtain ⟨I,hI,hu,hv⟩ := ih
      have hks : k ∉ s := fun h => lt_irrefl k (hmax k h)
      have hki : k ∉ I := fun h => hks (hI h)
      by_cases hfit : f k * (∏ i ∈ I, f i) ≤ U
      · refine ⟨insert k I, Finset.insert_subset_insert k hI, by simpa [Finset.prod_insert hki] using hfit, ?_⟩
        have he : insert k s \ insert k I = s \ I := by ext i; grind
        simpa [he] using hv
      · refine ⟨I, hI.trans (Finset.subset_insert _ _), hu, ?_⟩
        rw [Finset.insert_sdiff_of_notMem _ hki, Finset.prod_insert (by simpa [hks])]
        by_contra! hbad
        have hp := mul_lt_mul_of_pos_right (lt_of_not_ge hfit) (show 0 < V by linarith)
        have hfpos : 0 < f k * (∏ i ∈ I, f i) := lt_trans (by linarith : 0 < U) (lt_of_not_ge hfit)
        have hh := lt_trans hp (mul_lt_mul_of_pos_left hbad hfpos)
        have hs : (∏ i ∈ s, f i) ≤ (∏ i ∈ Finset.univ.filter (fun i => i < k), f i) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax i hi⟩)
            (fun i _ => (zero_le_one.trans (hf i))) (fun i _ _ => hf i)
        have hb := (mul_le_mul_of_nonneg_right hs (sq_nonneg (f k))).trans (hprefix k)
        rw [← Finset.prod_sdiff hI] at hb
        rw [hUV] at hh
        nlinarith only [hb,hh]
  obtain ⟨I,_,hu,hv⟩ := pack Finset.univ
  exact ⟨I,hu,hv⟩
