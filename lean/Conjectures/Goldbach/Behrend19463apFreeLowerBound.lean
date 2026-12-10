import Mathlib

theorem Conjectures.Goldbach.Behrend19463apFreeLowerBound : (letI := Classical.propDecidable;
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
          (∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A, a < b → b < d → a + d ≠ 2 * b) ∧
          (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (A.card : ℝ)) := by
  refine ⟨4, by norm_num, ?_⟩
  intro N _
  obtain ⟨t, hts, htc, htf⟩ := rothNumberNat_spec N
  refine ⟨t.image (fun x => x + 1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (hts hy)
    rw [Finset.mem_Icc]
    omega
  · intro a ha b hb d hd hab hbd h
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    have h1 : a' + d' = b' + b' := by omega
    have h2 : a' = b' := htf (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
      (Finset.mem_coe.mpr hd') h1
    omega
  · rw [Finset.card_image_of_injective _ (add_left_injective 1), htc]
    exact Behrend.roth_lower_bound
