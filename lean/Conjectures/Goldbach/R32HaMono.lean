import Mathlib

theorem Conjectures.Goldbach.R32HaMono :
    by
    classical
    exact ∀ (A : Finset ℕ) (h k : ℕ), 0 ∈ A → h ≤ k →
      (Fintype.piFinset (fun _ : Fin h => A)).image (fun f : Fin h → ℕ => ∑ i : Fin h, f i) ⊆
      (Fintype.piFinset (fun _ : Fin k => A)).image (fun f : Fin k → ℕ => ∑ i : Fin k, f i) := by
  intro A h k h0 hhk s hs
  rw [Finset.mem_image] at hs ⊢
  obtain ⟨f, hf, rfl⟩ := hs
  rw [Fintype.mem_piFinset] at hf
  let F : ℕ → ℕ := fun i => if hi : i < h then f ⟨i, hi⟩ else 0
  refine ⟨fun i : Fin k => F i, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    simp only [F]
    split_ifs with hi
    · exact hf _
    · exact h0
  · have e1 : (∑ i : Fin k, F i) = ∑ i ∈ Finset.range k, F i := Fin.sum_univ_eq_sum_range F k
    have e2 : (∑ i : Fin h, f i) = ∑ i ∈ Finset.range h, F i := by
      rw [← Fin.sum_univ_eq_sum_range F h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [F, i.isLt]
    rw [e1, e2]
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ hih
      have hn : ¬ i < h := by simpa using hih
      simp [F, hn]
