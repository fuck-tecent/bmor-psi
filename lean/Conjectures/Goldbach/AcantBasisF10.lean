import Mathlib

theorem Conjectures.Goldbach.AcantBasisF10 : (by
  classical
  exact ((Fintype.piFinset (fun _ : Fin 3 => ({0, 2, 4, 8} : Finset (ℤ)))).image (fun f : Fin 3 → ℤ => ∑ j, f j)) = ({0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24} : Finset (ℤ))) := by
  ext z
  simp only [Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_three,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 | h2 <;> simp [h0, h1, h2]
  · intro hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0, 0, 0], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 0, 2], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 0, 4], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 2, 4], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 0, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 2, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 4, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![2, 4, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![0, 8, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![2, 8, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![4, 8, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
    · exact ⟨![8, 8, 8], fun i => by fin_cases i <;> simp, by norm_num⟩
