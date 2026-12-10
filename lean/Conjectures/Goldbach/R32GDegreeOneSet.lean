import Mathlib

theorem Conjectures.Goldbach.R32GDegreeOneSet : (by
    classical
    exact ∀ n : ℕ, 1 ≤ n →
      (Finset.Icc 1 n).filter (fun j : ℕ => j ≠ 1 ∧ (1 + j).Prime) =
      ((Finset.Icc 3 (n + 1)).filter (fun p : ℕ => p.Prime)).image (fun p : ℕ => p - 1)) := by
  classical
  intro n _
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hj, hjn⟩, hne, hprime⟩
    exact ⟨1 + j, ⟨⟨by omega, by omega⟩, hprime⟩, by omega⟩
  · rintro ⟨p, ⟨⟨hp, hpn⟩, hprime⟩, rfl⟩
    have hsucc : 1 + (p - 1) = p := by omega
    exact ⟨⟨by omega, by omega⟩, by omega, hsucc.symm ▸ hprime⟩
