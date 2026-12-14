import Mathlib

theorem Conjectures.Goldbach.PortLinnikPositiveDyadicPadding : (by
  classical
  exact
    ∀ (m k : ℕ) (rest : List ℕ), m+1 ≤ k → (∀ x ∈ rest, 1 ≤ x) →
      ∃ out : List ℕ, out.length = (k :: rest).length + m ∧
        (∀ x ∈ out, 1 ≤ x) ∧
        (out.map (fun x => (2 : ℕ)^x)).sum = ((k :: rest).map (fun x => (2 : ℕ)^x)).sum) := by
  intro m
  induction m with
  | zero =>
    intro k rest hk hr
    refine ⟨k :: rest, by simp, ?_, rfl⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact hr x hx
  | succ m ih =>
    intro k rest hk hr
    obtain ⟨out, h1, h2, h3⟩ := ih (k-1) ((k-1) :: rest) (by omega) (by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hr x hx)
    refine ⟨out, ?_, h2, ?_⟩
    · simp only [List.length_cons] at h1 ⊢
      omega
    · rw [h3]
      simp only [List.map_cons, List.sum_cons]
      have hk2 : (2:ℕ)^k = 2^(k-1)*2 := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hk2]
      ring
