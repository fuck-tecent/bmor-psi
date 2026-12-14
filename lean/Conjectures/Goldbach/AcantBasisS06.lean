import Mathlib

theorem Conjectures.Goldbach.AcantBasisS06 : (by
  classical
  exact ∀ (n : ℕ) (h : ℕ), ((Fintype.piFinset (fun _ : Fin h => (Finset.Icc 0 n))).image (fun f : Fin h → ℕ => ∑ j, f j)) = Finset.Icc 0 (h*n)) := by
  intro n h
  ext x
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    calc ∑ j : Fin h, f j
        ≤ ∑ _j : Fin h, n := Finset.sum_le_sum fun j _ => hf j
      _ = h * n := by simp
  · intro hx
    induction h generalizing x with
    | zero =>
      simp only [zero_mul, Nat.le_zero] at hx
      subst hx
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩
    | succ k ih =>
      let y := min x n
      have hy_le : y ≤ n := min_le_right x n
      have hrem : x - y ≤ k * n := by
        rcases le_total x n with hle | hge
        · simp only [y, min_eq_left hle, Nat.sub_self]; exact Nat.zero_le _
        · simp only [y, min_eq_right hge]
          rw [Nat.succ_mul] at hx
          omega
      obtain ⟨g, hg_le, hg_sum⟩ := ih (x - y) hrem
      refine ⟨Fin.cons y g, Fin.cases hy_le hg_le, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hg_sum]
      have : y ≤ x := min_le_left x n
      omega
