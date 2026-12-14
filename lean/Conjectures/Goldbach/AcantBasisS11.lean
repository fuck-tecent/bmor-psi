import Mathlib

theorem Conjectures.Goldbach.AcantBasisS11 : (by
  classical
  exact ∀ n h : ℕ, ((Fintype.piFinset (fun _ : Fin h => (Finset.Icc 0 n))).image (fun f : Fin h → ℕ => ∑ j, f j)).card = h*n+1) := by
  intro n h
  have key : ((Fintype.piFinset (fun _ : Fin h => (Finset.Icc 0 n))).image
      (fun f : Fin h → ℕ => ∑ j, f j)) = Finset.Icc 0 (h*n) := by
    ext m
    simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩
      calc ∑ j, f j ≤ ∑ _j : Fin h, n := Finset.sum_le_sum (fun j _ => hf j)
        _ = h * n := by simp
    · intro hm
      induction h generalizing m with
      | zero =>
        refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        omega
      | succ h ih =>
        rw [add_mul, one_mul] at hm
        obtain ⟨g, hg, hgs⟩ := ih (m - min m n) (by omega)
        refine ⟨Fin.cons (min m n) g, fun j => ?_, ?_⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · simp
          · simpa using hg i
        · rw [Fin.sum_cons, hgs]
          omega
  rw [key, Nat.card_Icc]
  omega
