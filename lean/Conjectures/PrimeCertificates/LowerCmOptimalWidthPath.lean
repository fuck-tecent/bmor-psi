import Mathlib

-- Source: prime-certificates, lower-cm-optimal-width-path.
-- Independent proof comparing the greedy path with paths from every larger starting width.

theorem Conjectures.PrimeCertificates.LowerCmOptimalWidthPath : (by
  classical
  exact
    let edges := fun (b : ℕ) (xs : List ℕ) => (b::xs).zip xs
    let path := fun (b : ℕ) (xs : List ℕ) =>
      ((b::xs).getLast?.getD b) ≤ 64 ∧
      ∀ e ∈ edges b xs, 64 < e.1 ∧ e.1 / 2 + 2 ≤ e.2 ∧ e.2 < e.1
    let bill := fun (b : ℕ) (xs : List ℕ) (k : ℕ) =>
      ((edges b xs).map (fun e => e.1 * (e.2 - 1 + k))).sum
    ∀ b : ℕ, ∃ xs : List ℕ, path b xs ∧
      (∀ e ∈ edges b xs, e.2 = e.1/2+2) ∧
      ∀ ys : List ℕ, path b ys → ys ≠ xs →
        bill b xs 0 < bill b ys 0 ∧ bill b xs 1 < bill b ys 1) := by
  intro edges path bill
  have step (a b : ℕ) (xs : List ℕ) :
      path a (b :: xs) ↔ (64 < a ∧ a / 2 + 2 ≤ b ∧ b < a) ∧ path b xs := by
    simp only [path, edges, List.getLast?_cons, Option.getD_some, List.zip_cons_cons,
      List.forall_mem_cons, and_left_comm]
  have cost (a b : ℕ) (xs : List ℕ) (k : ℕ) :
      bill a (b :: xs) k = a * (b - 1 + k) + bill b xs k := by
    simp [bill, edges]
  have greedy (b : ℕ) : ∃ xs : List ℕ, path b xs ∧
      (∀ e ∈ edges b xs, e.2 = e.1 / 2 + 2) ∧
      ∀ c ≥ b, ∀ ys, path c ys → ∀ k,
        bill b xs k ≤ bill c ys k ∧ (ys ≠ xs → bill b xs k < bill c ys k) := by
    induction b using Nat.strong_induction_on with
    | ind b ih =>
      by_cases hb : b ≤ 64
      · refine ⟨[], by simp [path, edges, hb], by simp [edges], ?_⟩
        intro c _ ys hy k
        have hzero : bill b [] k = 0 := by simp [bill, edges]
        rw [hzero]
        refine ⟨Nat.zero_le _, ?_⟩
        cases ys with
        | nil => simp
        | cons y ys =>
          obtain ⟨⟨hc, hcy, _⟩, _⟩ := (step _ _ _).mp hy
          intro _
          rw [cost]
          exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
      · let j := b / 2 + 2
        have hj : j < b := by unfold j; omega
        obtain ⟨xs, hx, he, hopt⟩ := ih j hj
        refine ⟨j :: xs, (step _ _ _).mpr ⟨⟨by omega, le_rfl, hj⟩, hx⟩, ?_, ?_⟩
        · intro e h
          change e ∈ (b, j) :: edges j xs at h
          rcases List.mem_cons.mp h with rfl | hm
          · rfl
          · exact he _ hm
        intro c hbc ys hy k
        cases ys with
        | nil =>
          have hc : c ≤ 64 := by simpa [path, edges] using hy
          omega
        | cons y ys =>
          obtain ⟨⟨_, hcy, _⟩, hys⟩ := (step _ _ _).mp hy
          have hjy : j ≤ y := by unfold j; omega
          obtain ⟨hle, hlt⟩ := hopt y hjy ys hys k
          rw [cost, cost]
          have hedge : b * (j - 1 + k) ≤ c * (y - 1 + k) :=
            Nat.mul_le_mul hbc (by omega)
          refine ⟨Nat.add_le_add hedge hle, ?_⟩
          intro hne
          rcases hjy.eq_or_lt with rfl | h
          · exact Nat.add_lt_add_of_le_of_lt hedge (hlt fun heq => hne (by rw [heq]))
          · have hstep : b * (j - 1 + k) < b * (y - 1 + k) :=
              Nat.mul_lt_mul_of_pos_left (by unfold j at *; omega) (by omega)
            exact Nat.add_lt_add_of_lt_of_le
              (hstep.trans_le (Nat.mul_le_mul_right _ hbc)) hle
  intro b
  obtain ⟨xs, hx, he, hopt⟩ := greedy b
  exact ⟨xs, hx, he, fun ys hy hne =>
    ⟨(hopt b le_rfl ys hy 0).2 hne, (hopt b le_rfl ys hy 1).2 hne⟩⟩
