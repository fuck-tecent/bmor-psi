import Mathlib.Algebra.BigOperators.Group.List.Basic

theorem Conjectures.Goldbach.PortLinnikBinaryExponentList : (by
  classical
  exact
    let binaryExponents : ℕ → ℕ → List ℕ :=
        (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ : ℕ => [])
          (fun _ digits M =>
            let rest := (digits (M / 2)).map (fun j => j + 1)
            if M % 2 = 1 then 0 :: rest else rest))
      show Prop from
      show Prop from (∀ b M : ℕ, M < 2 ^ b → ((binaryExponents b M).map (fun j => (2 : ℕ)^j)).sum = M) ∧
      (∀ b M : ℕ, (binaryExponents b M).length ≤ b) ∧
      (∀ b M : ℕ, 1 ≤ b → M ≤ 2 ^ b - 2 → (binaryExponents b M).length ≤ b - 1)) := by
  intro digits
  have step (b M : ℕ) : digits (b+1) M =
      if M % 2 = 1 then 0 :: (digits b (M/2)).map (fun j => j+1)
      else (digits b (M/2)).map (fun j => j+1) := by rfl
  have shift (l : List ℕ) :
      ((l.map (fun j => j+1)).map (fun j => (2 : ℕ)^j)).sum =
        (l.map (fun j => (2 : ℕ)^j)).sum * 2 := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, pow_succ, Nat.add_mul]
  have bounds (b M : ℕ) : (digits b M).length ≤ b ∧
      ((digits b M).length = b → 2 ^ b ≤ M + 1) := by
    induction b generalizing M with
    | zero => change 0 ≤ 0 ∧ (0 = 0 → 2^0 ≤ M+1); omega
    | succ b ih =>
      obtain ⟨hle, hfull⟩ := ih (M/2)
      rw [step, pow_succ]
      split <;> simp only [List.length_cons, List.length_map] <;> omega
  refine ⟨?_, fun b M => (bounds b M).1, ?_⟩
  · intro b M h
    induction b generalizing M with
    | zero => change 0 = M; omega
    | succ b ih =>
      rw [pow_succ] at h
      have half := ih (M/2) (by omega)
      rw [step]
      split <;> simp only [List.map_cons, List.sum_cons, shift, half, pow_zero] <;> omega
  · intro b M hb hM
    obtain ⟨hle, hfull⟩ := bounds b M
    have hp : 2 ^ 1 ≤ (2 : ℕ) ^ b := Nat.pow_le_pow_right (by decide) hb
    omega
