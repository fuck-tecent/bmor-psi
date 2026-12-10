import Mathlib

private lemma tm18_shift_right (w : Bool) (f : ℤ → Bool) (t : ℕ) :
    (fun i : ℤ => let j : ℤ := i + 1
      if j = 0 then w else if -(t : ℤ) ≤ j ∧ j < 0 then w else f (j + (t : ℤ)))
      = fun i : ℤ =>
        if -(((t + 1 : ℕ)) : ℤ) ≤ i ∧ i < 0 then w else f (i + (((t + 1 : ℕ)) : ℤ)) := by
  funext i
  dsimp only
  push_cast
  by_cases h0 : i + 1 = 0
  · have hC : -(↑t + 1) ≤ i ∧ i < 0 := by omega
    rw [if_pos h0, if_pos hC]
  · by_cases hB : -(↑t) ≤ i + 1 ∧ i + 1 < 0
    · have hC : -(↑t + 1) ≤ i ∧ i < 0 := by obtain ⟨b1, b2⟩ := hB; constructor <;> omega
      rw [if_neg h0, if_pos hB, if_pos hC]
    · have hC : ¬ (-(↑t + 1) ≤ i ∧ i < 0) := by
        rintro ⟨hh1, hh2⟩
        apply hB
        constructor <;> omega
      rw [if_neg h0, if_neg hB, if_neg hC]
      congr 1
      omega

private lemma tm18_shift_left (w : Bool) (f : ℤ → Bool) (t : ℕ) :
    (fun i : ℤ => let j : ℤ := i + (-1)
      if j = 0 then w else if 0 < j ∧ j ≤ (t : ℤ) then w else f (j - (t : ℤ)))
      = fun i : ℤ =>
        if 0 < i ∧ i ≤ (((t + 1 : ℕ)) : ℤ) then w else f (i - (((t + 1 : ℕ)) : ℤ)) := by
  funext i
  dsimp only
  push_cast
  by_cases h0 : i + (-1) = 0
  · have hC : 0 < i ∧ i ≤ (↑t + 1) := by omega
    rw [if_pos h0, if_pos hC]
  · by_cases hB : 0 < i + (-1) ∧ i + (-1) ≤ (t : ℤ)
    · have hC : 0 < i ∧ i ≤ (↑t + 1) := by obtain ⟨b1, b2⟩ := hB; constructor <;> omega
      rw [if_neg h0, if_pos hB, if_pos hC]
    · have hC : ¬ (0 < i ∧ i ≤ (↑t + 1)) := by
        rintro ⟨hh1, hh2⟩
        apply hB
        constructor <;> omega
      rw [if_neg h0, if_neg hB, if_neg hC]
      congr 1
      omega

theorem Conjectures.Goldbach.TmEighteenUnaryBlockScanMacros :
by
    classical
    exact
      let Config := fun k : ℕ => Fin k × (ℤ → Bool)
      let Move := fun k : ℕ => Bool × Bool × Fin k
      let Row := fun k : ℕ => Option (Move k) × Option (Move k)
      let Machine := fun k : ℕ => Fin k → Row k
      let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option (Config k)) (some c)
          (fun _ previous => previous.bind (step M)) t
      let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
      let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
        (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
          ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
      let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
        (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
      let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
        ∃ t : ℕ, 0 < t ∧ run M c t = some d
      let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
        ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
          (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
      ∀ (M : Machine 18) (s : Fin 18) (w : Bool) (f : ℤ → Bool) (k : ℕ),
        ((M s).2 = some (w, true, s) →
          (∀ i : ℤ, 0 ≤ i → i < (k : ℤ) → f i = true) →
          run M (s, f) k = some (s, fun i : ℤ =>
            if -(k : ℤ) ≤ i ∧ i < 0 then w else f (i + (k : ℤ)))) ∧
        ((M s).2 = some (w, false, s) →
          (∀ i : ℤ, -(k : ℤ) < i → i ≤ 0 → f i = true) →
          run M (s, f) k = some (s, fun i : ℤ =>
            if 0 < i ∧ i ≤ (k : ℤ) then w else f (i - (k : ℤ)))) := by
  intro Config Move Row Machine step run blank pair output reaches pairRules M s w f k
  constructor
  · intro hrow hf
    have key : ∀ t : ℕ, t ≤ k →
        run M (s, f) t = some (s, fun i : ℤ =>
          if -(t : ℤ) ≤ i ∧ i < 0 then w else f (i + (t : ℤ))) := by
      intro t
      induction t with
      | zero =>
        intro _
        show some (s, f) = some (s, fun i : ℤ =>
          if -(((0 : ℕ)) : ℤ) ≤ i ∧ i < 0 then w else f (i + (((0 : ℕ)) : ℤ)))
        congr 2
        funext i
        have hz : ¬ ((0 : ℤ) ≤ i ∧ i < 0) := by omega
        simp only [Nat.cast_zero, neg_zero, hz, if_false, add_zero]
      | succ t ih =>
        intro ht
        have hft : f ((t : ℕ) : ℤ) = true := by
          apply hf
          · omega
          · omega
        have h0 : (if -(t : ℤ) ≤ 0 ∧ (0 : ℤ) < 0 then w else f ((0 : ℤ) + (t : ℤ))) = true := by
          have hz : ¬ (-(t : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) < 0) := by omega
          simp only [hz, if_false]
          simpa using hft
        show (run M (s, f) t).bind (step M) = some (s, fun i : ℤ =>
          if -(((t + 1 : ℕ)) : ℤ) ≤ i ∧ i < 0 then w else f (i + (((t + 1 : ℕ)) : ℤ)))
        rw [ih (by omega)]
        show step M (s, fun i : ℤ => if -(t : ℤ) ≤ i ∧ i < 0 then w else f (i + (t : ℤ))) =
          some (s, fun i : ℤ =>
            if -(((t + 1 : ℕ)) : ℤ) ≤ i ∧ i < 0 then w else f (i + (((t + 1 : ℕ)) : ℤ)))
        dsimp only [step]
        simp only [h0, hrow]
        show some (s, fun i : ℤ => if (i + 1) = 0 then w else if -(t : ℤ) ≤ i + 1 ∧ i + 1 < 0 then w else f ((i + 1) + (t : ℤ))) =
          some (s, fun i : ℤ => if -(((t + 1 : ℕ)) : ℤ) ≤ i ∧ i < 0 then w else f (i + (((t + 1 : ℕ)) : ℤ)))
        congr 2
        exact tm18_shift_right w f t
    exact key k (le_refl k)
  · intro hrow hf
    have key : ∀ t : ℕ, t ≤ k →
        run M (s, f) t = some (s, fun i : ℤ =>
          if 0 < i ∧ i ≤ (t : ℤ) then w else f (i - (t : ℤ))) := by
      intro t
      induction t with
      | zero =>
        intro _
        show some (s, f) = some (s, fun i : ℤ =>
          if 0 < i ∧ i ≤ (((0 : ℕ)) : ℤ) then w else f (i - (((0 : ℕ)) : ℤ)))
        congr 2
        funext i
        have hz : ¬ (0 < i ∧ i ≤ (0 : ℤ)) := by omega
        simp only [Nat.cast_zero, hz, if_false, sub_zero]
      | succ t ih =>
        intro ht
        have hft : f (-(t : ℤ)) = true := by
          apply hf
          · omega
          · omega
        have h0 : (if 0 < (0 : ℤ) ∧ (0 : ℤ) ≤ (t : ℤ) then w else f ((0 : ℤ) - (t : ℤ))) = true := by
          have hz : ¬ (0 < (0 : ℤ) ∧ (0 : ℤ) ≤ (t : ℤ)) := by omega
          simp only [hz, if_false]
          simpa using hft
        show (run M (s, f) t).bind (step M) = some (s, fun i : ℤ =>
          if 0 < i ∧ i ≤ (((t + 1 : ℕ)) : ℤ) then w else f (i - (((t + 1 : ℕ)) : ℤ)))
        rw [ih (by omega)]
        show step M (s, fun i : ℤ => if 0 < i ∧ i ≤ (t : ℤ) then w else f (i - (t : ℤ))) =
          some (s, fun i : ℤ =>
            if 0 < i ∧ i ≤ (((t + 1 : ℕ)) : ℤ) then w else f (i - (((t + 1 : ℕ)) : ℤ)))
        dsimp only [step]
        simp only [h0, hrow]
        show some (s, fun i : ℤ => if (i + (-1)) = 0 then w else if 0 < i + (-1) ∧ i + (-1) ≤ (t : ℤ) then w else f ((i + (-1)) - (t : ℤ))) =
          some (s, fun i : ℤ => if 0 < i ∧ i ≤ (((t + 1 : ℕ)) : ℤ) then w else f (i - (((t + 1 : ℕ)) : ℤ)))
        congr 2
        exact tm18_shift_left w f t
    exact key k (le_refl k)
