import Mathlib

theorem Conjectures.Goldbach.TmEighteenHaltingRowAndOriginBits :
    (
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
      ∀ (M : Machine 18) (start entry stop : Fin 18) (p q : ℕ),
        (blank start).2 0 = false ∧
        (pair entry p q).2 0 = true ∧
        (∀ n : ℕ, (output stop n).2 0 = false) ∧
        ((∀ n : ℕ, step M (output stop n) = none) ↔ (M stop).1 = none)
    ) := by
  intro Config Move Row Machine step run blank pair output reaches pairRules M start entry stop p q
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [pair]
    simp
  · intro n
    simp only [output]
    simp
  · constructor
    · intro h
      have := h 0
      simp only [step, output] at this
      simpa using this
    · intro h n
      simp only [step, output]
      simp [h]
