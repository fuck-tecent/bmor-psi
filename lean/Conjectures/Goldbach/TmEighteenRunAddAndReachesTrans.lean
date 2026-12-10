import Mathlib

theorem Conjectures.Goldbach.TmEighteenRunAddAndReachesTrans :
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
      ∀ (M : Machine 18),
        (∀ (c : Config 18) (s t : ℕ),
          run M c (s + t) = (run M c s).bind (fun d => run M d t)) ∧
        (∀ (c d : Config 18), step M c = some d → reaches M c d) ∧
        (∀ (c d e : Config 18), reaches M c d → reaches M d e → reaches M c e) := by
  intro Config Move Row Machine step run blank pair output reaches pairRules M
  have hadd : ∀ (c : Config 18) (s t : ℕ),
      run M c (s + t) = (run M c s).bind (fun d => run M d t) := by
    intro c s t
    induction t with
    | zero =>
      show run M c s = (run M c s).bind (fun d => run M d 0)
      cases run M c s <;> rfl
    | succ t ih =>
      show (run M c (s + t)).bind (step M) =
        (run M c s).bind (fun d => (run M d t).bind (step M))
      rw [ih]
      exact Option.bind_assoc _ _ _
  refine ⟨hadd, ?_, ?_⟩
  · intro c e h
    exact ⟨1, by omega, by
      show (some c).bind (step M) = some e
      exact h⟩
  · intro c e f h1 h2
    obtain ⟨s, hs, h1'⟩ := h1
    obtain ⟨t, ht, h2'⟩ := h2
    refine ⟨s + t, by omega, ?_⟩
    rw [hadd c s t, h1']
    exact h2'
