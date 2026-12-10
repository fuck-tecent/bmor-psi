import Mathlib

theorem Conjectures.Goldbach.TmEighteenSubmachineStateLifting :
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
      ∀ (M₁ M₂ : Machine 18) (P : Fin 18 → Prop),
        (∀ s : Fin 18, P s → M₂ s = M₁ s) →
        ∀ (c₀ d : Config 18) (t : ℕ),
          (∀ (u : ℕ) (cfg : Config 18), u < t → run M₁ c₀ u = some cfg → P cfg.1) →
          run M₁ c₀ t = some d →
          run M₂ c₀ t = some d := by
  intro Config Move Row Machine step run blank pair output reaches pairRules M₁ M₂ P hP c₀ d t
  revert d
  induction t with
  | zero =>
    intro d _ h
    exact h
  | succ t ih =>
    intro d hyp h
    have h' : (run M₁ c₀ t).bind (step M₁) = some d := h
    cases hr : run M₁ c₀ t with
    | none =>
      rw [hr] at h'
      exact absurd h' (by simp)
    | some cfg =>
      rw [hr] at h'
      have hPcfg : P cfg.1 := hyp t cfg (Nat.lt_succ_self t) hr
      have ih' := ih cfg (fun u c hu hc => hyp u c (by omega) hc) hr
      have h2 : M₂ cfg.1 = M₁ cfg.1 := hP _ hPcfg
      have hstep : step M₂ cfg = step M₁ cfg := by
        dsimp only [step]
        rw [h2]
      show (run M₂ c₀ t).bind (step M₂) = some d
      rw [ih']
      exact hstep.trans h'
