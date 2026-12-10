import Mathlib

theorem Conjectures.Goldbach.TmEighteenTwoStepHaltDispatchGadget :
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
      ∀ (M : Machine 18) (entry mid stop : Fin 18),
        (M entry).2 = some (false, true, mid) →
        (M mid).2 = some (true, true, stop) →
        (M stop).1 = none →
        (∀ q : ℕ, 2 ≤ q → run M (pair entry 1 q) 2 = some (output stop (q + 1))) ∧
        (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
        (∀ n : ℕ, step M (output stop n) = none) := by
  intro Config Move Row Machine step run blank pair output reaches pairRules M entry mid stop h1 h2 h3
  have key : ∀ q : ℕ, 2 ≤ q → run M (pair entry 1 q) 2 = some (output stop (q + 1)) := by
    intro q hq
    have c0 : (pair entry 1 q).2 0 = true := by
      simp only [pair]
      simp
    have e0 : (pair entry 1 q).1 = entry := rfl
    have s1 : step M (pair entry 1 q) =
        some (mid, fun i : ℤ => if i + 1 = 0 then false else (pair entry 1 q).2 (i + 1)) := by
      simp only [step, c0, e0, h1]
      simp
    have c1 : (pair entry 1 q).2 1 = true := by
      simp only [pair]
      simp
    have s2 : step M (mid, fun i : ℤ => if i + 1 = 0 then false else (pair entry 1 q).2 (i + 1)) =
        some (stop, fun i : ℤ => if i + 1 = 0 then true else
          (if (i + 1) + 1 = 0 then false else (pair entry 1 q).2 ((i + 1) + 1))) := by
      simp only [step]
      have : (if (0 : ℤ) + 1 = 0 then false else (pair entry 1 q).2 (0 + 1)) = true := by
        simpa using c1
      simp only [this, h2]
      simp
    have r : run M (pair entry 1 q) 2 = some (stop, fun i : ℤ => if i + 1 = 0 then true else
          (if (i + 1) + 1 = 0 then false else (pair entry 1 q).2 ((i + 1) + 1))) := by
      show ((some (pair entry 1 q)).bind (step M)).bind (step M) = _
      simp only [Option.bind_some]
      rw [s1]
      simp only [Option.bind_some]
      exact s2
    rw [r]
    congr 1
    refine Prod.ext rfl ?_
    funext i
    simp only [output, pair]
    by_cases hA : i + 1 = 0
    · have : i = -1 := by omega
      subst this
      simp
    · by_cases hB : (i + 1) + 1 = 0
      · have : i = -2 := by omega
        subst this
        simp
      · simp only [hA, hB, ite_false]
        have hq' : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
        rw [decide_eq_decide]
        push_cast
        omega
  refine ⟨key, fun q hq => ⟨2, by norm_num, key q hq⟩, ?_⟩
  intro n
  have c0 : (output stop n).2 0 = false := by
    simp only [output]
    simp
  have e0 : (output stop n).1 = stop := rfl
  simp only [step, c0, e0, h3]
  simp
