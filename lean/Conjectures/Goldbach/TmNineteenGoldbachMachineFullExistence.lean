import Conjectures.Goldbach.TmGoldbach19Boot50
import Conjectures.Goldbach.TmGoldbach19TwoStepExit
import Conjectures.Goldbach.TmGoldbach19PrimePairStep

theorem Conjectures.Goldbach.TmNineteenGoldbachMachineFullExistence : (by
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
      ∃ (M : Machine 19) (entry stop : Fin 19),
        entry ≠ stop ∧
        reaches M (blank (0 : Fin 19)) (pair entry 2 2) ∧
        pairRules M entry ∧
        (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
        ∀ n : ℕ, step M (output stop n) = none) := by
  dsimp only
  let M : Fin 19 → Option (Bool × Bool × Fin 19) × Option (Bool × Bool × Fin 19) := ![
    (some (true, false, 10), some (true, false, 0)),
    (some (false, true, 12), some (false, false, 1)),
    (none, some (true, true, 3)),
    (some (false, true, 14), some (false, false, 4)),
    (some (true, false, 18), some (true, false, 13)),
    (some (true, true, 12), some (false, false, 5)),
    (some (true, true, 6), some (false, true, 7)),
    (some (true, true, 8), some (true, true, 7)),
    (some (false, false, 0), some (false, false, 11)),
    (some (true, false, 16), some (true, true, 2)),
    (some (true, true, 15), some (true, true, 9)),
    (some (true, false, 5), some (true, false, 11)),
    (some (false, true, 6), some (true, false, 1)),
    (some (false, false, 1), some (false, false, 13)),
    (some (false, true, 4), some (false, true, 9)),
    (some (false, true, 17), some (true, true, 15)),
    (some (false, true, 3), some (false, false, 10)),
    (some (false, false, 9), some (true, false, 4)),
    (some (true, false, 8), some (false, false, 16))]
  refine ⟨M, (14 : Fin 19), (2 : Fin 19), by decide,
    ⟨50, by decide, Conjectures.Goldbach.TmGoldbach19Boot50⟩,
    Conjectures.Goldbach.TmGoldbach19PrimePairStep,
    fun q hq => ⟨2, by decide, (Conjectures.Goldbach.TmGoldbach19TwoStepExit q hq).1⟩,
    fun n => ?_⟩
  have h0 : decide ((0 : ℤ) = -1 ∨ 1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (n : ℤ)) = false := by
    simp
  change ((if decide ((0 : ℤ) = -1 ∨ 1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (n : ℤ)) then (M 2).2 else (M 2).1)).map _ = none
  rw [h0]
  rfl
