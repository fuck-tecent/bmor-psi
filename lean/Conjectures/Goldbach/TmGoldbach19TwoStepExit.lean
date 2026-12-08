import Mathlib

-- The 19-state table is Teruhashisama's machine in Google DeepMind's Cryptids,
-- revision e525a72eafd243c034206e4a1ac2220f63661518 (with Gemini-neon assistance).
namespace Conjectures.Goldbach.TmGoldbach19TwoStepExit_aux

private abbrev Move (k : ℕ) := Bool × Bool × Fin k
private abbrev Machine (k : ℕ) := Fin k → Option (Move k) × Option (Move k)
private abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)

private def shift (right : Bool) : ℤ := if right then 1 else -1

private def action {k : ℕ} (m : Machine k) (q : Fin k) (b : Bool) : Option (Move k) :=
  let row := m q
  if b then row.2 else row.1

private def writeTape {k : ℕ} (tape : ℤ → Bool) : Move k → Config k
  | (bit, right, q) => (q, fun i =>
      let j := i + shift right
      if j = 0 then bit else tape j)

private def step {k : ℕ} (m : Machine k) (c : Config k) : Option (Config k) :=
  (action m c.1 (c.2 0)).map (writeTape c.2)

private def machine : Machine 19 := ![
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

private def pairTape (p q : ℕ) (i : ℤ) : Bool :=
  decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ ((p : ℤ)+2 ≤ i ∧ i ≤ (p : ℤ)+(q : ℤ)+2))

private def outputTape (n : ℕ) (i : ℤ) : Bool :=
  decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ)))

private def moveRight (bit : Bool) (t : ℤ → Bool) (i : ℤ) : Bool :=
  if i+1 = 0 then bit else t (i+1)

private theorem first (q : ℕ) : step machine (14, pairTape 1 q) =
    some (9, moveRight false (pairTape 1 q)) := by
  have h : pairTape 1 q 0 = true := by norm_num [pairTape]
  change (action machine 14 (pairTape 1 q 0)).map (writeTape (pairTape 1 q)) = _
  rw [h] <;> rfl

private theorem second (q : ℕ) : step machine (9, moveRight false (pairTape 1 q)) =
    some (2, moveRight true (moveRight false (pairTape 1 q))) := by
  have h : moveRight false (pairTape 1 q) 0 = true := by norm_num [moveRight, pairTape]
  change (action machine 9 (moveRight false (pairTape 1 q) 0)).map (writeTape _) = _
  rw [h] <;> rfl

private theorem tape_after_two (q : ℕ) :
    moveRight true (moveRight false (pairTape 1 q)) = outputTape (q+1) := by
  funext i
  by_cases h₁ : i+1 = 0
  · have hi : i = -1 := by omega
    subst i
    norm_num [moveRight, outputTape]
  · by_cases h₂ : i+1+1 = 0
    · have hi : i = -2 := by omega
      subst i
      norm_num [moveRight, outputTape]
    · simp only [moveRight, h₁, h₂, if_false, pairTape, outputTape]
      apply decide_eq_decide.mpr
      push_cast
      omega

private theorem terminal (n : ℕ) : step machine (2, outputTape n) = none := by
  have h : outputTape n 0 = false := by norm_num [outputTape]
  change (action machine 2 (outputTape n 0)).map (writeTape (outputTape n)) = none
  rw [h] <;> rfl

end Conjectures.Goldbach.TmGoldbach19TwoStepExit_aux

open Conjectures.Goldbach.TmGoldbach19TwoStepExit_aux in
theorem Conjectures.Goldbach.TmGoldbach19TwoStepExit : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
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
let M : Machine 19 := ![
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
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
∀ q : ℕ, 2 ≤ q → run M (pair (14 : Fin 19) 1 q) 2 = some (output (2 : Fin 19) (q + 1)) ∧
  step M (output (2 : Fin 19) (q + 1)) = none) := by
  change ∀ q : ℕ, 2 ≤ q → (step machine (14, pairTape 1 q)).bind (step machine) =
    some (2, outputTape (q+1)) ∧ step machine (2, outputTape (q+1)) = none
  intro q _
  refine ⟨?_, terminal _⟩
  calc
    _ = step machine (9, moveRight false (pairTape 1 q)) := by rw [first] <;> rfl
    _ = some (2, moveRight true (moveRight false (pairTape 1 q))) := second q
    _ = _ := congrArg (fun t => some ((2 : Fin 19), t)) (tape_after_two q)
