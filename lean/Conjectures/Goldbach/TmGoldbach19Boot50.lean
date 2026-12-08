import Mathlib

namespace Conjectures.Goldbach.TmGoldbach19Boot50_aux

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

private def run {α : Type} (next : α → Option α) (start : α) (n : ℕ) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some start) (fun _ prev => prev.bind next) n

-- Store the head and the finite set of written ones in absolute tape coordinates.
private structure TapeState (k : ℕ) where
  state : Fin k
  head : ℤ
  ones : Finset ℤ
  deriving DecidableEq

private def view {k : ℕ} (s : TapeState k) : Config k :=
  (s.state, fun i => decide (s.head + i ∈ s.ones))

private def writeState {k : ℕ} (s : TapeState k) : Move k → TapeState k
  | (bit, right, q) =>
      ⟨q, s.head + shift right, if bit then insert s.head s.ones else s.ones.erase s.head⟩

private def finiteStep {k : ℕ} (m : Machine k) (s : TapeState k) : Option (TapeState k) :=
  (action m s.state (decide (s.head ∈ s.ones))).map (writeState s)

private theorem write_view {k : ℕ} (s : TapeState k) (a : Move k) :
    view (writeState s a) = writeTape (view s).2 a := by
  rcases a with ⟨bit,right,q⟩
  apply Prod.ext
  · rfl
  · funext i
    change decide (s.head + shift right + i ∈ (if bit then insert s.head s.ones else s.ones.erase s.head)) =
      (if i + shift right = 0 then bit else decide (s.head + (i + shift right) ∈ s.ones))
    rw [show s.head + shift right + i = s.head + (i + shift right) by abel]
    by_cases h : i + shift right = 0
    · cases bit <;> simp [h]
    · have hn : s.head + (i + shift right) ≠ s.head := by omega
      cases bit <;> simp [h, hn]

private theorem step_view {k : ℕ} (m : Machine k) (s : TapeState k) :
    (finiteStep m s).map view = step m (view s) := by
  have hr : (view s).2 0 = decide (s.head ∈ s.ones) := by simp [view]
  unfold finiteStep step
  rw [hr]
  change ((action m s.state (decide (s.head ∈ s.ones))).map (writeState s)).map view =
    (action m s.state (decide (s.head ∈ s.ones))).map (writeTape (view s).2)
  cases h : action m s.state (decide (s.head ∈ s.ones)) with
  | none => rfl
  | some a => exact congrArg some (write_view s a)

private theorem run_view {k : ℕ} (m : Machine k) (s : TapeState k) (n : ℕ) :
    (run (finiteStep m) s n).map view = run (step m) (view s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((run (finiteStep m) s n).bind (finiteStep m)).map view =
      (run (step m) (view s) n).bind (step m)
    rw [← ih]
    cases h : run (finiteStep m) s n with
    | none => rfl
    | some t => exact step_view m t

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

private def start : TapeState 19 := ⟨0, 0, ∅⟩
private def finalState : TapeState 19 := ⟨14, -2, {-2, -1, 0, 2, 3, 4}⟩

private theorem trace : run (finiteStep machine) start 50 = some finalState := by
  decide +kernel

private theorem view_start : view start = ((0 : Fin 19), fun _ : ℤ => false) := by
  apply Prod.ext
  · rfl
  · funext i
    simp [view, start]

private theorem view_final : view finalState = ((14 : Fin 19), fun i : ℤ =>
    decide ((0 ≤ i ∧ i ≤ 2) ∨ (4 ≤ i ∧ i ≤ 6))) := by
  apply Prod.ext
  · rfl
  · funext i
    change decide ((-2 : ℤ) + i ∈ ({-2, -1, 0, 2, 3, 4} : Finset ℤ)) =
      decide ((0 ≤ i ∧ i ≤ 2) ∨ (4 ≤ i ∧ i ≤ 6))
    apply decide_eq_decide.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end Conjectures.Goldbach.TmGoldbach19Boot50_aux

open Conjectures.Goldbach.TmGoldbach19Boot50_aux in
theorem Conjectures.Goldbach.TmGoldbach19Boot50 : (let Config := fun k : ℕ => Fin k × (ℤ → Bool)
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
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
run M (blank (0 : Fin 19)) 50 = some (pair (14 : Fin 19) 2 2)) := by
  change run (step machine) ((0 : Fin 19), fun _ : ℤ => false) 50 =
    some ((14 : Fin 19), fun i : ℤ => decide ((0 ≤ i ∧ i ≤ 2) ∨ (4 ≤ i ∧ i ≤ 6)))
  calc
    _ = (run (finiteStep machine) start 50).map view := by
      simpa only [view_start] using (run_view machine start 50).symm
    _ = some (view finalState) := by simp only [trace, Option.map_some]
    _ = _ := congrArg some view_final
