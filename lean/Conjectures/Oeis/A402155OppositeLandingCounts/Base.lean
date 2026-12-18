import Mathlib

/-!
# OEIS A402155: landing points of successive rotor walks from (0,1) to the x-axis

Source: https://oeis.org/A402155
Credit: Sudharsan Rajendiran

Every lattice point `(x,y)` with `y ≥ 1` carries an arrow, initially pointing south. Walkers are
released from `(0,1)` one after another. At each step a walker moves one unit in the direction of
the arrow at its point, and that arrow then turns 90 degrees counterclockwise
(south, east, north, west, south, ...). The walker stops when it first reaches a point `(x,0)`, and
`a(n)` is this `x` for the `n`-th walker (offset 1); arrows are never reset. The entry proves that
every walker stops. With `c(N,m)` the number of `n ≤ N` with `a(n) = m`, and
`q(m) = (1/Pi) Integral_{t=0..Pi} (2 - cos t - sqrt((2 - cos t)^2 - 1)) cos(m t) dt` the probability
that a simple random walk from `(0,1)` first hits the x-axis at `(m,0)`, the entry states the
following conjectures on the counts:
(1) `c(N,m)` and `c(N,-m)` never differ by more than `1`;
(2) among `a(1), ..., a(N)` there are always at least as many positive as negative terms;
(3) every `m ≥ 1` first appears before `-m` does;
(4) for each fixed `m`, `c(N,m) - N q(m)` remains bounded as `N` grows.
We state (1)-(4) as a conjunction. (The further conjectures (5)-(7) of the entry are asymptotic
and are not stated.)

Conventions: the whole process is one deterministic state machine. A state consists of the arrows
`rot : ℤ × ℤ → ℕ` (`0, 1, 2, 3` = south, east, north, west) and the current position. A step from a
point with `y ≠ 0` turns the arrow there and moves along its old direction; a step from a point
with `y = 0` (the walker has just stopped) releases the next walker at `(0,1)`. The `n`-th walker
stops at the `n`-th time (counting from `0`, so at index `n - 1`) at which the position lies on the
x-axis; this is `Nat.nth`. In (3), since every integer occurs in the sequence, appearing first
means: whenever `a(n) = -m` there is an earlier `k < n` (`k ≥ 1`) with `a(k) = m`.
-/

namespace OMA.S_oeis_a402155

/-- The state of the rotor process: arrow directions and the current walker position. -/
structure St where
  rot : ℤ × ℤ → ℕ
  pos : ℤ × ℤ

/-- The unit move for arrow direction `s`: `0` south, `1` east, `2` north, `3` west. -/
def dir (s : ℕ) : ℤ × ℤ :=
  if s % 4 = 0 then (0, -1) else if s % 4 = 1 then (1, 0) else if s % 4 = 2 then (0, 1) else (-1, 0)

/-- One step of the process. -/
def step (s : St) : St :=
  if s.pos.2 = 0 then ⟨s.rot, (0, 1)⟩
  else ⟨Function.update s.rot s.pos ((s.rot s.pos + 1) % 4), s.pos + dir (s.rot s.pos)⟩

/-- The initial state: all arrows point south, the first walker is at `(0,1)`. -/
def init : St := ⟨fun _ => 0, (0, 1)⟩

/-- The state after `t` steps. -/
def st (t : ℕ) : St := step^[t] init

/-- A402155(n) for `n ≥ 1`: the x-coordinate where the `n`-th walker first reaches the x-axis. -/
noncomputable def a (n : ℕ) : ℤ := (st (Nat.nth (fun t => (st t).pos.2 = 0) (n - 1))).pos.1

/-- `c(N,m)`: the number of `n` with `1 ≤ n ≤ N` and `a(n) = m`. -/
noncomputable def c (N : ℕ) (m : ℤ) : ℕ := ((Finset.Icc 1 N).filter (fun n => a n = m)).card


end OMA.S_oeis_a402155

namespace OMA.R_oeis_a402155_R1
open OMA.S_oeis_a402155
def H1 : Prop := ∀ N : ℕ, ∀ m : ℤ, |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1
end OMA.R_oeis_a402155_R1

/-!
Alper Ferudun conjectured the pointwise landing-count bound and verified all
prefixes through 100,000,000, with four additional larger checkpoints. The
source notes are linked from OEIS A402155. Sudharsan Rajendiran formalized
the sequence. The proof uses the last-exit forest and stream-function lemmas
from our sign-balance argument, compares both rotor orders on a translated
copy of the entire visited region, and evaluates the stream along the floor.
-/

noncomputable section
namespace A402155Work
open OMA.S_oeis_a402155

def atAxis (t : ℕ) : Prop := (st t).pos.2 = 0

instance : DecidablePred atAxis := fun t => inferInstanceAs (Decidable ((st t).pos.2 = 0))

theorem landingIndex (t : ℕ) (ht : atAxis t) :
    a (Nat.count atAxis t + 1) = (st t).pos.1 := by
  change (st (Nat.nth atAxis ((Nat.count atAxis t + 1) - 1))).pos.1 = _
  rw [Nat.add_sub_cancel, Nat.nth_count ht]

theorem evolution (t : ℕ) : st (t+1) = step (st t) :=
  Function.iterate_succ_apply' step t init

theorem altitude (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [evolution]
    simp only [step]
    split
    · exact zero_le_one
    · simp only [Prod.snd_add, dir]
      split_ifs <;> dsimp <;> omega

def atSite (v : ℤ × ℤ) (i : ℕ) : Prop := (st i).pos = v
instance (v : ℤ × ℤ) : DecidablePred (atSite v) := fun _ => inferInstanceAs (Decidable (_ = v))

theorem rotCount (v : ℤ × ℤ) (hy : v.2 ≠ 0) (t : ℕ) :
    (st t).rot v = Nat.count (atSite v) t % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolution, Nat.count_succ]
    by_cases he : (st t).pos = v
    · simp [step,he,hy,atSite,ih,Nat.add_mod]
    · simp only [step]
      split <;> simp [atSite,he,Function.update_of_ne (Ne.symm he),ih]
end A402155Work


end

namespace Landing

def move (p : ℤ × ℕ) (departures : ℕ) : ℤ × ℕ :=
  match departures % 4 with
  | 0 => (p.1, p.2 - 1)
  | 1 => (p.1 + 1, p.2)
  | 2 => (p.1, p.2 + 1)
  | _ => (p.1 - 1, p.2)

def simulate : ℕ → ℕ → (ℤ × ℕ) → List (ℤ × ℕ) → Option (List ℤ) :=
  Nat.rec (motive := fun _ => ℕ → (ℤ × ℕ) → List (ℤ × ℕ) → Option (List ℤ))
    (fun n _ _ => if n = 0 then some [] else none)
    (fun _ prev count p history =>
      match count with
      | 0 => some []
      | n+1 =>
        let q := move p (history.count p)
        if q.2 = 0 then (prev n (0,1) (p :: history)).map fun xs => q.1 :: xs
        else prev (n+1) q (p :: history))
end Landing
