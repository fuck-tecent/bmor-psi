import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Rup

namespace Independent180.Rup

inductive Table where
  | leaf (clause : Clause)
  | node (split : ℕ) (left right : Table)

def Table.get : Table → ℕ → Clause
  | .leaf c, _ => c
  | .node n l r, i => if i < n then l.get i else r.get (i-n)

abbrev Database := ℕ → Clause

def Before (v : ℕ → Bool) (f : Database) (n : ℕ) : Prop :=
  ∀ i < n, ValidClause v (f i)

def propagate (f : Database) (n : ℕ) (a : Clause) : List ℕ → Bool
  | [] => false
  | i :: rest =>
    if i < n then
      match unknown a (f i) with
      | [] => true
      | [l] => propagate f n (flip l :: a) rest
      | _ => false
    else false

theorem propagate_sound (v : ℕ → Bool) (f : Database) (n : ℕ) (hf : Before v f n)
    (hints : List ℕ) (a : Clause) (ha : FalseContext v a)
    (hr : propagate f n a hints = true) : False := by
  induction hints generalizing a with
  | nil => simp [propagate] at hr
  | cons i rest ih =>
    by_cases hi : i < n
    · simp only [propagate, if_pos hi] at hr
      have hu := filtered_valid v a (f i) ha (hf i hi)
      cases he : unknown a (f i) with
      | nil => simp [he, ValidClause] at hu
      | cons l tail =>
        cases tail with
        | nil =>
          have hl : value v l = true := by simpa [he, ValidClause] using hu
          apply ih (flip l :: a) ?_ (by simpa [he] using hr)
          intro k hk
          rcases List.mem_cons.mp hk with h | h
          · subst k
            rw [value_flip, hl]
            rfl
          · exact ha k h
        | cons k tail => simp [he] at hr
    · simp [propagate, hi] at hr

theorem propagate_valid (v : ℕ → Bool) (f : Database) (n : ℕ) (hf : Before v f n)
    (c : Clause) (hints : List ℕ) (hr : propagate f n c hints = true) : ValidClause v c := by
  by_contra hn
  have hfalse : c.any (value v) = false := by
    cases h : c.any (value v)
    · rfl
    · exact (hn h).elim
  apply propagate_sound v f n hf hints c ?_ hr
  intro l hl
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hfalse l hl)

def replay (f : Database) (n : ℕ) : List (List ℕ) → Bool
  | [] => true
  | h :: rest => propagate f n (f n) h && replay f (n+1) rest

theorem replay_sound (v : ℕ → Bool) (f : Database) (n : ℕ) (hs : List (List ℕ))
    (hf : Before v f n) (hr : replay f n hs = true) : Before v f (n+hs.length) := by
  induction hs generalizing n with
  | nil => simpa using hf
  | cons h rest ih =>
    have hr' : propagate f n (f n) h = true ∧ replay f (n+1) rest = true := by
      simpa only [replay, Bool.and_eq_true] using hr
    have hn := propagate_valid v f n hf (f n) h hr'.1
    have hf' : Before v f (n+1) := by
      intro i hi
      by_cases h : i < n
      · exact hf i h
      · have he : i = n := by omega
        simpa [he] using hn
    have ih' := ih (n+1) hf' hr'.2
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih'

end Independent180.Rup
