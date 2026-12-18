import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum

/- 独立实现的单位传播证书核验。证明检查成功蕴含不可满足；未调用外部结果作为公理。 -/

namespace Independent180.Rup

abbrev Clause := List ℕ
abbrev Formula := Array Clause

structure Step where
  clause : Clause
  hints : List ℕ

def flip (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

def value (v : ℕ → Bool) (l : ℕ) : Bool :=
  if l % 2 = 0 then v (l / 2) else !(v (l / 2))

theorem value_flip (v : ℕ → Bool) (l : ℕ) : value v (flip l) = !(value v l) := by
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [value, flip, h, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [value, flip, h, h1, h2]

def ValidClause (v : ℕ → Bool) (c : Clause) : Prop := c.any (value v) = true
def Valid (v : ℕ → Bool) (f : Formula) : Prop := ∀ i (hi : i < f.size), ValidClause v f[i]
def FalseContext (v : ℕ → Bool) (a : Clause) : Prop := ∀ l ∈ a, value v l = false

def unknown (a c : Clause) : Clause := c.filter (fun l => !(a.contains l))

theorem filtered_valid (v : ℕ → Bool) (a c : Clause)
    (hf : FalseContext v a) (hc : ValidClause v c) : ValidClause v (unknown a c) := by
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp hc
  have hn : l ∉ a := by
    intro h
    have hfalse := hf l h
    rw [hfalse] at hv
    cases hv
  apply List.any_eq_true.mpr
  refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hv⟩
  simpa using hn

def run (f : Formula) (a : Clause) : List ℕ → Bool
  | [] => false
  | i :: rest =>
    if hi : i < f.size then
      match unknown a f[i] with
      | [] => true
      | [l] => run f (flip l :: a) rest
      | _ => false
    else false

theorem run_sound (v : ℕ → Bool) (f : Formula) (hf : Valid v f)
    (hints : List ℕ) (a : Clause) (ha : FalseContext v a)
    (hr : run f a hints = true) : False := by
  induction hints generalizing a with
  | nil => simp [run] at hr
  | cons i rest ih =>
    by_cases hi : i < f.size
    · simp only [run, dite_eq_left hi] at hr
      have hu := filtered_valid v a f[i] ha (hf i hi)
      cases he : unknown a f[i] with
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
    · simp [run, hi] at hr

theorem run_valid (v : ℕ → Bool) (f : Formula) (hf : Valid v f)
    (c : Clause) (hints : List ℕ) (hr : run f c hints = true) : ValidClause v c := by
  by_contra hn
  have hfalse : c.any (value v) = false := by
    cases h : c.any (value v)
    · rfl
    · exact (hn h).elim
  apply run_sound v f hf hints c ?_ hr
  intro l hl
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hfalse l hl)

theorem valid_push (v : ℕ → Bool) (f : Formula) (c : Clause)
    (hf : Valid v f) (hc : ValidClause v c) : Valid v (f.push c) := by
  intro i hi
  by_cases h : i < f.size
  · simpa only [Array.getElem_push, h, dite_eq_left] using hf i h
  · have he : i = f.size := by simp only [Array.size_push] at hi; omega
    subst i
    simpa using hc

def extend (f : Formula) : List Step → Formula
  | [] => f
  | s :: rest => extend (f.push s.clause) rest

def verify (f : Formula) : List Step → Bool
  | [] => true
  | s :: rest => run f s.clause s.hints && verify (f.push s.clause) rest

theorem verify_sound (v : ℕ → Bool) (f : Formula) (steps : List Step)
    (hf : Valid v f) (hc : verify f steps = true) : Valid v (extend f steps) := by
  induction steps generalizing f with
  | nil => exact hf
  | cons s rest ih =>
    have hs : run f s.clause s.hints = true ∧ verify (f.push s.clause) rest = true := by
      simpa only [verify, Bool.and_eq_true] using hc
    exact ih (f.push s.clause) (valid_push v f s.clause hf
      (run_valid v f hf s.clause s.hints hs.1)) hs.2

def check (f : Formula) : List Step → Bool
  | [] => false
  | s :: rest =>
    if run f s.clause s.hints = true then
      match s.clause with
      | [] => true
      | _ :: _ => check (f.push s.clause) rest
    else false

theorem check_sound (v : ℕ → Bool) (f : Formula) (steps : List Step)
    (hf : Valid v f) (hc : check f steps = true) : False := by
  induction steps generalizing f with
  | nil => simp [check] at hc
  | cons s rest ih =>
    by_cases hr : run f s.clause s.hints = true
    · have hs := run_valid v f hf s.clause s.hints hr
      cases he : s.clause with
      | nil => simp [he, ValidClause] at hs
      | cons l tail =>
        apply ih (f.push s.clause) (valid_push v f s.clause hf hs)
        have hrun : run f (l :: tail) s.hints = true := by simpa [he] using hr
        simpa [check, he, hrun] using hc
    · simp [check, hr] at hc

end Independent180.Rup
