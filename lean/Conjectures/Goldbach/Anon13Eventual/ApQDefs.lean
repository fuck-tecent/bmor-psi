import Mathlib

namespace AP.Q
open Polynomial

abbrev Env := ℕ → ℝ
abbrev MP := List (ℤ × List ℕ)
abbrev UP := List (MP × ℕ)
abbrev Clause := List (MP × ℤ)
abbrev Cond := List Clause
abbrev Path (α : Type) := List (Clause × α)
abbrev Tests := List (UP × ℤ)

noncomputable def sg (x : ℝ) : ℤ := if x = 0 then 0 else if 0 < x then 1 else -1

noncomputable def ev (e : Env) (p : MP) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map e).prod).sum

noncomputable def uv (e : Env) (p : UP) : Polynomial ℝ :=
  (p.map fun t => C (ev e t.1) * X ^ t.2).sum

def Holds (e : Env) (c : Clause) : Prop := ∀ t ∈ c, sg (ev e t.1) = t.2
def Sat (e : Env) (l : Cond) : Prop := ∃ c ∈ l, Holds e c
def Fits (e : Env) (ts : Tests) (x : ℝ) : Prop :=
  ∀ t ∈ ts, sg ((uv e t.1).eval x) = t.2

def Out {α : Type} (e : Env) (p : Path α) (a : α) : Prop :=
  ∃ c : Clause, (c, a) ∈ p ∧ Holds e c
def Exact {α : Type} (e : Env) (p : Path α) (a : α) : Prop :=
  ∀ b, Out e p b ↔ b = a

def pureP {α : Type} (a : α) : Path α := [([],a)]
def bindP {α β : Type} (p : Path α) (f : α → Path β) : Path β :=
  p.flatMap fun t => (f t.2).map fun u => (t.1 ++ u.1, u.2)
def readP (p : MP) : Path ℤ := [([(p,0)],0), ([(p,1)],1), ([(p,-1)],-1)]

def oneM : MP := [(1, [])]
def oneU : UP := [(oneM,0)]

noncomputable def infSign (p : Polynomial ℝ) (pos : Bool) : ℤ :=
  if pos then sg p.leadingCoeff else (-1) ^ p.natDegree * sg p.leadingCoeff

noncomputable def tq (p q : Polynomial ℝ) : ℤ :=
  2 * ∑ x ∈ p.roots.toFinset, sg (q.eval x)
end AP.Q
