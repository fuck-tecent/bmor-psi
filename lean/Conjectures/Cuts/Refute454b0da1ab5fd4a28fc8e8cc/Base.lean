import Mathlib

open Finset Filter
open scoped BigOperators Classical
namespace TFI
noncomputable section

def P (K q : ℕ) := (Icc 1 (K^80)).filter (fun x => x.Prime ∧ Odd x ∧ x ≠ q)

def wt (K x : ℕ) : ℝ := Real.exp (-(x : ℝ) / (K : ℝ)^78)

def F {J : ℕ} [NeZero J] (K q : ℕ) (α : ZMod J) : ℂ :=
  ∑ x ∈ P K q, (wt K x : ℂ) * ZMod.stdAddChar (α * ((x : ℕ) : ZMod J))

def Fa {J q : ℕ} [NeZero J] (K : ℕ) (α : ZMod J) (a : ZMod q) : ℂ :=
  ∑ x ∈ P K q with ((x : ℕ) : ZMod q) = a, (wt K x : ℂ) * ZMod.stdAddChar (α * ((x : ℕ) : ZMod J))

def V {q : ℕ} [Fact q.Prime] (v h : ZMod q → ℂ) : ℝ :=
  ∑ a : ZMod q, ∑ b : ZMod q,
    if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then ‖v a * v b - h (a+b)‖^2 else 0

def S (N : ℕ) := (Icc 1 (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
def M (N : ℕ) : ℝ := (S N).card
def Adm (N q : ℕ) := (range q).filter fun a => a ≠ 0 ∧ a ≠ N % q
def mu (N q : ℕ) : ℝ := M N / (Adm N q).card
def H (N : ℕ) : ℝ := (N : ℝ) * Real.log (N : ℝ) ^ 2

def Expected (N q : ℕ) : Prop :=
  let U := fun x : ℕ => x*(N-x) % q
  ∀ h : ℕ, 0 < h → h < q →
    let T := (S N ×ˢ S N).filter fun v => U v.1 = (U v.2+h) % q
    let D := (Adm N q ×ˢ Adm N q).filter fun v => U v.1 = (U v.2+h) % q
    |(T.card : ℝ)-M N^2*D.card/((Adm N q).card : ℝ)^2| ≤ H N

def counts {q : ℕ} (K N : ℕ) (a b : ZMod q) : ℝ :=
  (((P K q ×ˢ P K q).filter fun v =>
    v.1 + v.2 = N ∧ (v.1 : ZMod q) = a ∧ (v.2 : ZMod q) = b).card : ℝ)

def row {q : ℕ} [Fact q.Prime] (K N : ℕ) (m : ℝ) : ℝ :=
  ∑ a : ZMod q, ∑ b : ZMod q,
    if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ (N : ZMod q) = a+b then
      (counts K N a b - m)^2 else 0

end
end TFI
