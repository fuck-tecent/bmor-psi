import Mathlib

/- 来源：open-math-agents 及其贡献者；Apache-2.0。变更：拆分模块、公开内部引理名。 -/

namespace SimpleGraph

def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected

def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

noncomputable def circumference {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ := sSup G.cycleLengths

end SimpleGraph

namespace OMA.BondyContext
def offWalk {V : Type*} {a b : V} {G : SimpleGraph V} (w : G.Walk a b) : Set V :=
  {v | v ∉ w.support}
end OMA.BondyContext

namespace OMA
open SimpleGraph OMA.BondyContext
def BondyTarget : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], IsKConnected G k →
    ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree →
    ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ k

def BondyCase1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj], IsKConnected G 1 →
    ((Fintype.card V : ℝ)) / 2 ≤ G.minDegree →
    ∀ {a : V} (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ 1

def BondyCase2 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj], IsKConnected G 2 →
    ((Fintype.card V : ℝ) + 2) / 3 ≤ G.minDegree →
    ∀ {a : V} (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ 2

def BondyCase3 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj], IsKConnected G 3 →
    ((Fintype.card V : ℝ) + 6) / 4 ≤ G.minDegree →
    ∀ {a : V} (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      P.support.length + 1 ≤ 3

end OMA
