import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert

namespace Digraph
variable {V W : Type*}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
instance (D : Digraph V) (D' : Digraph W) : CoeFun (Digraph.Hom D D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩
end Digraph
namespace SumnerUniversalTournamentConjecture
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : Digraph.Hom D D', Function.Injective f
end SumnerUniversalTournamentConjecture
