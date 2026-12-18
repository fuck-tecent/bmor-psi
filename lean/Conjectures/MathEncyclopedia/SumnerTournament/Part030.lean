import Conjectures.MathEncyclopedia.SumnerTournament.Part029

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph SumnerUniversalTournamentConjecture
namespace SumnerCut.Mixed

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem ofFirst {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    {T : SimpleGraph W} {B : W → W → Finset W} {D : Digraph W}
    {R : V → V → Prop} {N : ℕ} (a : First T B D R N) :
    Bad T B D.Adj R univ N :=
  ⟨a.tree,a.branches,⟨fun _ _ => a.orient.1 _ _,fun _ _ => a.orient.2 _ _⟩,
    a.tournament,a.order,by rw [card_univ,a.host],a.bound,a.ih,a.missing⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem source_suffices
    (source : ∀ {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
      (T : SimpleGraph W) (B : W → W → Finset W) (D R) (N : ℕ),
      Bad T B D R (univ : Finset V) N → ∀ o, Centroid T B o → (∀ x, ¬D x o) → False) :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = n → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G := by
  apply reduction
  intro W V _ _ _ _ T B D R N a o c
  have bad := ofFirst a
  rcases pure_centroid bad c with s|s
  · exact source T B D.Adj R N bad o c s
  · exact source T B (flip D.Adj) (flip R) N bad.rev o c s

end SumnerCut.Mixed
end
