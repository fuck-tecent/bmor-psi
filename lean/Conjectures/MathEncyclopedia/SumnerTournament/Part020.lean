import Conjectures.MathEncyclopedia.SumnerTournament.Part019

section
open SimpleGraph Digraph

namespace SumnerUniversalTournamentConjecture

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Target : Prop :=
    ∀ (n : ℕ), 2 ≤ n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = n → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G
end SumnerUniversalTournamentConjecture
end
