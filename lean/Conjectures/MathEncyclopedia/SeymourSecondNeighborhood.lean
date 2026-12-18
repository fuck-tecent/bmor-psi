import Conjectures.MathEncyclopedia.SeymourSecondNeighborhood.Main

-- Adapted from OpenAI math repository (Apache-2.0):
-- lean/OAI/Combinatorics/SecondNeighborhood, Main.exists_goodVertex.

theorem Conjectures.MathEncyclopedia.SeymourSecondNeighborhood : (
by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop),
     (∀ v, ¬ A v v) → (∀ u v, A u v → ¬ A v u) → ∃ v : V, (Finset.univ.filter (A v)).card ≤
     (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)).card
) := by
  intro V _ _ _ A hloop hasymm
  have h := OAI.SeymourSecondNeighborhood.exists_goodVertex A
    (⟨hloop, fun {u v} huv => hasymm u v huv⟩ : OAI.SeymourSecondNeighborhood.IsOriented A)
  simpa only [OAI.SeymourSecondNeighborhood.GoodVertex,
    OAI.SeymourSecondNeighborhood.firstNeighbors,
    OAI.SeymourSecondNeighborhood.secondNeighbors] using h
