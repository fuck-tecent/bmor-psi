import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFrozenAssembly
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterReadyConstruction

set_option maxHeartbeats 800000 in
theorem Conjectures.MathEncyclopedia.LeinsterUnboundedOrder : (by
  classical
  exact
    ¬ ∃ n : ℕ, ∀ (G : Type) [Group G] [Fintype G], (∑ H : {H : Subgroup G // H.Normal}, Nat.card H) = 2 * Fintype.card G → Fintype.card G < n) := by
  apply SelectionLeinster.unbounded_of_paper_selectors
  intro n hn _
  exact ⟨SelectionLeinster.paperReadySelector n hn⟩
