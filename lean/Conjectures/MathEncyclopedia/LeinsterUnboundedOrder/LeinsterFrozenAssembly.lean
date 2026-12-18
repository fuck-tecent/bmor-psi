import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperRealization
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPaperSelectorSize
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPrimeBridge

namespace SelectionLeinster

open Filter

theorem unbounded_of_paper_selectors
    (build : ∀ n : ℕ, 1000 ≤ n → Even n → Nonempty
      (ReadySelector (paperK n) (paperB n) (paperI n) (paperT n) (blankCount n) (paperFinalW n))) :
    (by
  classical
  exact
    ¬ ∃ n : ℕ, ∀ (G : Type) [Group G] [Fintype G], (∑ H : {H : Subgroup G // H.Normal}, Nat.card H) = 2 * Fintype.card G → Fintype.card G < n) := by
  apply LeinsterPrimeInput.unbounded_of_box_packages
  apply paper_quantitative_boxes
  refine eventually_atTop.2 ⟨1000, ?_⟩
  intro n hn hEven
  obtain ⟨selector⟩ := build n hn hEven
  apply paper_from_ready n hn (paperFinalW n) selector
  intro s
  exact paper_abstractSizes_bound n hn (Sum.inr s)

end SelectionLeinster
