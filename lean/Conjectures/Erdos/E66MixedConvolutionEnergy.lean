import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

theorem Conjectures.Erdos.E66MixedConvolutionEnergy : (by
  classical
  exact ∀ (G : Type) [Fintype G] [AddCommGroup G] (f g : G → ℝ),
    let conv := fun (u v : G → ℝ) (z : G) =>
      ∑ x : G, u x * v (z - x)
    (∑ z : G, (conv f g z) ^ 2) ^ 2 ≤
      (∑ z : G, (conv f f z) ^ 2) * (∑ z : G, (conv g g z) ^ 2)) := by
  classical
  intro G _ _ f g conv
  let corr := fun (u : G → ℝ) (d : G) => ∑ x : G, u x * u (x + d)
  have energy (u v : G → ℝ) :
      ∑ z : G, (conv u v z) ^ 2 = ∑ d : G, corr u d * corr v d := by
    -- Expand the square and group pairs by their difference.
    simp only [conv, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : G, ∑ d : G, u x * u (x + d) * corr v d := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        symm
        refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
        change u x * u (x + d) * corr v d =
          ∑ z : G, u x * v (z - x) * (u (x + d) * v (z - (x + d)))
        dsimp only [corr]
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight (x + d)) _ _ fun w => ?_
        change _ = u x * v (w + (x + d) - x) * (u (x + d) * v (w + (x + d) - (x + d)))
        rw [add_sub_cancel_right, show w + (x + d) - x = w + d by abel]
        ac_rfl
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => (Finset.sum_mul _ _ _).symm
  rw [energy f g, energy f f, energy g g]
  simpa only [pow_two] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (corr f) (corr g))
