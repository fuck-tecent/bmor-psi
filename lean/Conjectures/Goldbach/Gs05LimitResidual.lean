import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination

theorem Conjectures.Goldbach.Gs05LimitResidual : (by
  classical
  exact
    let D := fun h x y z : ℝ => y+z+(h-3)*x-x^2; let T := fun h x y z : ℝ => (y+z+(h+3)*x-x^2)/6; ∀ h x y z : ℝ, ∀ f g q : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds x) → Filter.Tendsto g Filter.atTop (nhds y) → Filter.Tendsto q Filter.atTop (nhds z) → (∀ j, f (j+1) = T h (f j) (g j) (q j)) → D h x y z = 0) := by
  intro D T h x y z f g q hf hg hq step
  have hs : Filter.Tendsto (fun j => f (j + 1)) Filter.atTop (nhds x) :=
    hf.comp (Filter.tendsto_add_atTop_nat 1)
  have ht : Filter.Tendsto (fun j => f (j + 1)) Filter.atTop (nhds (T h x y z)) := by
    simp only [step, T, div_eq_mul_inv]
    exact (((hg.add hq).add (hf.const_mul (h + 3))).sub (hf.pow 2)).mul_const _
  have he := tendsto_nhds_unique hs ht
  dsimp [T] at he
  dsimp [D]
  linear_combination -6 * he
