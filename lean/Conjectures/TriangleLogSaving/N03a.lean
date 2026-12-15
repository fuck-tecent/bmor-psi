import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.N03a : (∀ (f g : ℕ → ℝ) (n : ℕ),
 let T := fun z : ℕ → ℝ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
 T (fun k => f k + g k) - T f =
   2 * (∑ a ∈ Finset.Icc 1 n, g a * (∑ j ∈ Finset.Icc 1 (n-a), f j)) + T g) := by
  intro f g n T
  have swap : (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), f a * g b) =
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), g a * f b := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun x => ⟨x.2, x.1⟩)
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => mul_comm _ _) <;>
      simp only [Sigma.forall, Finset.mem_sigma, Finset.mem_Icc] <;> omega
  have dist (a : ℕ) : g a * (∑ j ∈ Finset.Icc 1 (n-a), f j) =
      ∑ j ∈ Finset.Icc 1 (n-a), g a * f j := Finset.mul_sum _ _ _
  unfold T
  simp only [add_mul, mul_add, Finset.sum_add_distrib, dist, swap]
  ring
