import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

theorem Conjectures.TriangleLogSaving.A01a : (∀ z : ℕ → ℝ,
let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
let R := fun k : ℕ => ∑ a ∈ Finset.Icc 1 (k-1), z a * z (k-a)
∀ n : ℕ, S n = ∑ k ∈ Finset.Icc 1 n, R k) := by
  intro z S R n
  unfold S R
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x.1⟩)
    (fun x => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [Sigma.forall, Finset.mem_sigma, Finset.mem_Icc]
    omega
  · simp only [Sigma.forall, Finset.mem_sigma, Finset.mem_Icc]
    omega
  · rintro ⟨a, b⟩ _
    simp
  · rintro ⟨k, a⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_Icc] at ha
    dsimp
    rw [Nat.add_sub_of_le (show a ≤ k by omega)]
  · rintro ⟨a, b⟩ _
    simp
