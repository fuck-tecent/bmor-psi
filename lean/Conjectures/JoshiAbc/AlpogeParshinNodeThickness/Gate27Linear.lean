import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

open Matrix
open scoped BigOperators

namespace ParshinThickness

theorem exists_jacobian_kernel_vector {k : Type} [Field k] {n : ℕ}
    (J : Matrix (Fin n) (Fin (n+1)) k) :
    ∃ v : Fin (n+1) → k, v ≠ 0 ∧ J *ᵥ v = 0 := by
  by_contra! hn
  have hi : Function.Injective J.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra h
    exact hn v h hv
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  simp at hd

theorem rank_ge_of_evaluated_minor {k : Type} [Field k] {ι σ : Type} [Fintype σ] {m : ℕ}
    (J : Matrix ι σ k) (r : Fin m → ι) (c : Fin m → σ)
    (hne : (J.submatrix r c).det ≠ 0) : m ≤ J.rank := by
  have h := Matrix.rank_submatrix_le J r c
  rwa [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin] at h

end ParshinThickness
