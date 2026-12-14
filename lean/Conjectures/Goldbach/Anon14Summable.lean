import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Module

theorem Conjectures.Goldbach.Anon14Summable : (by
  classical
  exact
    let E := fun (B : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 6 → ℤ) =>
      ((∑ i, (B.mulVec (fun j => (z j : ℝ)) i)^2)^4)⁻¹
    ∀ B : Matrix (Fin 6) (Fin 6) ℝ, |B.det| = 1 → Summable (E B)) := by
  classical
  intro E B hB
  have hdet : B.det ≠ 0 := by
    intro h
    rw [h,abs_zero] at hB
    exact zero_ne_one hB
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  let e : (Fin 6 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    (B.toLinearEquiv' hu.invertible).trans (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm
  let b := (Pi.basisFun ℝ (Fin 6)).map e
  let L := Submodule.span ℤ (Set.range b)
  let f (z : Fin 6 → ℤ) : L := ⟨e (fun i => (z i : ℝ)), by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    refine ⟨z i, ?_⟩
    simp [b, Basis.map_repr]⟩
  have hf : Function.Injective f := by
    intro x y heq
    have he : e (fun i => (x i : ℝ)) = e (fun i => (y i : ℝ)) := congrArg Subtype.val heq
    funext i
    exact Int.cast_injective (congrFun (e.injective he) i)
  have hr : finrank ℤ L < 8 := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace, Fintype.card_fin]
    decide
  refine ((ZLattice.summable_norm_pow_inv L 8 hr).comp_injective hf).congr ?_
  intro z
  change ‖e (fun i => (z i : ℝ))‖⁻¹ ^ 8 = E B z
  rw [inv_pow, show (8:ℕ) = 2*4 by decide, pow_mul, EuclideanSpace.real_norm_sq_eq]
  rfl
