import Conjectures.EmberEdisonNumberTheory.OaiVojtaAlgebraicHermiteTransport.Unbounded_LinearForms_AlgebraicTransport_Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost

open Matrix NumberField

variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}

theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)

theorem one [DecidableEq κ] : RowCost K (1 : Matrix κ κ (𝓞 K)) 0 := by
  intro v i
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq]
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj)]
    simp
  · simp

theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost K R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost K (R.submatrix f g) h := by
  intro v t
  exact le_trans (g.sum_comp (fun j => v (R (f t) j))).le (hR v (f t))

theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ (𝓞 K)}
    (hQ : ∀ t, RowCost K (Q t) h) : RowCost K (blockDiagonal Q) h := by
  rintro v ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t v i

theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      change v (algebraMap (𝓞 K) K ((R * S) i t)) ≤ _
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul]
      change v.1 (∑ j, (R i j : K) * (S j t : K)) ≤
        ∑ j, v.1 (R i j : K) * v.1 (S j t : K)
      calc
        _ ≤ ∑ j, v.1 ((R i j : K) * (S j t : K)) :=
          v.1.sum_le Finset.univ (fun j : κ => (R i j : K) * (S j t : K))
        _ = _ := Finset.sum_congr rfl (fun j _ => map_mul v.1 _ _)
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
