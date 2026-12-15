import Mathlib

/- Hilbert–Schmidt estimates for the proof of Song and Zhang, Lemma 3.13. -/
namespace SZC.Trace

open Matrix Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- The squared Hilbert–Schmidt norm. -/
def hs (X : Matrix ι ι ℝ) : ℝ := trace (Xᵀ * X)

lemma hs_sum (X : Matrix ι ι ℝ) : hs X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [hs, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact sum_comm

lemma hs_nonneg (X : Matrix ι ι ℝ) : 0 ≤ hs X := by
  rw [hs_sum]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma hs_transpose (X : Matrix ι ι ℝ) : hs Xᵀ = hs X := by
  rw [hs, transpose_transpose, trace_mul_comm]
  rfl

lemma hs_mul (X Y : Matrix ι ι ℝ) : hs (X * Y) ≤ hs X * hs Y := by
  rw [hs_sum, hs_sum, hs_sum]
  conv_rhs => rhs; rw [sum_comm]
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact sum_mul_sq_le_sq_mul_sq univ (fun l => X i l) (fun l => Y l j)

lemma trace_mul_sq (X Y : Matrix ι ι ℝ) : trace (X * Y) ^ 2 ≤ hs X * hs Y := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => X p.1 p.2) (fun p => Y p.2 p.1)
  rw [← hs_transpose Y, hs_sum, hs_sum]
  simpa only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
    using h

lemma hs_sub (X Y : Matrix ι ι ℝ) : hs (X-Y) ≤ 2 * hs X + 2 * hs Y := by
  have h := hs_nonneg (X+Y)
  simp only [hs, transpose_add, transpose_sub, sub_mul, mul_sub, add_mul, mul_add,
    trace_add, trace_sub] at h ⊢
  linarith only [h]

/-- The weighted quadratic form on the rows of a matrix. -/
def quad (T X : Matrix ι ι ℝ) : ℝ := trace (X * T * Xᵀ)

lemma quad_eq (T X : Matrix ι ι ℝ) : quad T X = trace (T * (Xᵀ * X)) := by
  rw [quad, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

lemma quad_nonneg {T : Matrix ι ι ℝ} (ht : T.PosSemidef) (X : Matrix ι ι ℝ) :
    0 ≤ quad T X := by
  simpa only [quad, conjTranspose_eq_transpose_of_trivial]
    using (ht.mul_mul_conjTranspose_same X).trace_nonneg

lemma quad_sub {T : Matrix ι ι ℝ} (ht : T.PosSemidef) (X Y : Matrix ι ι ℝ) :
    quad T (X-Y) ≤ 2 * quad T X + 2 * quad T Y := by
  have h := quad_nonneg ht (X+Y)
  simp only [quad, transpose_add, transpose_sub, sub_mul, mul_sub, add_mul, mul_add,
    trace_add, trace_sub] at h ⊢
  linarith only [h]

lemma quad_sq (T X : Matrix ι ι ℝ) : quad T X ^ 2 ≤ hs (X*T) * hs X := by
  simpa only [quad, hs_transpose] using trace_mul_sq (X*T) Xᵀ

variable [DecidableEq ι]

/-- Expansion of the form defining the preparatory matrix W. -/
lemma hs_right {T J W : Matrix ι ι ℝ} {d : ℝ}
    (ht : Tᵀ = T) (hw : Wᵀ = W) (hw2 : W * W = 1 + J + d⁻¹ • (T*T))
    (X : Matrix ι ι ℝ) :
    hs (X * W) = hs X + quad J X + d⁻¹ * hs (X * T) := by
  have form (U : Matrix ι ι ℝ) (hu : Uᵀ = U) :
      hs (X * U) = trace (X * (U*U) * Xᵀ) := by
    rw [← hs_transpose, hs, transpose_transpose, transpose_mul, hu,
      ← Matrix.mul_assoc, Matrix.mul_assoc X U U]
  rw [form W hw, form T ht, hw2, mul_add, mul_add, Matrix.mul_one,
    Matrix.mul_smul, add_mul, add_mul, smul_mul_assoc, trace_add, trace_add, trace_smul,
    smul_eq_mul, trace_mul_comm X Xᵀ]
  rfl

lemma hs_mono {T J W : Matrix ι ι ℝ} {d : ℝ}
    (hd : 0 < d) (ht : Tᵀ = T) (hj : J.PosSemidef)
    (hw : Wᵀ = W) (hw2 : W * W = 1 + J + d⁻¹ • (T*T))
    (X : Matrix ι ι ℝ) :
    hs X ≤ hs (X*W) ∧ hs (X*T) ≤ d * hs (X*W) ∧ quad J X ≤ hs (X*W) := by
  rw [hs_right ht hw hw2]
  have ha := quad_nonneg hj X
  have hb := hs_nonneg X
  have hc := mul_nonneg (inv_nonneg.mpr hd.le) (hs_nonneg (X*T))
  refine ⟨by linarith only [ha,hc], ?_, by linarith only [hb,hc]⟩
  rw [← inv_mul_le_iff₀ hd]
  linarith only [ha,hb]

lemma tensor_le {T J W : Matrix ι ι ℝ} {d : ℝ}
    (hd : 0 < d) (ht : Tᵀ = T) (hj : J.PosSemidef)
    (hw : Wᵀ = W) (hw2 : W * W = 1 + J + d⁻¹ • (T*T))
    (A : Matrix ι ι ℝ) (ha : Aᵀ = A) :
    trace (A * J * A) ≤ hs (W * A * W) := by
  have h := (hs_mono hd ht hj hw hw2 A).2.2
  rw [quad, ha, ← hs_transpose (A * W), transpose_mul, hw, ha] at h
  exact h.trans (hs_mono hd ht hj hw hw2 (W*A)).1

end
end SZC.Trace
