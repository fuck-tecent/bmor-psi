import Conjectures.LogRank.SzProduct.GramBasic

/-!
Finite Schur-complement version of the interpolation estimate on page 28
of Song and Zhang. It uses the matrix of squared interpolation norms
directly, without a choice of ambient feature space.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type*} [Fintype d]

lemma trace_mono_mul {A B C : Matrix d d ℝ} (h : A ≤ B) (hc : C.PosSemidef) :
    Matrix.trace (A * C) ≤ Matrix.trace (B * C) := by
  have hh := (Matrix.le_iff.mp h).hadamard hc.transpose
  have hn := hh.dotProduct_mulVec_nonneg (1 : d → ℝ)
  rw [← sub_nonneg, ← Matrix.trace_sub, ← Matrix.sub_mul]
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, star_one, one_mul, mul_one,
    Matrix.sum_hadamard_eq, Matrix.transpose_transpose] using hn

lemma anchor_center {C : Matrix d d ℝ} {S : Matrix ι d ℝ} {x : ι}
    (hx : C *ᵥ S x = 0) : C * (center S x)ᵀ = -(C * Sᵀ) := by
  ext i j
  have hh : ∑ k, C i k * S x k = 0 := congrFun hx i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, center, Matrix.of_apply, mul_sub,
    sum_sub_distrib, hh, zero_sub, Matrix.neg_apply]

lemma anchor_cov {C : Matrix d d ℝ} {S : Matrix ι d ℝ} {x : ι}
    (hc : C.PosSemidef) (hx : C *ᵥ S x = 0) :
    S * C * Sᵀ = (4:ℝ) • (diff S x * C * (diff S x)ᵀ) := by
  have hs : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hc.isHermitian.eq
  have h₁ := anchor_center hx
  have h₂ := congrArg Matrix.transpose h₁
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, hs] at h₂
  have he : center S x * C * (center S x)ᵀ = S * C * Sᵀ := by
    rw [h₂, Matrix.neg_mul, Matrix.mul_assoc, h₁, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  unfold diff
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, he,
    smul_smul, smul_smul]
  norm_num

variable [Fintype ι] [DecidableEq ι] [DecidableEq d]

/-- Taking the opposite Schur complement reverses the Gram comparison. -/
lemma inverse_comparison {F : Matrix d d ℝ} {G : Matrix ι ι ℝ} {A : Matrix ι d ℝ}
    (hf : F.PosDef) (hg : G.PosDef) (h : A * F * Aᵀ ≤ G) :
    Aᵀ * G⁻¹ * A ≤ F⁻¹ := by
  let _ := hf.isUnit.invertible
  let _ := hg.isUnit.invertible
  let _ := hf.inv.isUnit.invertible
  have hb : (Matrix.fromBlocks G A Aᴴ F⁻¹).PosSemidef := by
    rw [Matrix.PosDef.fromBlocks₂₂ G A hf.inv, Matrix.inv_inv_of_invertible,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.le_iff.mp h
  rw [Matrix.le_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial A]
  exact (Matrix.PosDef.fromBlocks₁₁ A F⁻¹ hg).mp hb

lemma inverse_trace {F C : Matrix d d ℝ} {G : Matrix ι ι ℝ} {A : Matrix ι d ℝ}
    (hf : F.PosDef) (hg : G.PosDef) (hc : C.PosSemidef) (h : A * F * Aᵀ ≤ G) :
    Matrix.trace (G⁻¹ * (A * C * Aᵀ)) ≤ Matrix.trace (F⁻¹ * C) := by
  refine le_trans ?_ (trace_mono_mul (inverse_comparison hf hg h) hc)
  rw [← Matrix.mul_assoc G⁻¹, Matrix.trace_mul_comm _ Aᵀ]
  simp only [Matrix.mul_assoc, le_refl]

/-- Inverse-Gram form of the squared Hilbert-Schmidt error in Lemma 3.13.
The role of the diagonal matrix is solely to be symmetric. -/
lemma interpolation_trace {F C : Matrix d d ℝ} {D G : Matrix ι ι ℝ}
    {S : Matrix ι d ℝ} {x : ι}
    (hf : F.PosDef) (hg : G.PosDef) (hc : C.PosSemidef) (hx : C *ᵥ S x = 0)
    (hd : Dᵀ = D) (h : (D * diff S x) * F * (D * diff S x)ᵀ ≤ G) :
    Matrix.trace (G⁻¹ * D * S * C * Sᵀ * D) ≤ 4 * Matrix.trace (F⁻¹ * C) := by
  have he : G⁻¹ * D * S * C * Sᵀ * D =
      (4:ℝ) • (G⁻¹ * ((D * diff S x) * C * (D * diff S x)ᵀ)) := by
    calc
      _ = G⁻¹ * D * (S * C * Sᵀ) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [anchor_cov hc hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, hd]
        simp only [Matrix.mul_assoc]
  rw [he, Matrix.trace_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (inverse_trace hf hg hc h) (by norm_num)

end
end SZC.Gram
