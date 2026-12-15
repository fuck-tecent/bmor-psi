import Conjectures.LogRank.SzProduct.GramInv
import Conjectures.LogRank.SzProduct.GramPD

/-!
Song and Zhang, Definition 3.8, Lemma 3.9 (a), (d), and the interpolation
error in Lemma 3.13. The coordinates in the Gaussian basis have inner
product matrix G. Thus Jᵀ G J is the matrix of squared interpolation norms.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]

omit [Fintype ι] [DecidableEq ι] in
lemma points_injective {S : Matrix ι d ℝ} {W : Matrix d d ℝ}
    (hs : Function.Injective S) (hw : W.PosDef) : Function.Injective (points S W) := by
  intro i j h
  apply hs
  apply hw.mulVec_injective
  funext k
  have he := congrFun h k
  simp only [points, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply] at he
  rw [show (W *ᵥ S i) k = ∑ l, S i l * W k l from
    sum_congr rfl fun _ _ => mul_comm _ _,
    show (W *ᵥ S j) k = ∑ l, S j l * W k l from
    sum_congr rfl fun _ _ => mul_comm _ _]
  exact mul_left_cancel₀ (show (1/2:ℝ) ≠ 0 by norm_num) he

def J (t : ℝ) (Z S : Matrix ι d ℝ) (x : ι) : Matrix ι d ℝ :=
  (gauss t Z)⁻¹ * (damp t Z x * S)

def Jgram (t : ℝ) (Z S : Matrix ι d ℝ) (x : ι) : Matrix d d ℝ :=
  (damp t Z x * S)ᵀ * (gauss t Z)⁻¹ * (damp t Z x * S)

lemma interpolate {t : ℝ} {Z : Matrix ι d ℝ} (ht : 0 < t) (hz : Function.Injective Z)
    (S : Matrix ι d ℝ) (x : ι) :
    gauss t Z * J t Z S x = damp t Z x * S := by
  let _ := (gauss_pd ht hz).isUnit.invertible
  rw [J, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]

lemma interpolate_unique {t : ℝ} {Z : Matrix ι d ℝ} (ht : 0 < t) (hz : Function.Injective Z)
    {S R : Matrix ι d ℝ} {x : ι} (h : gauss t Z * R = damp t Z x * S) :
    R = J t Z S x := by
  let _ := (gauss_pd ht hz).isUnit.invertible
  rw [J, ← h, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]

lemma Jgram_eq {t : ℝ} {Z : Matrix ι d ℝ} (ht : 0 < t) (hz : Function.Injective Z)
    (S : Matrix ι d ℝ) (x : ι) :
    Jgram t Z S x = (J t Z S x)ᵀ * gauss t Z * J t Z S x := by
  have he := congrArg Matrix.transpose (interpolate ht hz S x)
  have hg : (gauss t Z)ᵀ = gauss t Z := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (gauss_pd ht hz).isHermitian.eq
  rw [Matrix.transpose_mul, hg] at he
  rw [he, Jgram, J, Matrix.mul_assoc]

lemma Jgram_psd {t : ℝ} {Z : Matrix ι d ℝ} (ht : 0 < t) (hz : Function.Injective Z)
    (S : Matrix ι d ℝ) (x : ι) : (Jgram t Z S x).PosSemidef := by
  simpa only [Jgram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (gauss_pd ht hz).inv.posSemidef.conjTranspose_mul_mul_same (damp t Z x * S)

lemma damp_add (s t : ℝ) (Z : Matrix ι d ℝ) (x : ι) :
    damp (s+t) Z x = damp s Z x * damp t Z x := by
  unfold damp
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [gauss, Matrix.of_apply, ← Real.exp_add]
  congr 1
  ring

/-- Lemma 3.9(d), including equality of the two scales. -/
lemma Jgram_antitone {a b : ℝ} {Z : Matrix ι d ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hz : Function.Injective Z) (S : Matrix ι d ℝ) (x : ι) :
    Jgram a Z S x ≤ Jgram b Z S x := by
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hab
  rw [add_comm b s]
  have hd := inverse_comparison (gauss_pd hb hz) (gauss_pd (add_pos_of_nonneg_of_pos hs hb) hz)
    (A := damp s Z x) (by rw [damp_symm]; exact damp_scale hs hb.le Z x)
  simpa only [Jgram, damp_add, Matrix.transpose_mul, Matrix.transpose_transpose, damp_symm,
    Matrix.mul_assoc] using congr_le hd (damp b Z x * S)ᵀ

lemma trace_Jgram (t : ℝ) (Z S : Matrix ι d ℝ) (x : ι) (C : Matrix d d ℝ) :
    trace (Jgram t Z S x * C) =
      trace ((gauss t Z)⁻¹ * damp t Z x * S * C * Sᵀ * damp t Z x) := by
  rw [Jgram, Matrix.mul_assoc _ _ C, Matrix.mul_assoc, Matrix.trace_mul_comm (damp t Z x * S)ᵀ]
  simp only [Matrix.transpose_mul, damp_symm, Matrix.mul_assoc]

variable [DecidableEq d]

omit [Fintype ι] [DecidableEq ι] in
lemma trace_inv_bound {F C : Matrix d d ℝ} (hf : F.PosDef) {ε : ℝ} (hc : C ≤ ε • F) :
    trace (F⁻¹ * C) ≤ Fintype.card d * ε := by
  let _ := hf.isUnit.invertible
  rw [Matrix.trace_mul_comm]
  refine (trace_mono_mul hc hf.inv.posSemidef).trans_eq ?_
  rw [Matrix.smul_mul, Matrix.mul_inv_of_invertible, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, mul_comm]

/-- Page 28: an upper bound for the squared error, from the centered
entrywise exponential comparison and the final matrix majorant. -/
theorem error_bound {S : Matrix ι d ℝ} {W F C : Matrix d d ℝ} {x : ι} {t ε : ℝ}
    (hs : Function.Injective S) (hw : W.PosDef) (ht : 0 < t)
    (hf : F.PosDef) (hc : C.PosSemidef) (hx : C *ᵥ S x = 0) (he : C ≤ ε • F)
    (h : diff S x * F * (diff S x)ᵀ ≤
      entryExp (2*t) (diff S x * (W * W) * (diff S x)ᵀ)) :
    trace (Jgram t (points S W) S x * C) ≤ 4 * (Fintype.card d * ε) := by
  have hw' : Wᵀ = W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hw.isHermitian.eq
  rw [trace_Jgram]
  exact (interpolation_trace hf (gauss_pd ht (points_injective hs hw)) hc hx
    (damp_symm _ _ _) (damp_bound hw' h)).trans
      (mul_le_mul_of_nonneg_left (trace_inv_bound hf he) (by norm_num))

end
end SZC.Gram
