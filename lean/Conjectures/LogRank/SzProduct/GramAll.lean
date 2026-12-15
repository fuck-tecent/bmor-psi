import Conjectures.LogRank.SzProduct.Gram

/-!
Song and Zhang, Lemma 3.9 (b). A rank-one term and the first degree
of the centered exponential give a feasible upper Gram bound.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d]

lemma Jgram_lower {t : ℝ} {Z : Matrix ι d ℝ} (ht : 0 < t) (hz : Function.Injective Z)
    (S : Matrix ι d ℝ) (x : ι) :
    vecMulVec (S x) (S x) ≤ Jgram t Z S x := by
  let R : Matrix Unit ι ℝ := Matrix.of fun _ j => if j = x then 1 else 0
  have hh : R * gauss t Z * Rᵀ = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [R, Matrix.mul_apply, gauss_diag]
  have he := inverse_comparison (gauss_pd ht hz) Matrix.PosDef.one hh.le
  have hr : R * (damp t Z x * S) = Matrix.of (fun _ : Unit => S x) := by
    ext i j
    simp only [R, damp, Matrix.mul_apply, Matrix.of_apply]
    simp [Matrix.diagonal_apply, gauss_diag]
  let Y := damp t Z x * S
  have hu : vecMulVec (S x) (S x) = (R * Y)ᵀ * (R * Y) := by
    rw [show R * Y = _ from hr]
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hu]
  simpa only [Y, Jgram, inv_one, Matrix.one_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc] using congr_le he Yᵀ

variable [DecidableEq d]

private lemma shift_block {G : Matrix ι ι ℝ} {Q : Matrix d d ℝ} (hg : G.PosDef)
    (hq : Q.PosDef) (u : ι → ℝ) (v : d → ℝ) {X B : Matrix ι d ℝ}
    (h : vecMulVec u u + B * Q * Bᵀ ≤ G) (hb : vecMulVec u v + B = X) :
    Xᵀ * G⁻¹ * X ≤ vecMulVec v v + Q⁻¹ := by
  let _ := hq.isUnit.invertible
  let _ := hq.inv.isUnit.invertible
  let _ := hg.isUnit.invertible
  have ha : (Matrix.fromBlocks (vecMulVec u u) (vecMulVec u v)
      (vecMulVec v u) (vecMulVec v v)).PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (Sum.elim u v) using 1
    ext (i|i) (j|j) <;> simp [Matrix.vecMulVec_apply]
  have hc : (Matrix.fromBlocks (G - vecMulVec u u) B Bᴴ Q⁻¹).PosSemidef := by
    rw [Matrix.PosDef.fromBlocks₂₂ _ B hq.inv, Matrix.inv_inv_of_invertible,
      Matrix.conjTranspose_eq_transpose_of_trivial, sub_sub]
    exact Matrix.le_iff.mp h
  have hd := ha.add hc
  rw [Matrix.fromBlocks_add, show vecMulVec u u + (G - vecMulVec u u) = G by abel, hb,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.transpose_vecMulVec u v, ← Matrix.transpose_add, hb,
    ← Matrix.conjTranspose_eq_transpose_of_trivial X] at hd
  rw [Matrix.le_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial X]
  exact (Matrix.PosDef.fromBlocks₁₁ X _ hg).mp hd

omit [Fintype ι] [DecidableEq ι] in
private lemma scaled_inv {t : ℝ} (ht : 0 < t) {W : Matrix d d ℝ} (hw : W.PosDef) :
    ((t/2) • (W * W))⁻¹ = (2/t) • (W⁻¹ * W⁻¹) := by
  let _ := hw.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show t/2 * (2/t) = 1 by field_simp,
    one_smul, ← Matrix.mul_assoc, Matrix.mul_assoc W W W⁻¹, Matrix.mul_inv_of_invertible,
    Matrix.mul_one, Matrix.mul_inv_of_invertible]

lemma Jgram_upper {t : ℝ} (ht : 0 < t) {S : Matrix ι d ℝ} {W : Matrix d d ℝ}
    (hs : Function.Injective S) (hw : W.PosDef) (x : ι) :
    Jgram t (points S W) S x ≤ vecMulVec (S x) (S x) + (2/t) • (W⁻¹ * W⁻¹) := by
  have hw' : Wᵀ = W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hw.isHermitian.eq
  have hp : (W * W).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hw'] using
      Matrix.posSemidef_self_mul_conjTranspose W
  have hq := (hp.posDef_iff_isUnit.mpr (hw.isUnit.mul hw.isUnit)).smul (show 0 < t/2 by positivity)
  let Z := points S W
  let u : ι → ℝ := fun i => gauss t Z i x
  let D := damp t Z x
  let B := (-2:ℝ) • (D * diff S x)
  have hb : vecMulVec u (S x) + B = D * S := by
    ext i j
    simp only [B, u, D, Matrix.vecMulVec_apply, damp, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, diff, center, Matrix.of_apply]
    ring
  rw [← scaled_inv ht hw]
  apply shift_block (gauss_pd ht (points_injective hs hw)) hq u (S x) _ hb
  have hy : (center Z x * (center Z x)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (center Z x)
  refine le_trans (le_of_eq ?_) (gauss_bound (exp_linear hy (show 0 ≤ 2*t by positivity)))
  have he : vecMulVec u u = D * Matrix.of 1 * D := by
    ext i j
    simp [u, D, damp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.vecMulVec_apply]
  rw [he, Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [B, D, Z, center_points, Matrix.transpose_mul, Matrix.transpose_smul, damp_symm,
    hw', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul,
    show (-2:ℝ) * (t/2 * -2) = 2*t by ring]

end
end SZC.Gram

/-!
Song and Zhang, Lemma 3.9(c) in Gram form. The family at the smaller
scale has a common Gram matrix on pairs of a point and a coordinate.
Its diagonal blocks are preserved, and the translated contractions are
encoded by a simultaneous family of positive-semidefinite inequalities.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type*} [Fintype d]

def extendPoints (a b : ℝ) (Z : Matrix ι d ℝ) (i : ι) : Matrix (ι ⊕ (ι × d)) d ℝ :=
  Matrix.of (Sum.elim Z (fun x k => (a * Z i k - b * Z x.1 k) / (a-b)))

omit [Fintype d] in
private lemma ep_left (a b : ℝ) (Z : Matrix ι d ℝ) (i j : ι) (k : d) :
    extendPoints a b Z i (.inl j) k = Z j k := rfl

omit [Fintype d] in
private lemma ep_right (a b : ℝ) (Z : Matrix ι d ℝ) (i : ι) (x : ι × d) (k : d) :
    extendPoints a b Z i (.inr x) k = (a * Z i k - b * Z x.1 k) / (a-b) := rfl

def factorScale (a b : ℝ) := a*b/(a-b)

lemma extend_first (a b : ℝ) (Z : Matrix ι d ℝ) (i j k : ι) :
    gauss b Z j k * gauss (a-b) (extendPoints a b Z i) (.inl j) (.inl k) =
      gauss a Z j k := by
  simp only [gauss, Matrix.of_apply, ep_left, ← Real.exp_add]
  congr 1
  ring

lemma extend_cross {a b : ℝ} (hab : b < a) (Z : Matrix ι d ℝ) (i j : ι) (x : ι × d) :
    gauss b Z j x.1 * gauss (a-b) (extendPoints a b Z i) (.inl j) (.inr x) =
      gauss a Z j i * gauss (factorScale a b) Z i x.1 := by
  have hne : a-b ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [gauss, factorScale, Matrix.of_apply, ep_left, ep_right,
    ← Real.exp_add, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by field_simp; ring

lemma extend_second {a b : ℝ} (hab : b < a) (Z : Matrix ι d ℝ) (i : ι) (x y : ι × d) :
    gauss (a-b) (extendPoints a b Z i) (.inr x) (.inr y) =
      gauss (b^2/(a-b)) Z x.1 y.1 := by
  have hne : a-b ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [gauss, Matrix.of_apply, ep_right, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by field_simp; ring

def family (b : ℝ) (Z S : Matrix ι d ℝ) : Matrix ι (ι × d) ℝ :=
  Matrix.of fun j x => gauss b Z j x.1 * S j x.2

def translated (a b : ℝ) (Z S : Matrix ι d ℝ) (i : ι) : Matrix ι (ι × d) ℝ :=
  Matrix.of fun j x => gauss a Z j i * S j x.2 * gauss (factorScale a b) Z i x.1

variable [Fintype ι] [DecidableEq ι]

def common (a b : ℝ) (Z S : Matrix ι d ℝ) : Matrix (ι × d) (ι × d) ℝ :=
  Matrix.of fun x y => ((family b Z S)ᵀ * (gauss b Z)⁻¹ * family b Z S) x y *
    gauss (b^2/(a-b)) Z x.1 y.1

lemma common_diag (a b : ℝ) (Z S : Matrix ι d ℝ) (x : ι) (j k : d) :
    common a b Z S (x,j) (x,k) = Jgram b Z S x j k := by
  have he (l : ι) (r : d) : family b Z S l (x,r) = (damp b Z x * S) l r := by
    simp only [family, Matrix.of_apply, damp, Matrix.diagonal_mul]
  rw [common, Matrix.of_apply, gauss_diag, mul_one, Jgram, Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply (N := (gauss b Z)⁻¹), Matrix.transpose_apply, he]

lemma translated_gram (a b : ℝ) (Z S : Matrix ι d ℝ) (i : ι) (x y : ι × d) :
    ((translated a b Z S i)ᵀ * (gauss a Z)⁻¹ * translated a b Z S i) x y =
      gauss (factorScale a b) Z i x.1 * gauss (factorScale a b) Z i y.1 *
        Jgram a Z S i x.2 y.2 := by
  have he (j : ι) (v : ι × d) : translated a b Z S i j v =
      (damp a Z i * S) j v.2 * gauss (factorScale a b) Z i v.1 := by
    simp only [translated, Matrix.of_apply, damp, Matrix.diagonal_mul]
  rw [Jgram, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply (N := (gauss a Z)⁻¹)]
  rw [he, sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, he]
  ring

variable [DecidableEq d]

omit [DecidableEq d] in
lemma family_block {b : ℝ} (hb : 0 < b) {Z : Matrix ι d ℝ} (hz : Function.Injective Z)
    (S : Matrix ι d ℝ) :
    (Matrix.fromBlocks (gauss b Z) (family b Z S) (family b Z S)ᵀ
      ((family b Z S)ᵀ * (gauss b Z)⁻¹ * family b Z S)).PosSemidef := by
  have hg := gauss_pd hb hz
  let _ := hg.isUnit.invertible
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (family b Z S),
    Matrix.PosDef.fromBlocks₁₁ _ _ hg, sub_self]
  exact Matrix.PosSemidef.zero

lemma common_block {a b : ℝ} (hb : 0 < b) (hab : b < a) {Z : Matrix ι d ℝ}
    (hz : Function.Injective Z) (S : Matrix ι d ℝ) (i : ι) :
    (Matrix.fromBlocks (gauss a Z) (translated a b Z S i)
      (translated a b Z S i)ᵀ (common a b Z S)).PosSemidef := by
  have he := (family_block hb hz S).hadamard
    (gauss_psd (sub_pos.mpr hab).le (extendPoints a b Z i))
  refine Eq.mp (congrArg Matrix.PosSemidef ?_) he
  ext (j|x) (k|y)
  · exact extend_first a b Z i j k
  · change gauss b Z j y.1 * S j y.2 *
        gauss (a-b) (extendPoints a b Z i) (.inl j) (.inr y) =
      gauss a Z j i * S j y.2 * gauss (factorScale a b) Z i y.1
    rw [mul_right_comm, extend_cross hab, mul_right_comm]
  · change gauss b Z k x.1 * S k x.2 *
        gauss (a-b) (extendPoints a b Z i) (.inr x) (.inl k) =
      gauss a Z k i * S k x.2 * gauss (factorScale a b) Z i x.1
    rw [gauss_symm (a-b), mul_right_comm, extend_cross hab, mul_right_comm]
  · simp only [Matrix.hadamard_apply, Matrix.fromBlocks_apply₂₂, common, Matrix.of_apply,
      extend_second hab]

def copy (g : ι → ℝ) (A : Matrix d d ℝ) : Matrix (ι × d) (ι × d) ℝ :=
  Matrix.of fun x y => g x.1 * g y.1 * A x.2 y.2

/-- A common matrix dominating each weighted copy of the larger-scale Gram matrix. -/
theorem common_bound {a b : ℝ} (hb : 0 < b) (hab : b < a) {Z : Matrix ι d ℝ}
    (hz : Function.Injective Z) (S : Matrix ι d ℝ) (i : ι) :
    copy (gauss (factorScale a b) Z i) (Jgram a Z S i) ≤ common a b Z S := by
  have hg := gauss_pd (hb.trans hab) hz
  let _ := hg.isUnit.invertible
  have he := common_block hb hab hz S i
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (translated a b Z S i),
    Matrix.PosDef.fromBlocks₁₁ _ _ hg, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.le_iff] at he
  exact le_trans (le_of_eq (Matrix.ext fun x y => (translated_gram a b Z S i x y).symm)) he

end
end SZC.Gram

/-!
Spectral calculus and the signed trace estimate in Song and Zhang (36).
The sign at zero is +1 so the test matrix is orthogonal.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spec (U : Matrix ι ι ℝ) (v : ι → ℝ) := U * diagonal v * Uᵀ

lemma diagonalize {A : Matrix ι ι ℝ} (ha : A.IsHermitian) :
    ∃ (U : Matrix ι ι ℝ) (v : ι → ℝ), Uᵀ * U = 1 ∧ A = spec U v := by
  refine ⟨ha.eigenvectorUnitary.val, ha.eigenvalues, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self ha.eigenvectorUnitary
  · simpa [spec, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using ha.spectral_theorem

lemma spec_one {U : Matrix ι ι ℝ} (hu : Uᵀ * U = 1) :
    spec U (fun _ => 1) = 1 := by
  rw [spec, diagonal_one, Matrix.mul_one]
  exact mul_eq_one_comm.mp hu

lemma spec_mul {U : Matrix ι ι ℝ} (hu : Uᵀ * U = 1) (v w : ι → ℝ) :
    spec U v * spec U w = spec U (fun i => v i * w i) := by
  simp only [spec, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ U, hu, Matrix.mul_one,
    ← diagonal_mul_diagonal]

lemma spec_trans (U : Matrix ι ι ℝ) (v : ι → ℝ) : (spec U v)ᵀ = spec U v := by
  simp only [spec, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

lemma spec_le (U : Matrix ι ι ℝ) {v w : ι → ℝ} (h : ∀ i, v i ≤ w i) :
    spec U v ≤ spec U w := by
  refine congr_le ?_ U
  rw [Matrix.le_iff, diagonal_sub]
  exact PosSemidef.diagonal (fun i => sub_nonneg.mpr (h i))

lemma sign_exists {A : Matrix ι ι ℝ} (ha : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Uᵀ = U ∧ U * U = 1 ∧ U * A = A * U ∧ A ≤ U * A ∧ -A ≤ U * A := by
  obtain ⟨V,v,hv,e⟩ := diagonalize ha
  let s := fun i => if 0 ≤ v i then (1:ℝ) else -1
  rw [e]
  refine ⟨spec V s, spec_trans _ _, ?_, ?_, ?_, ?_⟩
  · rw [spec_mul hv]
    convert spec_one hv using 2
    funext i
    by_cases he : 0 ≤ v i <;> simp [s, he]
  · rw [spec_mul hv, spec_mul hv]
    congr 1
    funext i
    exact mul_comm _ _
  · rw [spec_mul hv]
    exact spec_le _ fun i => by dsimp [s]; split <;> linarith
  · rw [spec_mul hv, show -spec V v = spec V (fun i => -v i) by
      simp only [spec, ← Matrix.diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]]
    exact spec_le _ fun i => by dsimp [s]; split <;> linarith

theorem sign_trace {X Y : Matrix ι ι ℝ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    ∃ U : Matrix ι ι ℝ, Uᵀ = U ∧ U * U = 1 ∧
      trace ((X - Y) * (X - Y)) ≤ trace ((X * X - Y * Y) * U) := by
  obtain ⟨U,ht,hu,hc,hh,hk⟩ := sign_exists (hx.isHermitian.sub hy.isHermitian)
  refine ⟨U,ht,hu,?_⟩
  have h₁ := trace_mono_mul hh hx
  have hp : trace ((U * (X-Y)) * X) = trace ((X-Y) * X * U) := by
    rw [trace_mul_cycle (X-Y) X U]
  have hq : trace (U * (X-Y) * Y) = trace (Y * (X-Y) * U) := by
    rw [hc, trace_mul_cycle (X-Y) U Y]
  have hj := trace_mono_mul hk hy
  rw [hp] at h₁
  rw [hq, neg_mul, trace_neg] at hj
  simp only [Matrix.mul_sub, Matrix.sub_mul, trace_sub] at h₁ hj ⊢
  linarith only [h₁,hj]

end
end SZC.Gram

/-! Matrix operations for finite families of projections in Song and Zhang, Lemma 3.10. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder Kronecker
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

def blocks (P : ι → Matrix d d ℝ) : Matrix (ι × d) (ι × d) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then P x.1 x.2 y.2 else 0

def sel (i : ι) : Matrix d (ι × d) ℝ :=
  Matrix.of fun j x => if (i,j) = x then 1 else 0

def combine (g : ι → ℝ) : Matrix d (ι × d) ℝ :=
  Matrix.of fun j x => if j = x.2 then g x.1 else 0

def weighted (μ : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.sqrt (μ i) * Real.sqrt (μ j) * K i j

def liftKernel (d : Type*) [DecidableEq d] (K : Matrix ι ι ℝ) :
    Matrix (ι × d) (ι × d) ℝ := K ⊗ₖ (1 : Matrix d d ℝ)

lemma sel_mul {κ : Type*} (i : ι) (A : Matrix (ι × d) κ ℝ) (j : d) (k : κ) :
    (sel (d := d) i * A) j k = A (i,j) k := by
  simp [Matrix.mul_apply, sel]

lemma mul_sel {κ : Type*} (i : ι) (A : Matrix κ (ι × d) ℝ) (j : κ) (k : d) :
    (A * (sel (d := d) i)ᵀ) j k = A j (i,k) := by
  simp [Matrix.mul_apply, sel]

lemma sum_block_trace (A : Matrix (ι × d) (ι × d) ℝ) :
    ∑ i : ι, trace (sel (d := d) i * A * (sel (d := d) i)ᵀ) = trace A := by
  simp only [trace, diag_apply, mul_sel, sel_mul, Fintype.sum_prod_type]

lemma row_blocks (i : ι) (P : ι → Matrix d d ℝ) :
    sel (d := d) i * blocks P = P i * sel (d := d) i := by
  ext j ⟨x,k⟩
  rw [sel_mul]
  by_cases hi : i = x
  · subst x
    simp [blocks, Matrix.mul_apply, sel]
  · simp [blocks, Matrix.mul_apply, sel, hi]

lemma col_blocks (i : ι) (P : ι → Matrix d d ℝ) :
    blocks P * (sel (d := d) i)ᵀ = (sel (d := d) i)ᵀ * P i := by
  ext ⟨x,j⟩ k
  rw [mul_sel]
  by_cases hi : i = x
  · subst x
    simp [blocks, Matrix.mul_apply, sel]
  · simp [blocks, Matrix.mul_apply, sel, hi, Ne.symm hi]

omit [Fintype ι] [Fintype d] [DecidableEq d] in
lemma blocks_transpose (P : ι → Matrix d d ℝ) :
    (blocks P)ᵀ = blocks fun i => (P i)ᵀ := by
  ext ⟨i,j⟩ ⟨x,k⟩
  by_cases hi : i = x
  · subst x
    simp [blocks]
  · simp [blocks, hi, Ne.symm hi]

omit [Fintype ι] [Fintype d] in
lemma blocks_compl (Q : ι → Matrix d d ℝ) :
    1 - blocks Q = blocks fun i => 1 - Q i := by
  ext ⟨i,j⟩ ⟨x,k⟩
  by_cases hi : i = x
  · subst x
    simp [blocks, Matrix.one_apply]
  · simp [blocks, Matrix.one_apply, hi]

lemma blocks_mul (P Q : ι → Matrix d d ℝ) :
    blocks P * blocks Q = blocks fun i => P i * Q i := by
  ext ⟨i,j⟩ k
  rw [← sel_mul i (blocks P * blocks Q) j k, ← Matrix.mul_assoc, row_blocks, Matrix.mul_assoc, row_blocks,
    ← sel_mul i (blocks _) j k, row_blocks, Matrix.mul_assoc]

lemma row_combine (g : ι → ℝ) (P : ι → Matrix d d ℝ) (j : d) (x : ι × d) :
    (combine (d := d) g * blocks P) j x = g x.1 * P x.1 j x.2 := by
  rcases x with ⟨i,k⟩
  simp [Matrix.mul_apply, combine, blocks, Fintype.sum_prod_type, ite_mul, mul_ite]

lemma combine_right (g : ι → ℝ) (U : Matrix d d ℝ) (P : ι → Matrix d d ℝ) :
    combine (d := d) g * blocks (fun i => U * P i) = U * (combine (d := d) g * blocks P) := by
  ext j x
  rw [row_combine, Matrix.mul_apply, Matrix.mul_apply (M := U) (N := combine (d := d) g * blocks P),
    mul_sum]
  exact sum_congr rfl fun i _ => by rw [row_combine]; ring

lemma row_lift (μ : ι → ℝ) (K : Matrix ι ι ℝ) (i : ι) (P : ι → Matrix d d ℝ) :
    sel (d := d) i * liftKernel d (weighted μ K) * blocks P =
      Real.sqrt (μ i) • (combine (d := d) (K i) * blocks (fun j => Real.sqrt (μ j) • P j)) := by
  ext j ⟨x,k⟩
  rw [← mul_sel x (sel (d := d) i * liftKernel d (weighted μ K) * blocks P) j k, Matrix.mul_assoc, col_blocks, ← Matrix.mul_assoc,
    Matrix.mul_apply, Matrix.smul_apply, row_combine]
  simp only [mul_sel, sel_mul, liftKernel, Matrix.kronecker_apply, Matrix.one_apply,
    weighted, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  ring

lemma blocks_trace (A : Matrix (ι × d) (ι × d) ℝ) (P : ι → Matrix d d ℝ) :
    trace ((blocks P)ᵀ * A * blocks P) =
      ∑ i, trace ((P i)ᵀ * (sel (d := d) i * A * (sel (d := d) i)ᵀ) * P i) := by
  rw [← sum_block_trace, blocks_transpose]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, row_blocks, Matrix.mul_assoc _ _ (sel (d := d) i)ᵀ,
    col_blocks]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
lemma copy_combine (g : ι → ℝ) (A : Matrix d d ℝ) (x y : ι × d) :
    ((combine (d := d) g)ᵀ * A * combine (d := d) g) x y = g x.1 * g y.1 * A x.2 y.2 := by
  simp [Matrix.mul_apply, combine, ite_mul, mul_ite]
  ring

end
end SZC.Gram

/-!
Song and Zhang (26), dual trace form. The rows of the operator at the
larger scale obey a common Gram bound. After an orthogonal change of
columns, restricting row i to block i uses that common budget only once.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder Kronecker
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [Fintype d] [DecidableEq d] [DecidableEq ι] in
lemma cong {A B : Matrix ι ι ℝ} (h : A ≤ B) (R : Matrix ι d ℝ) :
    Rᵀ * A * R ≤ Rᵀ * B * R := by
  simpa only [transpose_transpose] using congr_le h Rᵀ

omit [Fintype d] [DecidableEq d] [DecidableEq ι] in
lemma tr_mono {A B : Matrix ι ι ℝ} (h : A ≤ B) : trace A ≤ trace B := by
  simpa only [trace_sub, sub_nonneg] using (Matrix.le_iff.mp h).trace_nonneg

def rankCost (μ : ι → ℝ) (P : ι → Matrix d d ℝ) : ℝ :=
  ∑ i, μ i * trace (P i)

def residual (μ : ι → ℝ) (F P : ι → Matrix d d ℝ) : ℝ :=
  ∑ i, μ i * trace ((P i)ᵀ * F i * P i)

def scaleForm (b : ℝ) (Z S : Matrix ι d ℝ) (U : Matrix d d ℝ) (i : ι) : Matrix d d ℝ :=
  Uᵀ * Jgram b Z S i * U

def charge (a b : ℝ) (Z S : Matrix ι d ℝ) (U : Matrix d d ℝ)
    (μ : ι → ℝ) (Q : ι → Matrix d d ℝ) : Matrix (ι × d) (ι × d) ℝ :=
  let Y := blocks (fun x => U * (Real.sqrt (μ x) • Q x))
  Yᵀ * common a b Z S * Y

def localRow (g : ι → ℝ) (μ : ι → ℝ) (P : Matrix d d ℝ) (Q : ι → Matrix d d ℝ) :
    Matrix d (ι × d) ℝ :=
  P * (combine (d := d) g * blocks (fun i => Real.sqrt (μ i) • Q i))

lemma charge_trace (a b : ℝ) (Z S : Matrix ι d ℝ) (U : Matrix d d ℝ)
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i) (Q : ι → Matrix d d ℝ) :
    trace (charge a b Z S U μ Q) = residual μ (scaleForm b Z S U) Q := by
  have he (i : ι) : sel (d := d) i * common a b Z S * (sel (d := d) i)ᵀ = Jgram b Z S i := by
    ext j k
    rw [mul_sel, sel_mul, common_diag]
  rw [charge, blocks_trace, residual]
  refine sum_congr rfl fun i _ => ?_
  simp only [he, scaleForm, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (hm i), trace_smul, smul_eq_mul,
    Matrix.mul_assoc]

lemma local_bound {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {Z : Matrix ι d ℝ} (hz : Function.Injective Z) (S : Matrix ι d ℝ) (U : Matrix d d ℝ)
    (μ : ι → ℝ) (Q : ι → Matrix d d ℝ) (i : ι) (P : Matrix d d ℝ)
    (hp : Pᵀ * P = P) {r : ℝ} (hr : r^2 • P ≤ scaleForm a Z S U i) :
    let R := localRow (gauss (factorScale a b) Z i) μ P Q
    r^2 • (Rᵀ * R) ≤ charge a b Z S U μ Q := by
  let g := gauss (factorScale a b) Z i
  let D := blocks fun x => Real.sqrt (μ x) • Q x
  let Y := blocks fun x => U * (Real.sqrt (μ x) • Q x)
  let A : Matrix d (ι × d) ℝ := combine (d := d) g * D
  have ht : combine (d := d) g * Y = U * A := combine_right _ _ _
  have hc : (combine (d := d) g)ᵀ * Jgram a Z S i * combine (d := d) g ≤ common a b Z S := by
    refine le_trans (le_of_eq ?_) (common_bound hb hab hz S i)
    exact Matrix.ext (copy_combine _ _)
  change r^2 • ((P * A)ᵀ * (P * A)) ≤ Yᵀ * common a b Z S * Y
  calc
    _ = Aᵀ * (r^2 • P) * A := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hp,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ ≤ Aᵀ * scaleForm a Z S U i * A := cong hr A
    _ = Yᵀ * ((combine (d := d) g)ᵀ * Jgram a Z S i * combine (d := d) g) * Y := by
      calc
        _ = (U * A)ᵀ * Jgram a Z S i * (U * A) := by
          simp only [scaleForm, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [← ht]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ ≤ _ := cong hc Y

omit [DecidableEq d] [DecidableEq ι] in
private lemma weighted_cs (P A : ι → Matrix d d ℝ) (μ : ι → ℝ)
    (hp : ∀ i, (P i)ᵀ * P i = P i) (hm : ∀ i, 0 ≤ μ i) :
    (∑ i, Real.sqrt (μ i) * trace ((P i)ᵀ * A i)) ^ 2 ≤
      rankCost μ P * ∑ i, trace ((A i)ᵀ * A i) := by
  have he : rankCost μ P = ∑ i, μ i * trace ((P i)ᵀ * P i) := by
    simp only [rankCost, hp]
  rw [he]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × d × d))
    (fun p => Real.sqrt (μ p.1) * P p.1 p.2.2 p.2.1)
    (fun p => A p.1 p.2.2 p.2.1)
  simp only [mul_pow, Real.sq_sqrt (hm _)] at h
  simpa only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, mul_sum, mul_assoc, sq] using h

private lemma collective (r : ℝ)
    (C O : Matrix (ι × d) (ι × d) ℝ) (ho : O * Oᵀ = 1)
    (R : ι → Matrix d (ι × d) ℝ) (hr : ∀ i, r^2 • ((R i)ᵀ * R i) ≤ C) :
    r^2 * (∑ i, trace ((R i * (O * (sel (d := d) i)ᵀ))ᵀ * (R i * (O * (sel (d := d) i)ᵀ)))) ≤ trace C := by
  have ht : trace (Oᵀ * C * O) = trace C := by
    rw [trace_mul_comm _ O, ← Matrix.mul_assoc, ho, Matrix.one_mul]
  refine le_trans ?_ ht.le
  rw [mul_sum, ← sum_block_trace]
  refine sum_le_sum fun i _ => ?_
  have he := tr_mono (cong (hr i) (O * (sel (d := d) i)ᵀ))
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul, trace_smul, smul_eq_mul] using he

omit [DecidableEq d] [DecidableEq ι] in
private lemma rankCost_nonneg (μ : ι → ℝ) (P : ι → Matrix d d ℝ)
    (hp : ∀ i, (P i)ᵀ * P i = P i) (hm : ∀ i, 0 ≤ μ i) : 0 ≤ rankCost μ P := by
  refine sum_nonneg fun i _ => mul_nonneg (hm i) ?_
  simpa only [conjTranspose_eq_transpose_of_trivial, hp] using
    (Matrix.posSemidef_conjTranspose_mul_self (P i)).trace_nonneg

/-- Inequality (26) in squared trace duality form. The variable Q may be
any family of matrices. In the application it is the family of complements. -/
theorem transfer {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {Z : Matrix ι d ℝ} (hz : Function.Injective Z) (S : Matrix ι d ℝ) (U : Matrix d d ℝ)
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i) (P Q : ι → Matrix d d ℝ)
    (hp : ∀ i, (P i)ᵀ * P i = P i) {r : ℝ} (hr : ∀ i, r^2 • P i ≤ scaleForm a Z S U i)
    (O : Matrix (ι × d) (ι × d) ℝ) (ho : O * Oᵀ = 1) :
    r^2 * trace (blocks P * liftKernel d (weighted μ (gauss (factorScale a b) Z)) *
      blocks Q * O)^2 ≤ rankCost μ P * residual μ (scaleForm b Z S U) Q := by
  let K := gauss (factorScale a b) Z
  let T := liftKernel d (weighted μ K)
  let R := fun i => localRow (K i) μ (P i) Q
  let A := fun i => R i * (O * (sel (d := d) i)ᵀ)
  have he : trace (blocks P * T * blocks Q * O) =
      ∑ i, Real.sqrt (μ i) * trace ((P i)ᵀ * A i) := by
    rw [← sum_block_trace]
    refine sum_congr rfl fun i _ => ?_
    have ha : (P i)ᵀ * A i = A i := by
      unfold A R localRow
      simp only [← Matrix.mul_assoc, hp]
    rw [ha, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      row_blocks]
    have ht : sel (d := d) i * T * blocks Q =
        Real.sqrt (μ i) • (combine (d := d) (K i) * blocks (fun j => Real.sqrt (μ j) • Q j)) :=
      row_lift μ K i Q
    rw [Matrix.mul_assoc (P i), Matrix.mul_assoc (P i), ht]
    simp only [A, R, localRow, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      Matrix.mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_left (weighted_cs P A μ hp hm) (sq_nonneg r)
  have h₂ := collective r (charge a b Z S U μ Q) O ho R
    (fun i => local_bound hb hab hz S U μ Q i (P i) (hp i) (hr i))
  rw [charge_trace _ _ _ _ _ _ hm] at h₂
  rw [show liftKernel d (weighted μ (gauss (factorScale a b) Z)) = T from rfl, he]
  refine h₁.trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ (rankCost_nonneg μ P hp hm)

end
end SZC.Gram

/-! A finite-dimensional trace version of (36) and (37). -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι : Type*} [Fintype ι]

structure Proj (P : Matrix ι ι ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

def normSq (X : Matrix ι ι ℝ) := trace (Xᵀ * X)

lemma normSq_trans (X : Matrix ι ι ℝ) : normSq Xᵀ = normSq X := by
  rw [normSq, transpose_transpose, trace_mul_comm, normSq]

lemma normSq_nn (X : Matrix ι ι ℝ) : 0 ≤ normSq X := by
  simpa only [normSq, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg

lemma trace_sq (X Y : Matrix ι ι ℝ) : trace (X * Y)^2 ≤ normSq X * normSq Y := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => X p.1 p.2) (fun p => Y p.2 p.1)
  rw [← normSq_trans X]
  simpa only [normSq, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq,
    Fintype.sum_prod_type] using h

variable {P Q : Matrix ι ι ℝ}

lemma Proj.sq (hp : Proj P) : Pᵀ * P = P := by rw [hp.symm, hp.idem]

lemma Proj.psd (hp : Proj P) : P.PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial, hp.sq] using
    Matrix.posSemidef_conjTranspose_mul_self P

variable [DecidableEq ι]

lemma Proj.compl (hp : Proj P) : Proj (1-P) :=
  ⟨by rw [transpose_sub, transpose_one, hp.symm], by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hp.idem,
      sub_self, sub_zero]⟩

lemma Proj.le_one (hp : Proj P) : P ≤ 1 := Matrix.le_iff.mpr hp.compl.psd

lemma Proj.mul_compl (hp : Proj P) : P * (1-P) = 0 := by
  rw [Matrix.mul_sub, hp.idem, Matrix.mul_one, sub_self]

lemma Proj.compl_mul (hp : Proj P) : (1-P) * P = 0 := by
  rw [Matrix.sub_mul, hp.idem, Matrix.one_mul, sub_self]

omit [DecidableEq ι] in
lemma Proj.compress (hp : Proj P) (X : Matrix ι ι ℝ) :
    trace (P * X * P) = trace (P * X) := by
  rw [trace_mul_cycle, hp.idem]

lemma Proj.contract (hp : Proj P) (X : Matrix ι ι ℝ) : normSq (X * P) ≤ normSq X := by
  rw [← normSq_trans (X * P), ← normSq_trans X, normSq, normSq, transpose_transpose,
    transpose_transpose, transpose_mul, hp.symm, Matrix.mul_assoc,
    ← Matrix.mul_assoc P P, hp.idem]
  simpa only [Matrix.mul_one, Matrix.mul_assoc] using tr_mono (congr_le hp.le_one X)

def reflect (P : Matrix ι ι ℝ) := (1-P) - P

lemma Proj.reflect_symm (hp : Proj P) : (reflect P)ᵀ = reflect P := by
  rw [reflect, transpose_sub, hp.compl.symm, hp.symm]

lemma Proj.reflect_sq (hp : Proj P) : reflect P * reflect P = 1 := by
  rw [reflect, Matrix.mul_sub, Matrix.sub_mul, hp.compl.idem, hp.mul_compl,
    Matrix.sub_mul, hp.compl_mul, hp.idem]
  abel

def off (P X : Matrix ι ι ℝ) := P * X * (1-P)

lemma Proj.off_sq (hp : Proj P) (X : Matrix ι ι ℝ) : off P X * off P X = 0 := by
  rw [off, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (1-P) P,
    hp.compl_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

lemma Proj.reflect_diff (hp : Proj P) {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    X - reflect P * X * reflect P = (2:ℝ) • (off P X + (off P X)ᵀ) := by
  rw [off, transpose_mul, transpose_mul, hp.symm, hx, hp.compl.symm, reflect]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
    two_smul]
  abel

lemma Proj.reflect_cost (hp : Proj P) {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    trace ((X - reflect P * X * reflect P) * (X - reflect P * X * reflect P)) =
      8 * normSq (off P X) := by
  have he : (off P X)ᵀ * (off P X)ᵀ = 0 := by
    rw [← transpose_mul, hp.off_sq, transpose_zero]
  rw [hp.reflect_diff hx, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hp.off_sq, he, zero_add, add_zero,
    trace_smul, trace_smul, trace_add, smul_eq_mul, smul_eq_mul,
    trace_mul_comm (off P X) (off P X)ᵀ, normSq]
  ring

theorem off_bound (hp : Proj P) {X : Matrix ι ι ℝ} (hx : X.PosSemidef)
    {b : ℝ} (h : ∀ O : Matrix ι ι ℝ, O * Oᵀ = 1 → trace (off P (X*X) * O) ≤ b) :
    2 * normSq (off P X) ≤ b := by
  have hx' : Xᵀ = X := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hx.isHermitian.eq
  have hy : (reflect P * X * reflect P).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hp.reflect_symm] using
      hx.mul_mul_conjTranspose_same (reflect P)
  obtain ⟨U,ht,hu,he⟩ := sign_trace hx hy
  have heq : reflect P * X * reflect P * (reflect P * X * reflect P) =
      reflect P * (X * X) * reflect P := by
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (reflect P) (reflect P),
      hp.reflect_sq, Matrix.mul_one]
  have htt : (X * X)ᵀ = X * X := by rw [transpose_mul, hx']
  have hu' : trace ((off P (X*X))ᵀ * U) = trace (off P (X*X) * U) := by
    rw [← trace_transpose ((off P (X*X))ᵀ * U), transpose_mul, ht, transpose_transpose,
      trace_mul_comm]
  rw [hp.reflect_cost hx', heq, hp.reflect_diff htt, Matrix.smul_mul, Matrix.add_mul,
    trace_smul, smul_eq_mul, trace_add, hu'] at he
  linarith only [he, h U (by rw [ht, hu])]

end
end SZC.Gram

/-! Song and Zhang (27)–(40) using squared Hilbert–Schmidt quantities. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P Q : Matrix ι ι ℝ}

lemma Proj.gap (_hp : Proj P) (hq : Proj Q) {r : ℝ} (hr : 0 < r)
    {A B : Matrix ι ι ℝ} (h : A ≤ B) (ha : r^2 • P ≤ A)
    (hb : (1-Q) * B * (1-Q) ≤ (r/8)^2 • (1-Q)) :
    (1-Q) * P * (1-Q) ≤ (1/64:ℝ) • (1-Q) := by
  have ht := congr_le (ha.trans h) (1-Q)
  rw [hq.compl.symm, Matrix.mul_smul, Matrix.smul_mul] at ht
  have hh := smul_le_smul_of_nonneg_left (ht.trans hb) (show 0 ≤ (r^2)⁻¹ by positivity)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity : r^2 ≠ 0), one_smul,
    show (r^2)⁻¹ * (r/8)^2 = 1/64 by field_simp; ring] at hh

omit [DecidableEq ι] in
lemma Proj.reverse_gap (hp : Proj P) (hq : Proj Q)
    (h : Q * P * Q ≤ (1/64:ℝ) • Q) :
    P * Q * P ≤ (1/64:ℝ) • P := by
  let A := P * Q * P
  have ha : Aᵀ = A := by simp only [A, transpose_mul, hp.symm, hq.symm, Matrix.mul_assoc]
  have he : P * A = A := by rw [show P * A = P * (P * Q * P) from rfl,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem]
  have hf : A * P = A := by unfold A; rw [Matrix.mul_assoc (P*Q), hp.idem]
  have hh : A * A ≤ (1/64:ℝ) • A := by
    have hk := congr_le h P
    rw [hp.symm, Matrix.mul_smul, Matrix.smul_mul] at hk
    refine le_trans (le_of_eq ?_) hk
    simp only [A, ← Matrix.mul_assoc, Matrix.mul_assoc _ P P, hp.idem]
  let B := (1/64:ℝ) • P - A
  have hs := (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  simp only [B, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, hp.symm,
    ha, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hp.idem, he, hf] at hs
  have hi := hs.trans (sub_le_sub_left
    (sub_le_sub_left hh ((1/64:ℝ) • A)) _)
  rw [sub_self, sub_zero, smul_sub, sub_nonneg] at hi
  refine (smul_le_smul_iff_of_pos_left (show 0 < (1/64:ℝ) by norm_num)).mp hi

lemma Proj.gap_trace (hp : Proj P) (hq : Proj Q)
    (h : (1-Q) * P * (1-Q) ≤ (1/64:ℝ) • (1-Q)) :
    trace ((P-Q) * (P-Q)) ≤ trace Q - trace P + 2 * (trace P / 64) := by
  have ht := tr_mono (hp.reverse_gap hq.compl h)
  rw [hp.compress, Matrix.mul_sub, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul] at ht
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hp.idem, hq.idem, trace_sub,
    trace_sub, trace_sub, trace_mul_comm Q P]
  linarith

omit [DecidableEq ι] in
lemma normSq_split (X Y : Matrix ι ι ℝ) :
    3 * normSq (X+Y) ≤ 4 * normSq X + 12 * normSq Y := by
  have h := normSq_nn (X - (3:ℝ) • Y)
  simp only [normSq, transpose_sub, transpose_add, transpose_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_sub,
    trace_smul, smul_eq_mul] at h ⊢
  linarith only [h]

lemma normSq_project (A : Matrix ι ι ℝ) (hp : Proj P) :
    normSq (A * P) + normSq (A * (1-P)) = normSq A := by
  unfold normSq
  rw [transpose_mul, hp.symm, ← Matrix.mul_assoc _ A P, Matrix.mul_assoc P Aᵀ A, hp.compress,
    transpose_mul, hp.compl.symm, ← Matrix.mul_assoc _ A (1-P), Matrix.mul_assoc (1-P) Aᵀ A,
    hp.compl.compress, ← trace_add, ← Matrix.add_mul,
    show P + (1 - P) = 1 by abel, Matrix.one_mul]

lemma normSq_gap (A : Matrix ι ι ℝ) (hp : Proj P) (hq : Proj Q)
    (h : (1-Q) * P * (1-Q) ≤ (1/64:ℝ) • (1-Q)) :
    normSq (A * (1-Q) * P) ≤ normSq A / 64 := by
  have ht := tr_mono (congr_le (h.trans
    (smul_le_smul_of_nonneg_left hq.compl.le_one (by norm_num))) A)
  rw [← normSq_trans, ← normSq_trans A, normSq, normSq, transpose_transpose,
    transpose_transpose, transpose_mul, transpose_mul, hp.symm, hq.compl.symm,
    ← Matrix.mul_assoc, Matrix.mul_assoc (A * (1-Q)) P P, hp.idem]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul] at ht
  simp only [Matrix.mul_assoc] at ht ⊢
  linarith only [ht]

omit [DecidableEq ι] in
lemma projected_trace (hp : Proj P) {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    normSq (P * X) = trace (X * X * P) := by
  rw [normSq, transpose_mul, hp.symm, hx, ← Matrix.mul_assoc, Matrix.mul_assoc X P P,
    hp.idem, trace_mul_cycle]

omit [DecidableEq ι] in
lemma difference_trace (hp : Proj P) (hq : Proj Q)
    {X : Matrix ι ι ℝ} (hx : Xᵀ = X) :
    normSq (X * (Q-P)) = trace (X * X * ((P-Q)*(P-Q))) := by
  rw [normSq, transpose_mul, hx, transpose_sub, hp.symm, hq.symm, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Q-P) X X, Matrix.mul_assoc (Q-P), trace_mul_comm,
    Matrix.mul_assoc, ← neg_sub P Q, neg_mul_neg]

lemma normSq_right {O : Matrix ι ι ℝ} (ho : O * Oᵀ = 1) (X : Matrix ι ι ℝ) :
    normSq (X * O) = normSq X := by
  rw [normSq, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Oᵀ Xᵀ X,
    trace_mul_cycle, ho, Matrix.one_mul, normSq]

/-- Abstract form of (38)–(40) using trace bounds for orthogonal tests. -/
theorem overlap (hp : Proj P) (hq : Proj Q) {X : Matrix ι ι ℝ} (hx : X.PosSemidef)
    (hg : (1-Q) * P * (1-Q) ≤ (1/64:ℝ) • (1-Q))
    (hc : normSq (X * (Q-P)) ≤ 33/32 * normSq (P * X))
    (ht : ∀ O : Matrix ι ι ℝ, O * Oᵀ = 1 →
      trace (P * (X * X) * (1-Q) * O)^2 ≤ 6/64 * normSq (P * X)^2) :
    normSq (P * X) / 5 ≤ normSq (P * X * Q) := by
  have hn := normSq_nn (P * X)
  have hh : 2 * normSq (off P X) ≤ 4/3 * normSq (P * X) := by
    apply off_bound hp hx
    intro O ho
    have h₁ := ht O ho
    have h₂ := trace_sq (P * X) (X * (Q-P) * O)
    rw [normSq_right ho] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hc hn)
    have h₄ : trace (P * (X * X) * (1-Q) * O) ≤ 31/100 * normSq (P * X) := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [h₁, sq_nonneg (normSq (P*X))]
    have h₅ : trace (P * X * (X * (Q-P) * O)) ≤ 102/100 * normSq (P * X) := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [h₃, sq_nonneg (normSq (P*X))]
    have he : off P (X*X) * O =
        P * (X * X) * (1-Q) * O + P * X * (X * (Q-P) * O) := by
      simp only [off, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [he, trace_add]
    linarith only [h₄,h₅,hn]
  have h₁ := normSq_project (P * X) hp
  have h₂ := normSq_gap (P * X) hp hq hg
  have h₃ := normSq_split (P * X * Q * P) (P * X * (1-Q) * P)
  rw [← Matrix.add_mul, ← Matrix.mul_add, show Q + (1-Q) = 1 by abel, Matrix.mul_one] at h₃
  unfold off at hh
  linarith only [hn,hh,h₁,h₂,h₃,hp.contract (P*X*Q)]

end
end SZC.Gram

/-! Song and Zhang, Lemma 3.10. Positivity and trace formulas for the weighted
Gaussian kernel and its joint law. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder Kronecker
noncomputable section
variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [Fintype d] [Fintype ι] [DecidableEq d] in
lemma blocks_sub (A B : ι → Matrix d d ℝ) :
    blocks A - blocks B = blocks fun i => A i - B i := by
  ext ⟨i,j⟩ ⟨x,y⟩
  by_cases h : i = x <;> simp [blocks, h]

omit [Fintype d] [Fintype ι] [DecidableEq d] in
lemma blocks_smul (r : ℝ) (A : ι → Matrix d d ℝ) :
    r • blocks A = blocks fun i => r • A i := by
  ext ⟨i,j⟩ ⟨x,y⟩
  by_cases h : i = x <;> simp [blocks, h]

lemma blocks_proj {P : ι → Matrix d d ℝ} (hp : ∀ i, Proj (P i)) :
    Proj (blocks P) := by
  exact ⟨by simp only [blocks_transpose, fun i => (hp i).symm],
    by simp only [blocks_mul, fun i => (hp i).idem]⟩

lemma blocks_le {A B : ι → Matrix d d ℝ} (h : ∀ i, A i ≤ B i) :
    blocks A ≤ blocks B := by
  rw [Matrix.le_iff, blocks_sub]
  have he : blocks (fun i => B i - A i) =
      ∑ i, (sel (d := d) i)ᵀ * (B i - A i) * sel (d := d) i := by
    classical
    ext ⟨i,j⟩ ⟨x,y⟩
    by_cases hi : i = x
    · subst x
      simp [blocks, Matrix.sum_apply, Matrix.mul_apply, sel, ite_mul, mul_ite, ite_and]
    · simp [blocks, Matrix.sum_apply, Matrix.mul_apply, sel, ite_mul, mul_ite, ite_and, hi, Ne.symm hi]
  rw [he, ← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun i _ => by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.le_iff.mp (h i)).conjTranspose_mul_mul_same (sel (d := d) i)).nonneg

lemma lift_on (K : Matrix ι ι ℝ) (P : ι → Matrix d d ℝ) (i x : ι) (j y : d) :
    (liftKernel d K * blocks P) (i,j) (x,y) = K i x * P x j y := by
  rw [← mul_sel x (liftKernel d K * blocks P) (i,j) y, Matrix.mul_assoc, col_blocks,
    ← Matrix.mul_assoc, Matrix.mul_apply]
  simp only [mul_sel, liftKernel, Matrix.kronecker_apply, Matrix.one_apply]
  simp

lemma lift_trace {K : Matrix ι ι ℝ} {μ : ι → ℝ} (h : ∀ i, K i i = μ i)
    (P : ι → Matrix d d ℝ) :
    trace (liftKernel d K * blocks P) = rankCost μ P := by
  simp only [trace, diag_apply, Fintype.sum_prod_type, lift_on, h, rankCost, mul_sum]

lemma lift_sum {K : Matrix ι ι ℝ} (h : Kᵀ = K)
    (P Q : ι → Matrix d d ℝ) :
    trace (liftKernel d K * blocks Q * (liftKernel d K * blocks P)) =
      ∑ i, ∑ x, K i x ^ 2 * trace (P i * Q x) := by
  simp only [trace, diag_apply, Matrix.mul_apply (M := liftKernel d K * blocks Q),
    Fintype.sum_prod_type, lift_on]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hs : K x i = K i x := congrArg (fun M : Matrix ι ι ℝ => M i x) h
  rw [sum_comm]
  simp only [hs, Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype ι] [Fintype d] [DecidableEq ι] in
lemma lift_symm {K : Matrix ι ι ℝ} (h : Kᵀ = K) :
    (liftKernel d K)ᵀ = liftKernel d K := by
  ext ⟨i,j⟩ ⟨x,y⟩
  simp only [transpose_apply, liftKernel, Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  rw [show K x i = K i x from congrArg (fun M : Matrix ι ι ℝ => M i x) h]

lemma projected_joint {P Q : ι → Matrix d d ℝ} (hp : ∀ i, Proj (P i)) (hq : ∀ i, Proj (Q i))
    {K : Matrix ι ι ℝ} (h : Kᵀ = K) :
    normSq (blocks P * liftKernel d K * blocks Q) =
      ∑ i, ∑ x, K i x ^ 2 * trace (P i * Q x) := by
  rw [normSq, transpose_mul, transpose_mul, (blocks_proj hp).symm, (blocks_proj hq).symm,
    lift_symm h, ← Matrix.mul_assoc _ (blocks P * _) _, Matrix.mul_assoc (blocks Q),
    (blocks_proj hq).compress]
  rw [← Matrix.mul_assoc _ (blocks P) (liftKernel d K),
    Matrix.mul_assoc (liftKernel d K) (blocks P) (blocks P), (blocks_proj hp).idem,
    ← Matrix.mul_assoc _ _ (liftKernel d K), trace_mul_cycle]
  exact lift_sum h P Q

omit [Fintype d] [DecidableEq d] in
lemma weighted_pos {K : Matrix ι ι ℝ} (hk : K.PosSemidef) (μ : ι → ℝ) :
    (weighted μ K).PosSemidef := by
  convert hk.mul_mul_conjTranspose_same (diagonal fun i => Real.sqrt (μ i)) using 1
  ext i j
  simp only [weighted, Matrix.of_apply, conjTranspose_eq_transpose_of_trivial,
    diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

end
end SZC.Gram

/-! The overlap estimate of Lemma 3.10 at two consecutive scales. -/
namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder Kronecker
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

lemma gap_total {P Q : ι → Matrix d d ℝ} (hp : ∀ i, Proj (P i)) (hq : ∀ i, Proj (Q i))
    (h : ∀ i, (1-Q i) * P i * (1-Q i) ≤ (1/64:ℝ) • (1-Q i))
    {K : Matrix ι ι ℝ} {μ : ι → ℝ} (hm : ∀ i, 0 ≤ μ i) (hk : ∀ i, K i i = μ i)
    (hr : rankCost μ Q ≤ 2 * rankCost μ P) :
    trace (liftKernel d K * ((blocks P - blocks Q) * (blocks P - blocks Q))) ≤
      33/32 * rankCost μ P := by
  rw [blocks_sub, blocks_mul, lift_trace hk]
  have he : rankCost μ (fun i => (P i - Q i) * (P i - Q i)) ≤
      rankCost μ Q - rankCost μ P + 2 * (rankCost μ P / 64) := by
    simp only [rankCost, ← sum_sub_distrib, sum_div, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left ((hp i).gap_trace (hq i) (h i)) (hm i)).trans_eq ?_
    ring
  linarith only [he,hr]

lemma kernel_overlap (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    {P Q : ι → Matrix d d ℝ} (hp : ∀ i, Proj (P i)) (hq : ∀ i, Proj (Q i))
    (h : ∀ i, (1-Q i) * P i * (1-Q i) ≤ (1/64:ℝ) • (1-Q i))
    (hr : rankCost μ Q ≤ 2 * rankCost μ P)
    {K : Matrix ι ι ℝ} (hk : ∀ i, K i i = μ i)
    (ht : ∀ O : Matrix (ι × d) (ι × d) ℝ, O * Oᵀ = 1 →
      trace (blocks P * liftKernel d K * (1-blocks Q) * O)^2 ≤ 6/64 * (rankCost μ P)^2)
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef) (hrk : R * R = K) :
    rankCost μ P / 5 ≤ ∑ i, ∑ x, R i x ^ 2 * trace (P i * Q x) := by
  have hs : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have he : liftKernel d R * liftKernel d R = liftKernel d K := by
    rw [liftKernel, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hrk, liftKernel]
  have hp' := blocks_proj hp
  have hq' := blocks_proj hq
  have hx : (liftKernel d R).PosSemidef := hR.kronecker Matrix.PosSemidef.one
  rw [← projected_joint hp hq hs, ← lift_trace hk, ← he, ← projected_trace hp' (lift_symm hs)]
  apply overlap hp' hq' hx
  · rw [blocks_compl, blocks_mul, blocks_mul, blocks_smul]
    exact blocks_le h
  · rw [difference_trace hp' hq' (lift_symm hs), projected_trace hp' (lift_symm hs), he,
      lift_trace hk]
    exact gap_total hp hq h hm hk hr
  · rw [projected_trace hp' (lift_symm hs), he, lift_trace hk]
    exact ht

theorem adjacent {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {Z : Matrix ι d ℝ} (hz : Function.Injective Z) (S : Matrix ι d ℝ) (U : Matrix d d ℝ)
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    {P Q : ι → Matrix d d ℝ} (hp : ∀ i, Proj (P i)) (hq : ∀ i, Proj (Q i))
    {r : ℝ} (hr : 0 < r) (h₁ : ∀ i, r^2 • P i ≤ scaleForm a Z S U i)
    (h₂ : ∀ i, (1-Q i) * scaleForm b Z S U i * (1-Q i) ≤ (r/8)^2 • (1-Q i))
    (h₃ : rankCost μ Q ≤ 2 * rankCost μ P)
    (h₄ : residual μ (scaleForm b Z S U) (fun x => 1-Q x) ≤ 6 * (r/8)^2 * rankCost μ P)
    {R : Matrix ι ι ℝ} (hR : R.PosSemidef)
    (he : R * R = weighted μ (gauss (factorScale a b) Z)) :
    rankCost μ P / 5 ≤ ∑ i, ∑ x, R i x ^ 2 * trace (P i * Q x) := by
  refine kernel_overlap μ hm hp hq ?_ h₃ ?_ ?_ hR he
  · intro i
    have ht : scaleForm a Z S U i ≤ scaleForm b Z S U i :=
      cong (Jgram_antitone hb hab.le hz S i) U
    exact (hp i).gap (hq i) hr ht (h₁ i) (h₂ i)
  · intro i
    simp [weighted, gauss_diag, Real.mul_self_sqrt (hm i)]
  · intro O ho
    have hn : 0 ≤ rankCost μ P :=
      sum_nonneg fun i _ => mul_nonneg (hm i) (hp i).psd.trace_nonneg
    rw [blocks_compl]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    refine (transfer hb hab hz S U μ hm P (fun i => 1-Q i)
      (fun i => (hp i).sq) h₁ O ho).trans ?_
    exact (mul_le_mul_of_nonneg_left h₄ hn).trans_eq (by ring)

end
end SZC.Gram

/-! Finite spectral threshold projections and the local log determinant
in Song and Zhang, Lemmas 3.10 and 3.11. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {d : Type*} [Fintype d] [DecidableEq d]

structure Pick (A : Matrix d d ℝ) (r : ℝ) (P : Matrix d d ℝ) : Prop where
  proj : Proj P
  lower : r^2 • P ≤ A
  low : (1-P) * A * (1-P) ≤ r^2 • (1-P)
  small : (1-P) * A * (1-P) ≤ A

def bill (r : ℝ) (A : Matrix d d ℝ) : ℝ :=
  Real.log (Matrix.det (1 + (r^2)⁻¹ • A))

lemma spec_smul (U : Matrix d d ℝ) (v : d → ℝ) (r : ℝ) :
    r • spec U v = spec U (fun i => r * v i) := by
  change _ = spec U (r • v)
  simp only [spec, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma spec_add (U : Matrix d d ℝ) (v w : d → ℝ) :
    spec U v + spec U w = spec U (fun i => v i + w i) := by
  simp only [spec, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]

lemma spec_sub (U : Matrix d d ℝ) (v w : d → ℝ) :
    spec U v - spec U w = spec U (fun i => v i - w i) := by
  simp only [spec, ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma spec_trace {U : Matrix d d ℝ} (hu : Uᵀ * U = 1) (v : d → ℝ) :
    trace (spec U v) = ∑ i, v i := by
  rw [spec, trace_mul_cycle, hu, Matrix.one_mul, trace_diagonal]

lemma spec_det {U : Matrix d d ℝ} (hu : Uᵀ * U = 1) (v : d → ℝ) :
    (spec U v).det = ∏ i, v i := by
  have he := congrArg Matrix.det hu
  rw [det_mul, det_one] at he
  rw [spec, det_mul, det_mul, mul_comm _ (det Uᵀ), ← mul_assoc, he, one_mul, det_diagonal]

lemma spec_mono {U : Matrix d d ℝ} (hu : Uᵀ * U = 1) {v w : d → ℝ}
    (h : spec U v ≤ spec U w) (i : d) : v i ≤ w i := by
  have he := cong h U
  simp only [spec, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc _ Uᵀ U,
    Matrix.mul_one] at he
  simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_nonneg] using
    (Matrix.le_iff.mp he).diag_nonneg (i := i)

def threshold (r x : ℝ) : ℝ := if r^2 ≤ x then 1 else 0

lemma threshold_bill {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (h : x ≤ 4) :
    Real.log 2 * threshold r x ≤ Real.log (1+(r^2)⁻¹ * x) ∧
    Real.log (1+(r^2)⁻¹ * x) ≤ Real.log (1+(r^2)⁻¹ * 4) * threshold r x +
      (r^2)⁻¹ * ((1-threshold r x)*x*(1-threshold r x)) := by
  by_cases he : r^2 ≤ x
  · simp only [threshold, ite_eq_left he, mul_one, sub_self, zero_mul, mul_zero, add_zero]
    have hh := (mul_le_mul_of_nonneg_left he (show 0 ≤ (r^2)⁻¹ by positivity))
    rw [inv_mul_cancel₀ (by positivity)] at hh
    exact ⟨Real.log_le_log (by norm_num) (by linarith), Real.log_le_log (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _)⟩
  · simp only [threshold, ite_eq_right he, mul_zero, sub_zero, one_mul, mul_one, zero_add]
    refine ⟨Real.log_nonneg (le_add_of_nonneg_right (by positivity)), ?_⟩
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+(r^2)⁻¹ * x by positivity)]

theorem pick_exists {A : Matrix d d ℝ} (ha : A.PosSemidef) (hu : A ≤ (4:ℝ) • 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ P : Matrix d d ℝ, Pick A r P ∧
      (P ≠ 0 → 1 ≤ trace P) ∧
      Real.log 2 * trace P ≤ bill r A ∧
      bill r A ≤ Real.log (1+(r^2)⁻¹ * 4) * trace P +
        (r^2)⁻¹ * trace ((1-P)*A*(1-P)) := by
  obtain ⟨U,v,hU,e⟩ := diagonalize ha.isHermitian
  have hv (i : d) : 0 ≤ v i := by
    have h : spec U (fun _ => 0) ≤ spec U v := by
      simpa only [spec, diagonal_zero, Matrix.mul_zero, Matrix.zero_mul] using
        (e ▸ ha.nonneg : 0 ≤ spec U v)
    exact spec_mono hU h i
  have hd (i : d) : v i ≤ 4 := by
    have h : spec U v ≤ (4:ℝ) • spec U (fun _ => 1) := by rw [← e, spec_one hU]; exact hu
    rw [spec_smul] at h
    simpa only [mul_one] using spec_mono hU h i
  let p := fun i => threshold r (v i)
  have eq : 1 - spec U p = spec U (fun i => 1 - p i) := by
    rw [← spec_sub, spec_one hU]
  have hb : bill r A = ∑ i, Real.log (1+(r^2)⁻¹ * v i) := by
    rw [bill, e, ← spec_one hU, spec_smul, spec_add, spec_det hU, Real.log_prod]
    exact fun i _ => ne_of_gt (by have := hv i; positivity)
  refine ⟨spec U p, ?_, ?_, ?_, ?_⟩
  · rw [e]
    constructor
    · refine ⟨spec_trans U p, ?_⟩
      rw [spec_mul hU]
      congr 1
      funext i
      dsimp [p, threshold]
      split <;> norm_num
    · rw [spec_smul]
      exact spec_le _ fun i => by dsimp [p, threshold]; split <;> nlinarith [hv i]
    · rw [eq, spec_smul, spec_mul hU, spec_mul hU]
      exact spec_le _ fun i => by dsimp [p, threshold]; split <;> nlinarith [hv i]
    · rw [eq, spec_mul hU, spec_mul hU]
      exact spec_le _ fun i => by dsimp [p, threshold]; split <;> nlinarith [hv i]
  · intro hn
    have hex : ∃ i, r^2 ≤ v i := by
      by_contra! h
      exact hn (by simp [spec, p, threshold, fun i => not_le.mpr (h i)])
    obtain ⟨i,hi⟩ := hex
    rw [spec_trace hU]
    refine le_trans ?_ (single_le_sum (f := p) (fun k _ => ?_) (mem_univ i))
    · simp [p, threshold, hi]
    · dsimp [p, threshold]; split <;> norm_num
  · rw [hb, spec_trace hU, mul_sum]
    exact sum_le_sum fun i _ => (threshold_bill hr (hv i) (hd i)).1
  · rw [hb, e, eq, spec_mul hU, spec_mul hU, spec_trace hU, spec_trace hU,
      mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (threshold_bill hr (hv i) (hd i)).2

lemma inv_mono_one {A B : Matrix d d ℝ} (ha : 1 ≤ A) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have ha' := Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp ha)
  have hb' := Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp (ha.trans h))
  rw [show 1 + (A-1) = A by abel] at ha'
  rw [show 1 + (B-1) = B by abel] at hb'
  simpa only [transpose_one, Matrix.mul_one, Matrix.one_mul] using
    inverse_comparison ha' hb' (A := 1) (by simpa using h)

lemma Proj.inv_half {P A : Matrix d d ℝ} (hp : Proj P) (h : P ≤ A) :
    (1/2:ℝ) • P ≤ 1 - (1 + A)⁻¹ := by
  have hh := inv_mono_one (show 1 ≤ 1 + P from le_add_of_nonneg_right hp.psd.nonneg)
    (add_le_add_right h 1)
  have he : (1 + P)⁻¹ = 1 - (1/2:ℝ) • P := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul, hp.idem,
      ← two_smul ℝ P, smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]
    abel
  rw [he] at hh
  exact le_sub_comm.mp hh

lemma Pick.half {P A : Matrix d d ℝ} {r : ℝ} (hp : Pick A r P) (hr : 0 < r) :
    (1/2:ℝ) • P ≤ 1 - (1 + (r^2)⁻¹ • A)⁻¹ := by
  apply hp.proj.inv_half
  simpa only [smul_smul, inv_mul_cancel₀ (by positivity : r^2 ≠ 0), one_smul] using
    smul_le_smul_of_nonneg_left hp.lower (show 0 ≤ (r^2)⁻¹ by positivity)

end
end SZC.Gram

/-! The scales and matrix inequalities needed for Lemma 3.10. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

def levels (d : ℕ) := Nat.clog 2 (4*d)
def level (t : ℝ) (L j : ℕ) := t * (2 - (j:ℝ)/L)
def cut (d j : ℕ) : ℝ := 1 / (16 * (d:ℝ) * 8^j)

lemma levels_pos {d : ℕ} (hd : 0 < d) : 0 < levels d :=
  Nat.clog_pos (by decide) (by omega)

lemma levels_scale (d : ℕ) : 4 * (d:ℝ) ≤ (2:ℝ) ^ levels d := by
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (4*d)

lemma levels_upper {d : ℕ} (hd : 0 < d) : 2 ^ levels d < 8 * (d:ℝ) := by
  have he : (2:ℕ) ^ (levels d).pred < 4 * d := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hj : (2:ℕ) ^ levels d < 8 * d := by
    rw [← Nat.succ_pred_eq_of_pos (levels_pos hd), pow_succ]
    omega
  exact_mod_cast hj

lemma cut_pos {d : ℕ} (hd : 0 < d) (j : ℕ) : 0 < cut d j := by
  unfold cut
  positivity

lemma cut_succ (d j : ℕ) : cut d (j+1) = cut d j / 8 := by
  unfold cut
  rw [pow_succ, ← mul_assoc, div_mul_eq_div_div]

lemma cut_anti {d : ℕ} (hd : 0 < d) : Antitone (cut d) := by
  refine antitone_nat_of_succ_le fun j => ?_
  rw [cut_succ]
  linarith only [cut_pos hd j]

lemma cut_inv {d : ℕ} (hd : 0 < d) : (cut d (levels d))⁻¹ ≤ 2^13 * (d:ℝ)^4 := by
  rw [cut, one_div, inv_inv, show (8:ℝ) = 2^3 by norm_num, ← pow_mul, Nat.mul_comm,
    pow_mul]
  have he := pow_le_pow_left₀ (by positivity) (levels_upper hd).le 3
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 16 * (d:ℝ) by positivity)).trans_eq (by ring)

lemma level_ge {t : ℝ} (ht : 0 ≤ t) {j L : ℕ} (hj : j ≤ L) : t ≤ level t L j := by
  have hv : (j:ℝ)/L ≤ 1 := by
    by_cases h : L = 0
    · simp [h]
    · exact (div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr (by rw [one_mul]; exact_mod_cast hj)
  exact le_mul_of_one_le_right ht (by linarith)

lemma level_succ {t : ℝ} (ht : 0 < t) {j L : ℕ} (hj : j < L) :
    level t L (j+1) < level t L j := by
  have hc : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  unfold level
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (div_lt_div_of_pos_right
    (by exact_mod_cast Nat.lt_succ_self j) hc) _) ht

lemma factorScale_pos {t : ℝ} (ht : 0 < t) {j L : ℕ} (hj : j < L) :
    0 < factorScale (level t L j) (level t L (j+1)) := by
  have hb := ht.trans_le (level_ge ht.le hj)
  have ha := level_succ ht hj
  exact div_pos (mul_pos (hb.trans ha) hb) (sub_pos.mpr ha)

lemma factorScale_le {t : ℝ} (ht : 0 < t) {j L : ℕ} (hj : j < L) :
    factorScale (level t L j) (level t L (j+1)) ≤ 4*t*L := by
  have ha := level_succ ht hj
  have hb := ht.trans_le (level_ge ht.le hj)
  have h₁ : level t L j ≤ 2*t := by
    unfold level
    nlinarith only [mul_nonneg ht.le (show 0 ≤ (j:ℝ)/L by positivity)]
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he : level t L j - level t L (j+1) = t/L := by
    unfold level
    push_cast
    ring
  apply (div_le_iff₀ (sub_pos.mpr ha)).mpr
  rw [he, mul_assoc, mul_div_cancel₀ _ hL.ne']
  exact (mul_le_mul h₁ (ha.le.trans h₁) hb.le (by positivity)).trans_eq (by ring)

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

def metric (D : Matrix d d ℝ) := (CFC.sqrt D)⁻¹

def form (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (D : Matrix d d ℝ) (j : ℕ) (i : ι) :=
  scaleForm (level t L j) Z S (metric D) i

def potential (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (μ : ι → ℝ) (D : Matrix d d ℝ) : ℝ :=
  ∑ j ∈ range (L+1), (2^j:ℝ)⁻¹ * (∑ i, μ i * bill (cut (Fintype.card d) j) (form t L Z S D j i))

omit [Fintype ι] [DecidableEq ι] in
lemma inv_sq_order {W : Matrix d d ℝ} (hw : W.PosDef) (h : 1 ≤ W * W) :
    W⁻¹ * W⁻¹ ≤ 1 := by
  have hh := inv_mono_one le_rfl h
  rw [inv_one] at hh
  let _ := hw.isUnit.invertible
  have he : (W * W)⁻¹ = W⁻¹ * W⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc W W W⁻¹, Matrix.mul_inv_of_invertible,
      Matrix.mul_one, Matrix.mul_inv_of_invertible]
  rwa [he] at hh

omit [Fintype ι] [DecidableEq ι] in
lemma metric_le {D : Matrix d d ℝ} (hd : 1 ≤ D) : (metric D)ᵀ * metric D ≤ 1 := by
  have hd' := Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp hd)
  rw [show 1 + (D - 1) = D by abel] at hd'
  have hs : CFC.sqrt D * CFC.sqrt D = D := by rw [← sq, CFC.sq_sqrt D hd'.posSemidef.nonneg]
  have hu : (CFC.sqrt D).PosDef := by
    apply (CFC.sqrt_nonneg D).posSemidef.posDef_iff_isUnit.mpr
    exact isUnit_of_mul_isUnit_left (hs.symm ▸ hd'.isUnit)
  have he : (metric D)ᵀ = metric D := by
    simpa only [metric, conjTranspose_eq_transpose_of_trivial] using hu.inv.isHermitian.eq
  rw [he]
  exact inv_sq_order hu (hs.symm ▸ hd)

omit [Fintype ι] [DecidableEq ι] in
lemma row_le_one {v : d → ℝ} (hv : v ⬝ᵥ v = 1) : vecMulVec v v ≤ 1 := by
  have h : Proj (vecMulVec v v) := by
    refine ⟨transpose_vecMulVec v v, ?_⟩
    simp [vecMulVec_mul_vecMulVec, hv]
  exact h.le_one

omit [DecidableEq d] in
lemma scaleForm_psd {t : ℝ} (ht : 0 < t) {Z : Matrix ι d ℝ} (hz : Function.Injective Z)
    (S : Matrix ι d ℝ) (U : Matrix d d ℝ) (i : ι) : (scaleForm t Z S U i).PosSemidef := by
  simpa only [scaleForm, conjTranspose_eq_transpose_of_trivial] using
    (Jgram_psd ht hz S i).conjTranspose_mul_mul_same U

lemma scaleForm_bound {t : ℝ} (ht : 1 ≤ t) {S : Matrix ι d ℝ} {W D : Matrix d d ℝ}
    (hs : Function.Injective S) (hw : W.PosDef) (hw' : 1 ≤ W * W)
    (hd : 1 ≤ D) (i : ι) (hi : S i ⬝ᵥ S i = 1) :
    scaleForm t (points S W) S (metric D) i ≤ (4:ℝ) • 1 := by
  have ht' : 0 < t := by linarith
  have hq : Jgram t (points S W) S i ≤ (4:ℝ) • 1 := by
    refine (Jgram_upper ht' hs hw i).trans ?_
    refine (add_le_add (row_le_one hi)
      (smul_le_smul_of_nonneg_left (inv_sq_order hw hw') (by positivity))).trans ?_
    rw [← one_smul ℝ (1 : Matrix d d ℝ), smul_smul, smul_smul, ← add_smul, mul_one, mul_one]
    exact smul_le_smul_of_nonneg_right (by field_simp; linarith) Matrix.PosSemidef.one.nonneg
  have he := cong hq (metric D)
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at he
  exact he.trans (smul_le_smul_of_nonneg_left (metric_le hd) (by norm_num))

end
end SZC.Gram

/-!
The discarded squared singular values in (24) and (25). Instead of sorting
the singular values into dyadic bins, split the residual trace against the
projection at the next scale.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

omit [Fintype ι] [DecidableEq ι] in
lemma Pick.tail {A B P Q : Matrix d d ℝ} {r : ℝ} (hp : Pick A r P)
    (hq : Proj Q) (h : A ≤ B) :
    trace ((1-P)ᵀ * A * (1-P)) ≤ r^2 * trace Q + trace ((1-Q)ᵀ * B * (1-Q)) := by
  let E := (1-P) * A * (1-P)
  have he : trace E = trace (E * Q) + trace (E * (1-Q)) := by
    rw [← trace_add, ← Matrix.mul_add, show Q + (1-Q) = 1 by abel, Matrix.mul_one]
  rw [hp.proj.compl.symm, hq.compl.symm, he, hq.compl.compress, trace_mul_comm (1-Q)]
  refine add_le_add ?_ (trace_mono_mul (hp.small.trans h) hq.compl.psd)
  have hh := hp.low.trans
    (smul_le_smul_of_nonneg_left hp.proj.compl.le_one (sq_nonneg r))
  simpa only [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] using
    trace_mono_mul hh hq.psd

omit [Fintype ι] [DecidableEq ι] in
lemma Pick.mass {A P : Matrix d d ℝ} {r : ℝ} (hp : Pick A r P) :
    trace ((1-P)ᵀ * A * (1-P)) ≤ r^2 * Fintype.card d := by
  rw [hp.proj.compl.symm]
  simpa only [trace_smul, smul_eq_mul, trace_one] using tr_mono
    (hp.low.trans (smul_le_smul_of_nonneg_left hp.proj.compl.le_one (sq_nonneg r)))

omit [DecidableEq ι] in
lemma tail_step {A B P Q : ι → Matrix d d ℝ} {r : ℝ}
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i) (hp : ∀ i, Pick (A i) r (P i))
    (hq : ∀ i, Proj (Q i)) (h : ∀ i, A i ≤ B i) :
    residual μ A (fun i => 1-P i) ≤ r^2 * rankCost μ Q + residual μ B (fun i => 1-Q i) := by
  rw [residual, residual, rankCost, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left ((hp i).tail (hq i) (h i)) (hm i)).trans_eq (by ring)

omit [DecidableEq ι] in
lemma tail_max {A P : ι → Matrix d d ℝ} {r : ℝ}
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i) (hm' : ∑ i, μ i = 1)
    (hp : ∀ i, Pick (A i) r (P i)) :
    residual μ A (fun i => 1-P i) ≤ r^2 * Fintype.card d := by
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i).mass (hm i)) ?_
  rw [← sum_mul, hm', one_mul]

omit [DecidableEq ι] in
lemma rank_max {P : ι → Matrix d d ℝ}
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i) (hm' : ∑ i, μ i = 1) (hp : ∀ i, Proj (P i)) :
    rankCost μ P ≤ Fintype.card d := by
  refine le_trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (tr_mono (hp i).le_one) (hm i)) ?_
  rw [← sum_mul, hm', one_mul, trace_one]

omit [DecidableEq ι] [DecidableEq d] in
lemma rank_lower {P : ι → Matrix d d ℝ} (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (hm' : ∑ i, μ i = 1) (hp : ∀ i, P i ≠ 0 → 1 ≤ trace (P i))
    (h : ∑ i ∈ univ.filter (fun i => P i = 0), μ i < 1/2) :
    1/2 < rankCost μ P := by
  classical
  have hh := sum_filter_add_sum_filter_not univ (fun i => P i = 0) μ
  have he : ∑ i ∈ univ.filter (fun i => ¬ P i = 0), μ i ≤ rankCost μ P := by
    rw [sum_filter, rankCost]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : P i = 0
    · simp [hi]
    · simpa only [hi, ne_eq, not_false_eq_true, ite_true] using
        le_mul_of_one_le_right (hm i) (hp i hi)
  linarith only [h,hh,hm',he]

def weightedTail (μ : ι → ℝ) (A P : ℕ → ι → Matrix d d ℝ) (j : ℕ) :=
  (2^j:ℝ)⁻¹ * ((cut (Fintype.card d) j ^ 2)⁻¹ *
    residual μ (A j) (fun i => 1-P j i))

omit [DecidableEq ι] in
lemma tail_last {A P : ℕ → ι → Matrix d d ℝ}
    (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i) (hm' : ∑ i, μ i = 1)
    (hd : 0 < Fintype.card d) {L : ℕ} (hs : 4 * (Fintype.card d : ℝ) ≤ (2:ℝ)^L)
    (hp : ∀ i, Pick (A L i) (cut (Fintype.card d) L) (P L i)) :
    weightedTail μ A P L ≤ 1/4 := by
  have hc := cut_pos hd L
  rw [weightedTail, inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact (tail_max μ hm hm' hp).trans
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

omit [DecidableEq ι] in
lemma weight_step {A P : ℕ → ι → Matrix d d ℝ} (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (hd : 0 < Fintype.card d) {j : ℕ}
    (hp : ∀ i, Pick (A j i) (cut (Fintype.card d) j) (P j i))
    (hq : ∀ i, Proj (P (j+1) i)) (h : ∀ i, A j i ≤ A (j+1) i)
    {R : ℝ} (hr : (2^(j+1):ℝ)⁻¹ * rankCost μ (P (j+1)) ≤ R) :
    weightedTail μ A P j ≤ 2*R + weightedTail μ A P (j+1) / 32 := by
  have hh := tail_step μ hm hp hq h
  have hc := cut_pos hd j
  rw [weightedTail, weightedTail, cut_succ, pow_succ]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine hh.trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

lemma tail_each {L : ℕ} {r : ℝ} {s : ℕ → ℝ} (hr : 0 ≤ r)
    (hL : s L ≤ 1/4) (h : ∀ j < L, s j ≤ 2*r + s (j+1) / 32) :
    ∀ j ≤ L, s j ≤ 5/2 * r + 1/4 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => linarith
  | of_succ i hi ih => linarith only [hr, ih, h i hi]

lemma tail_sum {L : ℕ} {r : ℝ} {s : ℕ → ℝ} (hr : 0 ≤ r)
    (h₀ : 0 ≤ s 0) (hL : s L ≤ 1/4) (h : ∀ j < L, s j ≤ 2*r + s (j+1) / 32) :
    ∑ j ∈ range (L+1), s j ≤ 3 * ((L:ℝ)+1)*r + 1 := by
  have hh := sum_le_sum (s := range L) (fun j hj => h j (mem_range.mp hj))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div] at hh
  have he := sum_range_succ' s L
  rw [sum_range_succ] at he ⊢
  nlinarith only [hh,he,hr,h₀,hL,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hr]

end
end SZC.Gram

/-! Maximization over the scales and the estimate for the weighted potential. -/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

def discounted (μ : ι → ℝ) (P : ℕ → ι → Matrix d d ℝ) (j : ℕ) :=
  (2^j:ℝ)⁻¹ * rankCost μ (P j)

def logCap (d L : ℕ) := Real.log (1 + (cut d L ^ 2)⁻¹ * 4)

structure Selection (t : ℝ) (L : ℕ) (Z S : Matrix ι d ℝ) (μ : ι → ℝ) (D : Matrix d d ℝ)
    (P : ℕ → ι → Matrix d d ℝ) (j : ℕ) : Prop where
  picks : ∀ k ≤ L, ∀ i, Pick (form t L Z S D k i) (cut (Fintype.card d) k) (P k i)
  le : j ≤ L
  max : ∀ k ≤ L, discounted μ P k ≤ discounted μ P j
  lower : Real.log 2 * discounted μ P j ≤ potential t L Z S μ D
  upper : potential t L Z S μ D ≤
    (L+1:ℝ) * (logCap (Fintype.card d) L + 3) * discounted μ P j + 1
  next : (∑ i ∈ univ.filter (fun i => P 0 i = 0), μ i) < 1/2 →
    1/2 < discounted μ P j ∧ j < L ∧
    ∀ R : Matrix ι ι ℝ, R.PosSemidef →
      R * R = weighted μ (gauss (factorScale (level t L j) (level t L (j+1))) Z) →
      rankCost μ (P j) / 5 ≤ ∑ i, ∑ x, R i x ^ 2 * trace (P j i * P (j+1) x)

omit [DecidableEq ι] [DecidableEq d] in
lemma discount_nonneg {P : ℕ → ι → Matrix d d ℝ} {j : ℕ} {μ : ι → ℝ}
    (hm : ∀ i, 0 ≤ μ i) (hp : ∀ i, Proj (P j i)) : 0 ≤ discounted μ P j :=
  mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (hm i) (hp i).psd.trace_nonneg)

omit [DecidableEq ι] [DecidableEq d] in
lemma discount_step {P : ℕ → ι → Matrix d d ℝ} {j : ℕ} {μ : ι → ℝ}
    (h : discounted μ P (j+1) ≤ discounted μ P j) :
    rankCost μ (P (j+1)) ≤ 2 * rankCost μ (P j) := by
  rw [discounted, discounted, pow_succ, inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by field_simp)

omit [DecidableEq ι] in
lemma tail_of_discount {P : ℕ → ι → Matrix d d ℝ} {j : ℕ} {μ : ι → ℝ}
    {A : ℕ → ι → Matrix d d ℝ} (hd : 0 < Fintype.card d)
    (hx : 1/2 < discounted μ P j)
    (h : weightedTail μ A P (j+1) ≤ 5/2 * discounted μ P j + 1/4) :
    residual μ (A (j+1)) (fun x => 1-P (j+1) x) ≤
      6 * (cut (Fintype.card d) j / 8)^2 * rankCost μ (P j) := by
  have hh : weightedTail μ A P (j+1) ≤ 3 * discounted μ P j := by linarith
  have hc := cut_pos hd j
  rw [weightedTail, discounted, cut_succ, pow_succ,
    inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)] at hh
  exact hh.trans_eq (by field_simp; ring)

lemma logCap_mono {d i j : ℕ} (hd : 0 < d) (h : i ≤ j) :
    logCap d i ≤ logCap d j := by
  have hi := cut_pos hd i
  have hj := cut_pos hd j
  refine Real.log_le_log (by positivity) (add_le_add_right
    (mul_le_mul_of_nonneg_right ?_ (by norm_num)) _)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hj.le (cut_anti hd h) 2)

omit [DecidableEq ι] in
lemma cost_sum (μ : ι → ℝ) (hm : ∀ i, 0 ≤ μ i)
    (A P : ℕ → ι → Matrix d d ℝ) (j : ℕ)
    (hp : ∀ i, Proj (P j i))
    (hl : ∀ i, Real.log 2 * trace (P j i) ≤ bill (cut (Fintype.card d) j) (A j i))
    (hu : ∀ i, bill (cut (Fintype.card d) j) (A j i) ≤ logCap (Fintype.card d) j *
      trace (P j i) + (cut (Fintype.card d) j ^ 2)⁻¹ *
        trace ((1-P j i)*A j i*(1-P j i))) :
    let b := (2^j:ℝ)⁻¹ * ∑ i, μ i * bill (cut (Fintype.card d) j) (A j i)
    Real.log 2 * discounted μ P j ≤ b ∧
      b ≤ logCap (Fintype.card d) j * discounted μ P j + weightedTail μ A P j := by
  dsimp only [discounted, rankCost, weightedTail, residual]
  constructor
  · rw [mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl i) (hm i)
  · rw [mul_left_comm (logCap _ _), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    rw [(hp i).compl.symm]
    exact (mul_le_mul_of_nonneg_left (hu i) (hm i)).trans_eq (by ring)

lemma bound_total {b r s : ℕ → ℝ} {j L : ℕ} {c : ℝ}
    (hj : j ≤ L) (hr : ∀ i ≤ L, 0 ≤ r i)
    (hlo : ∀ i ≤ L, Real.log 2 * r i ≤ b i)
    (hhi : ∀ i ≤ L, b i ≤ c * r j + s i)
    (hs : ∑ i ∈ range (L+1), s i ≤ 3 * (L+1:ℝ) * r j + 1) :
    Real.log 2 * r j ≤ ∑ i ∈ range (L+1), b i ∧
    ∑ i ∈ range (L+1), b i ≤ (L+1:ℝ) * (c+3) * r j + 1 := by
  constructor
  · refine (hlo j hj).trans (single_le_sum ?_ (mem_range.mpr (Nat.lt_succ_of_le hj)))
    intro i hi
    have he := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (mul_nonneg (Real.log_nonneg (by norm_num)) (hr i he)).trans (hlo i he)
  · have h := sum_le_sum (s := range (L+1)) fun i hi =>
      hhi i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    linarith only [h,hs]

end
end SZC.Gram

/-!
Song and Zhang, Lemma 3.10. The choices are made on the original point
list, and are valid for every row of the list, including rows of mass zero.
-/

namespace SZC.Gram
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

theorem select_aux (t : ℝ) (ht : 1 ≤ t) (μ : ι → ℝ)
    (hm : ∀ i, 0 ≤ μ i) (hm' : ∑ i, μ i = 1)
    (Z S : Matrix ι d ℝ) (hz : Function.Injective Z) (D : Matrix d d ℝ)
    (hdim : 0 < Fintype.card d) (L : ℕ) (hl : 4 * (Fintype.card d : ℝ) ≤ 2^L)
    (P : ℕ → ι → Matrix d d ℝ)
    (hp : ∀ k ≤ L, ∀ i, Pick (form t L Z S D k i) (cut (Fintype.card d) k) (P k i))
    (hn : ∀ i, P 0 i ≠ 0 → 1 ≤ trace (P 0 i))
    (hc : ∀ k ≤ L, ∀ i,
      Real.log 2 * trace (P k i) ≤ bill (cut (Fintype.card d) k) (form t L Z S D k i) ∧
      bill (cut (Fintype.card d) k) (form t L Z S D k i) ≤
        logCap (Fintype.card d) k * trace (P k i) + (cut (Fintype.card d) k ^ 2)⁻¹ *
          trace ((1-P k i) * form t L Z S D k i * (1-P k i))) :
    ∃ j : ℕ, Selection t L Z S μ D P j := by
  let A := form t L Z S D
  let B := fun k => (2^k:ℝ)⁻¹ * ∑ i, μ i * bill (cut (Fintype.card d) k) (A k i)
  let r := discounted μ P
  let s := weightedTail μ A P
  have ht' : 0 < t := by linarith
  have hpos (i : ℕ) (hi : i ≤ L) := ht'.trans_le (level_ge ht'.le hi)
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range (L+1)) r ⟨0,mem_range.mpr (by omega)⟩
  have hj' : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
  have hmax' (i : ℕ) (hi : i ≤ L) : r i ≤ r j :=
    hmax i (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hr (i : ℕ) (hi : i ≤ L) : 0 ≤ r i :=
    discount_nonneg (P := P) (j := i) hm (fun x => (hp i hi x).proj)
  have hL : s L ≤ 1/4 := tail_last (A := A) (P := P) μ hm hm' hdim hl (hp L le_rfl)
  have hstep (k : ℕ) (hk : k < L) : s k ≤ 2 * r j + s (k+1) / 32 := by
    refine weight_step (A := A) (P := P) μ hm hdim (hp k hk.le)
      (fun i => (hp (k+1) hk i).proj) ?_ (hmax' (k+1) hk)
    intro i
    exact cong (Jgram_antitone (hpos (k+1) hk) (level_succ ht' hk).le hz S i) (metric D)
  have hs : 0 ≤ s 0 := by
    unfold s weightedTail residual
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun i _ => mul_nonneg (hm i) ?_))
    have hh := scaleForm_psd (hpos 0 (Nat.zero_le L)) hz S (metric D) i
    simpa only [conjTranspose_eq_transpose_of_trivial, form, A] using
      (hh.conjTranspose_mul_mul_same (1-P 0 i)).trace_nonneg
  have hb (k : ℕ) (hk : k ≤ L) :
      Real.log 2 * r k ≤ B k ∧ B k ≤ logCap (Fintype.card d) L * r j + s k := by
    obtain ⟨hu,hv⟩ := cost_sum μ hm A P k (fun i => (hp k hk i).proj)
      (fun i => (hc k hk i).1) (fun i => (hc k hk i).2)
    refine ⟨hu, hv.trans (add_le_add_left (mul_le_mul (logCap_mono hdim hk)
      (hmax' k hk) (hr k hk) ?_) _)⟩
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  obtain ⟨hlo,hhi⟩ := bound_total (b := B) (r := r) (s := s) (c := logCap (Fintype.card d) L) hj' hr
    (fun k hk => (hb k hk).1) (fun k hk => (hb k hk).2) (tail_sum (s := s) (hr j hj') hs hL hstep)
  refine ⟨j,hp,hj',hmax',hlo,hhi,?_⟩
  intro he
  have hmz : 1/2 < r j := by
    refine lt_of_lt_of_le ?_ (hmax' 0 (by omega))
    simpa only [r, discounted, pow_zero, inv_one, one_mul] using rank_lower μ hm hm' hn he
  have hjl : j < L := by
    refine lt_of_le_of_ne hj' ?_
    intro h
    subst j
    have hh := rank_max μ hm hm' (fun i => (hp L le_rfl i).proj)
    change 1/2 < (2^L:ℝ)⁻¹ * rankCost μ (P L) at hmz
    rw [lt_inv_mul_iff₀ (by positivity)] at hmz
    linarith only [hh,hmz,hl,Nat.cast_nonneg (α:=ℝ) (Fintype.card d)]
  refine ⟨hmz,hjl,?_⟩
  intro R hR hR'
  refine adjacent (P := P j) (Q := P (j+1)) (hpos (j+1) hjl) (level_succ ht' hjl) hz S (metric D) μ hm
    (fun i => (hp _ hj' i).proj) (fun i => (hp _ hjl i).proj) (cut_pos hdim j)
    (fun i => (hp _ hj' i).lower) ?_ (discount_step (P := P) (j := j) (hmax' (j+1) hjl)) ?_ hR hR'
  · intro i
    rw [← cut_succ]
    exact (hp _ hjl i).low
  · exact tail_of_discount (P := P) (A := A) (j := j) hdim hmz (tail_each (s := s) (hr _ hj') hL hstep _ hjl)

theorem select (t : ℝ) (ht : 1 ≤ t) (μ : ι → ℝ)
    (hm : ∀ i, 0 ≤ μ i) (hm' : ∑ i, μ i = 1)
    (S : Matrix ι d ℝ) (hs : Function.Injective S) (hunit : ∀ i, S i ⬝ᵥ S i = 1)
    (W D : Matrix d d ℝ) (hw : W.PosDef) (hw' : 1 ≤ W * W) (hd : 1 ≤ D)
    (hdim : 0 < Fintype.card d) :
    ∃ (P : ℕ → ι → Matrix d d ℝ) (j : ℕ),
      Selection t (levels (Fintype.card d)) (points S W) S μ D P j := by
  let L := levels (Fintype.card d)
  have help (k : ℕ) (hk : k ≤ L) (i : ι) :=
    pick_exists (scaleForm_psd (lt_of_lt_of_le zero_lt_one
      (ht.trans (level_ge (by linarith : 0 ≤ t) hk)))
      (points_injective hs hw) S (metric D) i)
      (scaleForm_bound (ht.trans (level_ge (by linarith : 0 ≤ t) hk))
        hs hw hw' hd i (hunit i)) (cut_pos hdim k)
  choose P hP using help
  let Pc := fun k => if hk : k ≤ L then P k hk else 0
  refine ⟨Pc, select_aux t ht μ hm hm' (points S W) S (points_injective hs hw)
    D hdim L (levels_scale (Fintype.card d)) Pc ?_ ?_ ?_⟩
  · intro k hk i
    simpa only [Pc, dite_eq_left hk, form] using (hP k hk i).1
  · intro i
    simpa only [Pc, dite_eq_left (Nat.zero_le L)] using (hP 0 (Nat.zero_le L) i).2.1
  · intro k hk i
    simpa only [Pc, dite_eq_left hk, form, logCap] using (hP k hk i).2.2

end
end SZC.Gram
