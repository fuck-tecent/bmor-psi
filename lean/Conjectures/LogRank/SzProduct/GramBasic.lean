import Mathlib

/-!
Finite Gaussian Gram matrices for Song and Zhang, Definition 3.8 and Lemma 3.13.
The first two terms of the entrywise exponential will also be useful for the
degree-one comparison of interpolation maps.
-/

namespace SZC.Gram
open Matrix Finset Filter
open scoped MatrixOrder Topology
noncomputable section

variable {ι d : Type*}

/-- Exponential with a real scale applied to each matrix entry. -/
def entryExp (s : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.exp (s * A i j)

/-- Translation of each row to the coordinate system at x, with a sign reversal. -/
def center (Z : Matrix ι d ℝ) (x : ι) : Matrix ι d ℝ :=
  Matrix.of fun i j => Z x j - Z i j

def diff (S : Matrix ι d ℝ) (x : ι) : Matrix ι d ℝ :=
  (1/2:ℝ) • center S x

variable [Fintype d]

def points (S : Matrix ι d ℝ) (W : Matrix d d ℝ) : Matrix ι d ℝ :=
  (1/2:ℝ) • (S * Wᵀ)

def gauss (t : ℝ) (Z : Matrix ι d ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.exp (-t * (∑ k, (Z i k - Z j k)^2))

lemma gauss_diag (t : ℝ) (Z : Matrix ι d ℝ) (i : ι) : gauss t Z i i = 1 := by
  simp [gauss]

lemma gauss_symm (t : ℝ) (Z : Matrix ι d ℝ) (i j : ι) : gauss t Z i j = gauss t Z j i := by
  simp only [gauss, Matrix.of_apply]
  rw [show (∑ k, (Z i k - Z j k)^2) = ∑ k, (Z j k - Z i k)^2 from
    sum_congr rfl fun _ _ => by ring]

lemma center_points (S : Matrix ι d ℝ) (W : Matrix d d ℝ) (x : ι) :
    center (points S W) x = diff S x * Wᵀ := by
  ext i j
  simp only [points, diff, center, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Discard all terms of degree at least two in the exponential series. -/
lemma exp_linear {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    Matrix.of 1 + s • A ≤ entryExp s A := by
  let f : ℕ → Matrix ι ι ℝ :=
    fun n => Matrix.of fun i j => (s * A i j)^n / (n.factorial : ℝ)
  have hp (n : ℕ) : (Matrix.of fun i j => (s * A i j)^n).PosSemidef := by
    induction n with
    | zero =>
      convert Matrix.posSemidef_vecMulVec_self_star (1 : ι → ℝ) using 1
      ext i j
      simp
    | succ n ih =>
      convert ih.hadamard (hA.smul hs) using 1
      ext i j
      simp [pow_succ]
  have hf (n : ℕ) : 0 ≤ f n := by
    have h := ((hp n).smul (show 0 ≤ (n.factorial : ℝ)⁻¹ by positivity)).nonneg
    refine h.trans_eq ?_
    ext i j
    simp only [f, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]
  have ht : Tendsto (fun n => ∑ j ∈ range n, f j) atTop (𝓝 (entryExp s A)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [f, Matrix.sum_apply, Matrix.of_apply, entryExp, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s * A i j)).tendsto_sum_nat
  have he : Matrix.of 1 + s • A = ∑ j ∈ range 2, f j := by
    ext i j
    simp [f, Matrix.sum_apply, Finset.sum_range_succ]
  rw [he]
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => hf i)

lemma exp_psd {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    (entryExp s A).PosSemidef := by
  have ho : (Matrix.of (1 : ι → ι → ℝ)).PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (1 : ι → ℝ) using 1
    ext i j
    simp
  exact Matrix.nonneg_iff_posSemidef.mp ((ho.add (hA.smul hs)).nonneg.trans
    (exp_linear hA hs))

variable [Fintype ι] [DecidableEq ι]

def damp (t : ℝ) (Z : Matrix ι d ℝ) (x : ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => gauss t Z i x

omit [Fintype ι] in
lemma damp_symm (t : ℝ) (Z : Matrix ι d ℝ) (x : ι) : (damp t Z x)ᵀ = damp t Z x := by
  simp [damp]

omit [Fintype ι] [DecidableEq ι] in
lemma congr_le {A B : Matrix d d ℝ} (h : A ≤ B) (R : Matrix ι d ℝ) :
    R * A * Rᵀ ≤ R * B * Rᵀ := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.le_iff.mp h).mul_mul_conjTranspose_same R

lemma damp_gauss (t : ℝ) (Z : Matrix ι d ℝ) (x : ι) :
    damp t Z x * entryExp (2*t) (center Z x * (center Z x)ᵀ) * damp t Z x =
      gauss t Z := by
  ext i j
  simp only [damp, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [entryExp, gauss,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, center,
    ← Real.exp_add, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma gauss_psd {t : ℝ} (ht : 0 ≤ t) (Z : Matrix ι d ℝ) : (gauss t Z).PosSemidef := by
  by_cases hn : Nonempty ι
  · obtain ⟨x⟩ := hn
    rw [← damp_gauss t Z x]
    have h : (center Z x * (center Z x)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (center Z x)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, damp_symm] using
      (exp_psd h (show 0 ≤ 2*t by positivity)).mul_mul_conjTranspose_same (damp t Z x)
  · rw [show gauss t Z = 0 from Matrix.ext fun i _ => (hn ⟨i⟩).elim]
    exact Matrix.PosSemidef.zero

lemma gauss_bound {N : Matrix ι ι ℝ} {Z : Matrix ι d ℝ} {x : ι} {t : ℝ}
    (h : N ≤ entryExp (2*t) (center Z x * (center Z x)ᵀ)) :
    damp t Z x * N * damp t Z x ≤ gauss t Z := by
  simpa only [damp_symm, damp_gauss] using congr_le h (damp t Z x)

/-- Convert a centered Gram inequality to the Gaussian comparison in Lemma 3.13. -/
lemma damp_bound {S : Matrix ι d ℝ} {F W : Matrix d d ℝ} {x : ι} {t : ℝ}
    (hw : Wᵀ = W)
    (h : diff S x * F * (diff S x)ᵀ ≤
      entryExp (2*t) (diff S x * (W * W) * (diff S x)ᵀ)) :
    (damp t (points S W) x * diff S x) * F * (damp t (points S W) x * diff S x)ᵀ ≤
      gauss t (points S W) := by
  have e : center (points S W) x * (center (points S W) x)ᵀ =
      diff S x * (W * W) * (diff S x)ᵀ := by
    rw [center_points, Matrix.transpose_mul, Matrix.transpose_transpose, hw]
    simp only [Matrix.mul_assoc]
  rw [← e] at h
  simpa only [Matrix.transpose_mul, damp_symm, Matrix.mul_assoc] using gauss_bound h

end
end SZC.Gram
