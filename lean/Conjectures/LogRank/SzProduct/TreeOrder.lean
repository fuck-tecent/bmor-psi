import Mathlib

/-!
Schur products and the exponential terms used in Song and Zhang, Lemma 3.12.
All inequalities between matrices use the positive semidefinite order.
-/

namespace SZC.Tree
open Matrix Finset Filter
open scoped MatrixOrder Topology

noncomputable section
variable {ι : Type*} {A B C : Matrix ι ι ℝ}

lemma scale_le {r : ℝ} (hr : 0 ≤ r) (h : A ≤ B) : r • A ≤ r • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hr

lemma weight_le {r s : ℝ} (h : r ≤ s) (hA : 0 ≤ A) : r • A ≤ s • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.mp hA).smul (sub_nonneg.mpr h)

lemma schur_nonneg (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ A ⊙ B :=
  ((Matrix.nonneg_iff_posSemidef.mp ha).hadamard
    (Matrix.nonneg_iff_posSemidef.mp hb)).nonneg

lemma schur_le (h : A ≤ B) (hc : 0 ≤ C) : A ⊙ C ≤ B ⊙ C := by
  rw [Matrix.le_iff, show B ⊙ C - A ⊙ C = (B - A) ⊙ C by
    ext i j; simp [sub_mul]]
  exact (Matrix.le_iff.mp h).hadamard (Matrix.nonneg_iff_posSemidef.mp hc)

lemma schur_le' (hc : 0 ≤ C) (h : A ≤ B) : C ⊙ A ≤ C ⊙ B := by
  rw [Matrix.hadamard_comm C A, Matrix.hadamard_comm C B]
  exact schur_le h hc

/-- Entrywise powers, with the all-ones matrix as the zeroth power. -/
def epow (A : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => A i j ^ n

lemma epow_zero (A : Matrix ι ι ℝ) : epow A 0 = Matrix.of 1 := by
  ext i j
  simp [epow]

lemma epow_succ (A : Matrix ι ι ℝ) (n : ℕ) : epow A (n+1) = A ⊙ epow A n := by
  ext i j
  simp [epow, pow_succ']

lemma epow_add (A : Matrix ι ι ℝ) (m n : ℕ) :
    epow A m ⊙ epow A n = epow A (m+n) := by
  ext i j
  simp [epow, pow_add]

lemma epow_nonneg (h : 0 ≤ A) (n : ℕ) : 0 ≤ epow A n := by
  induction n with
  | zero =>
    rw [epow_zero, show (Matrix.of 1 : Matrix ι ι ℝ) =
      Matrix.vecMulVec (1 : ι → ℝ) (star (1 : ι → ℝ)) by ext i j; simp]
    exact (Matrix.posSemidef_vecMulVec_self_star _).nonneg
  | succ n ih => rw [epow_succ]; exact schur_nonneg h ih

/-- The exponential in the Gram bound is entrywise. -/
def expent (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.exp (A i j)

private lemma exp_term (h : 0 ≤ A) (m : ℕ) :
    (1 / (m.factorial : ℝ)) • epow A m ≤ expent A := by
  let f : ℕ → Matrix ι ι ℝ := fun n => (1 / (n.factorial : ℝ)) • epow A n
  have ht : Tendsto (fun n => ∑ j ∈ range n, f j) atTop (𝓝 (expent A)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [Matrix.sum_apply, f, epow, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      one_div, inv_mul_eq_div, expent, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (A i j)).tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop m] with n hn
  exact Finset.single_le_sum (f := f)
    (fun i _ => ((Matrix.nonneg_iff_posSemidef.mp (epow_nonneg h i)).smul
      (show 0 ≤ 1 / (i.factorial : ℝ) by positivity)).nonneg)
    (mem_range.mpr hn)

lemma epow_le_expent (hA : 0 ≤ A) {m H : ℕ} (hm : m ≤ H) :
    ((128:ℝ)^m) • epow A m ≤ expent ((128 * (H:ℝ)) • A) := by
  have hf : (m.factorial : ℝ) ≤ (H : ℝ)^m := by
    exact_mod_cast (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hm m)
  have hc : (128:ℝ)^m ≤ (1 / (m.factorial : ℝ)) * (128 * (H:ℝ))^m := by
    rw [mul_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  apply (weight_le hc (epow_nonneg hA m)).trans
  have hg := ((Matrix.nonneg_iff_posSemidef.mp hA).smul
    (show 0 ≤ 128 * (H:ℝ) by positivity)).nonneg
  rw [mul_smul, show ((128 * (H:ℝ))^m) • epow A m =
      epow ((128 * (H:ℝ)) • A) m by
    ext i j
    simp [epow, mul_pow]]
  exact exp_term hg m

end
end SZC.Tree
