import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Characters
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3

/-!
# 4D Shifted Gaussian Poisson Summation and Hecke Theta Decay Bounds for `Cyc5`

Establishes the analytic foundation for qualitative analytic continuation of Dedekind zeta and
Hecke L-functions on `Cyc5` to `Re(s) > 0`:

1. **1D and `d`-Dimensional Shifted Gaussian Poisson Summation**:
   - `theta_gaussian_poisson_1d`: shifted 1D Gaussian Poisson summation derived directly from
     Mathlib's `Complex.tsum_exp_neg_quadratic`.
   - `ThetaPosDef` and Schur-complement induction (`thetaQuad_schur`, `thetaDet_schur`,
     `thetaQuad_inv_schur`, `thetaPosDef_coercive`, `thetaQuad_inv_mono`).
   - `theta_gaussian_poisson`: exact `d`-dimensional shifted Gaussian Poisson summation for any
     symmetric positive-definite `A : Matrix (Fin d) (Fin d) ℝ`.
2. **Specialization to `Cyc5` (`d = 4`) and Hecke Theta Function**:
   - `thetaMat t₁ t₂` representing `t₁ * ‖heckeEmb1 v‖^2 + t₂ * ‖heckeEmb2 v‖^2`, with exact
     determinant `(125 / 16) * (t₁ * t₂)^2`.
   - `theta_coset_poisson`: Poisson summation on any congruence coset `r + q * Cyc5`.
   - `heckeTheta q χ t₁ t₂` and uniform exponential decay bounds for both `u ≥ 1` and `0 < u ≤ 1`
     on the fundamental unit strip `λ ∈ [0, 4 * log phi]`, with exact `m = 0` cancellation for
     every non-principal character `χ ≠ 1` and exact `c_K / u^2` pole term for `ζ_K` (`q = 1, χ = 1`).
-/

namespace Cyc5Mitsui

open Complex Real Matrix Finset

/-! ### Section 1: 1D Shifted Gaussian Poisson Summation and Summability -/

lemma theta_summable_gaussian_1d {c : ℝ} (hc : 0 < c) (v : ℝ) :
    Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) + v) ^ 2)) := by
  have h1 : Summable (fun n : ℤ => Real.exp (-c / 2 * (n : ℝ) ^ 2)) := by
    have hcomp : Summable (fun n : ℤ => Real.exp (-(c / (2 * Real.pi)) * Real.pi * (n : ℝ) ^ 2)) := by
      have ha : 0 < c / (2 * Real.pi) := div_pos hc (by positivity)
      have h0 : Summable (fun n : ℤ => Complex.exp (-Real.pi * ((c / (2 * Real.pi) : ℝ) : ℂ) * (n : ℂ) ^ 2)) := by
        have hf : ∀ n : ℤ, ‖Complex.exp (-Real.pi * ((c / (2 * Real.pi) : ℝ) : ℂ) * (n : ℂ) ^ 2)‖ =
            Real.exp (-Real.pi * (c / (2 * Real.pi)) * (n : ℝ) ^ 2) := by
          intro n
          rw [Complex.norm_exp]
          congr 1
          have : (-Real.pi * ((c / (2 * Real.pi) : ℝ) : ℂ) * (n : ℂ) ^ 2) =
              ((-Real.pi * (c / (2 * Real.pi)) * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        -- Direct comparison against 1 / (1 + n^2) using exp(u) ≥ 1 + u
        refine Summable.of_norm_bounded (g := fun n : ℤ => (1 + c / 2 * (n : ℝ) ^ 2)⁻¹) ?_ ?_
        · have hs : Summable (fun n : ℤ => (1 / min 1 (c / 2)) * (1 + (n : ℝ) ^ 2)⁻¹) := by
            have hnat : Summable (fun k : ℕ => (1 + (k : ℝ) ^ 2)⁻¹) := by
              rw [← summable_nat_add_iff 1]
              refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
                ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)))
              have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
              exact inv_anti₀ hk (by linarith)
            have hint : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
              rw [summable_int_iff_summable_nat_and_neg]
              constructor
              · simpa using hnat
              · simpa [neg_sq] using hnat
            exact hint.mul_left _
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
          have hm : 0 < min 1 (c / 2) := lt_min zero_lt_one (half_pos hc)
          have hden : min 1 (c / 2) * (1 + (n : ℝ) ^ 2) ≤ 1 + c / 2 * (n : ℝ) ^ 2 := by
            have h1' : min 1 (c / 2) ≤ 1 := min_le_left _ _
            have h2' : min 1 (c / 2) ≤ c / 2 := min_le_right _ _
            nlinarith [sq_nonneg (n : ℝ)]
          calc (1 + c / 2 * (n : ℝ) ^ 2)⁻¹
              ≤ (min 1 (c / 2) * (1 + (n : ℝ) ^ 2))⁻¹ :=
                inv_anti₀ (mul_pos hm (by positivity)) hden
            _ = (1 / min 1 (c / 2)) * (1 + (n : ℝ) ^ 2)⁻¹ := by
                rw [mul_inv, one_div]
        · intro n
          rw [hf n]
          have harg : -Real.pi * (c / (2 * Real.pi)) * (n : ℝ) ^ 2 = -(c / 2 * (n : ℝ) ^ 2) := by
            field_simp
          rw [harg, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c / 2 * (n : ℝ) ^ 2)])
      refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) h0.norm
      rw [Complex.norm_exp]
      have harg : (-Real.pi * ((c / (2 * Real.pi) : ℝ) : ℂ) * (n : ℂ) ^ 2).re =
          -(c / (2 * Real.pi)) * Real.pi * (n : ℝ) ^ 2 := by
        have : (-Real.pi * ((c / (2 * Real.pi) : ℝ) : ℂ) * (n : ℂ) ^ 2) =
            ((-(c / (2 * Real.pi)) * Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [harg]
    refine hcomp.congr fun n => ?_
    congr 1; field_simp
  -- Compare exp(-c * (n + v)^2) ≤ exp(c * v^2) * exp(-c/2 * n^2) since n^2/2 - v^2 ≤ (n + v)^2
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (h1.mul_left (Real.exp (c * v ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (0 : ℝ) ≤ ((n : ℝ) + 2 * v) ^ 2 := sq_nonneg _
  nlinarith

/-- 1D Shifted Gaussian Poisson Summation derived from `Complex.tsum_exp_neg_quadratic`. -/
lemma theta_gaussian_poisson_1d {a : ℝ} (ha : 0 < a) (v w : ℝ) :
    (∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((w * ((n : ℝ) + v) : ℝ) : ℂ) -
        Real.pi * a * (((n : ℝ) + v) ^ 2 : ℝ))) =
    ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑' m : ℤ, Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * v : ℝ) : ℂ) -
        Real.pi / a * (((m : ℝ) - w) ^ 2 : ℝ)) := by
  have ha_re : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  let b : ℂ := Complex.I * (w : ℂ) - (a : ℂ) * (v : ℂ)
  have hq := Complex.tsum_exp_neg_quadratic ha_re b
  have hpref : Complex.exp (2 * Real.pi * Complex.I * ((w * v : ℝ) : ℂ) -
      Real.pi * a * ((v ^ 2 : ℝ) : ℂ)) *
      (∑' n : ℤ, Complex.exp (-Real.pi * (a : ℂ) * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ))) =
    ∑' n : ℤ, Complex.exp (2 * Real.pi * Complex.I * ((w * ((n : ℝ) + v) : ℝ) : ℂ) -
      Real.pi * a * (((n : ℝ) + v) ^ 2 : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.exp_add]
    congr 1
    dsimp [b]
    push_cast
    ring
  rw [← hpref, hq]
  have hcpow : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ha.le, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg ha.le]
  rw [hcpow, mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m => ?_
  rw [← Complex.exp_add]
  congr 1
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  dsimp [b]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  field_simp
  ring_nf
  rw [hI4, hI3, hI2]
  ring

/-! ### Section 2: Symmetric Positive-Definite Matrices and Schur Complement -/

/-- Quadratic form `Q_A(x) = xᵀ A x`. -/
def thetaQuad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)

/-- Elementary real symmetric positive-definite predicate on `Matrix (Fin d) (Fin d) ℝ`. -/
def ThetaPosDef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin d → ℝ, x ≠ 0 → 0 < thetaQuad A x

lemma thetaQuad_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ThetaPosDef A)
    (x : Fin d → ℝ) : 0 ≤ thetaQuad A x := by
  by_cases hx : x = 0
  · subst hx; simp [thetaQuad]
  · exact (hA.2 x hx).le

lemma thetaQuad_pos_of_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ThetaPosDef A)
    {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < thetaQuad A x :=
  hA.2 x hx

lemma theta_diag_zero_pos {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : ThetaPosDef A) : 0 < A 0 0 := by
  have hne : (Pi.single (M := fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1)) (1 : ℝ)) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hpos := hA.2 _ hne
  simpa [thetaQuad, dotProduct, Matrix.mulVec, Pi.single_apply] using hpos

/-- Schur complement of the `(0, 0)` entry of a `(d + 1) × (d + 1)` matrix. -/
noncomputable def thetaSchur {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => A i.succ j.succ - (A 0 0)⁻¹ * A 0 i.succ * A 0 j.succ

lemma thetaQuad_schur {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : ThetaPosDef A) (x₀ : ℝ) (x' : Fin d → ℝ) :
    thetaQuad A (Fin.cons x₀ x') =
      A 0 0 * (x₀ + (A 0 0)⁻¹ * ∑ i : Fin d, A 0 i.succ * x' i) ^ 2 +
        thetaQuad (thetaSchur A) x' := by
  have ha0 : A 0 0 ≠ 0 := (theta_diag_zero_pos hA).ne'
  have hsym : ∀ i : Fin d, A i.succ 0 = A 0 i.succ := fun i => by
    have h := congrFun (congrFun hA.1 i.succ) 0
    simpa [Matrix.transpose_apply] using h.symm
  unfold thetaQuad thetaSchur
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Matrix.of_apply]
  have hsplit : ∑ i : Fin d, x' i * (A i.succ 0 * x₀ + ∑ j : Fin d, A i.succ j.succ * x' j) =
      x₀ * (∑ i : Fin d, A 0 i.succ * x' i) +
      ∑ i : Fin d, x' i * ∑ j : Fin d, A i.succ j.succ * x' j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i]; ring
  have hschur_exp : ∑ i : Fin d, x' i *
        ∑ j : Fin d, (A i.succ j.succ - (A 0 0)⁻¹ * A 0 i.succ * A 0 j.succ) * x' j =
      (∑ i : Fin d, x' i * ∑ j : Fin d, A i.succ j.succ * x' j) -
      (A 0 0)⁻¹ * (∑ i : Fin d, A 0 i.succ * x' i) ^ 2 := by
    have hinner : ∀ i : Fin d,
        x' i * ∑ j : Fin d, (A i.succ j.succ - (A 0 0)⁻¹ * A 0 i.succ * A 0 j.succ) * x' j =
        (x' i * ∑ j : Fin d, A i.succ j.succ * x' j) -
        ((A 0 0)⁻¹ * (A 0 i.succ * x' i)) * (∑ j : Fin d, A 0 j.succ * x' j) := by
      intro i
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  rw [hsplit, hschur_exp]
  set S1 : ℝ := ∑ i : Fin d, A 0 i.succ * x' i
  set S2 : ℝ := ∑ i : Fin d, x' i * ∑ j : Fin d, A i.succ j.succ * x' j
  field_simp
  ring

lemma thetaPosDef_schur {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : ThetaPosDef A) : ThetaPosDef (thetaSchur A) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, thetaSchur, Matrix.of_apply]
    have h := congrFun (congrFun hA.1 j.succ) i.succ
    simp only [Matrix.transpose_apply] at h
    rw [h]; ring
  · intro x' hx'
    let x₀ : ℝ := -((A 0 0)⁻¹ * ∑ i : Fin d, A 0 i.succ * x' i)
    have hne : (Fin.cons x₀ x' : Fin (d + 1) → ℝ) ≠ 0 := by
      intro h0
      apply hx'
      ext i
      have := congrFun h0 i.succ
      simpa using this
    have hpos := hA.2 (Fin.cons x₀ x') hne
    rw [thetaQuad_schur hA x₀ x'] at hpos
    have hz : x₀ + (A 0 0)⁻¹ * ∑ i : Fin d, A 0 i.succ * x' i = 0 := by dsimp [x₀]; ring
    rw [hz] at hpos
    simpa using hpos

lemma thetaDet_schur {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : ThetaPosDef A) : A.det = A 0 0 * (thetaSchur A).det := by
  have ha0 : A 0 0 ≠ 0 := (theta_diag_zero_pos hA).ne'
  have hsym : ∀ i : Fin d, A i.succ 0 = A 0 i.succ := fun i => by
    have h := congrFun (congrFun hA.1 i.succ) 0
    simpa [Matrix.transpose_apply] using h.symm
  -- Unit lower-triangular elimination matrix L
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j =>
    if i = j then 1
    else if j = 0 then -((A 0 0)⁻¹ * A 0 i)
    else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := hlt.ne
    have hj0 : j ≠ 0 := fun h0 => by subst h0; exact (Fin.not_lt_zero i) hlt
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L]
  have hLA_col0 : ∀ i : Fin d, (L * A) i.succ 0 = 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : L i.succ 0 = -((A 0 0)⁻¹ * A 0 i.succ) := by
      simp [L, Fin.succ_ne_zero]
    have hrest : ∑ k : Fin d, L i.succ k.succ * A k.succ 0 = A i.succ 0 := by
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro k _ hki
        have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_inj.mp h).symm
        simp [L, hne, Fin.succ_ne_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h0, hrest, hsym i]
    field_simp
    ring
  have hLA_00 : (L * A) 0 0 = A 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : ∑ k : Fin d, L 0 k.succ * A k.succ 0 = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (0 : Fin (d + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [L, hne, Fin.succ_ne_zero]
    rw [hrest, add_zero]
    simp [L]
  have hLA_sub : (L * A).submatrix Fin.succ Fin.succ = thetaSchur A := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, thetaSchur,
      Matrix.of_apply]
    have h0 : L i.succ 0 = -((A 0 0)⁻¹ * A 0 i.succ) := by simp [L, Fin.succ_ne_zero]
    have hrest : ∑ k : Fin d, L i.succ k.succ * A k.succ j.succ = A i.succ j.succ := by
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro k _ hki
        have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_inj.mp h).symm
        simp [L, hne, Fin.succ_ne_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h0, hrest]
    ring
  have hdet_LA : (L * A).det = A 0 0 * (thetaSchur A).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin d, (-1 : ℝ) ^ (i.succ : ℕ) * (L * A) i.succ 0 *
        ((L * A).submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hLA_col0 i, mul_zero, zero_mul]
    rw [hrest, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hLA_00, hLA_sub]
  rw [Matrix.det_mul, hL_det, one_mul] at hdet_LA
  exact hdet_LA

lemma thetaPosDef_det_pos : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
    ThetaPosDef A → 0 < A.det
  | 0, A, _ => by simp
  | _ + 1, A, hA => by
    rw [thetaDet_schur hA]
    exact mul_pos (theta_diag_zero_pos hA) (thetaPosDef_det_pos (thetaPosDef_schur hA))

lemma thetaPosDef_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ThetaPosDef A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (thetaPosDef_det_pos hA).ne')

lemma thetaPosDef_inv_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ThetaPosDef A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (thetaPosDef_det_pos hA).ne')

lemma thetaPosDef_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : ThetaPosDef A) :
    ThetaPosDef A⁻¹ := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (thetaPosDef_det_pos hA).ne'
  have hsym_inv : A⁻¹.IsSymm := by
    change A⁻¹.transpose = A⁻¹
    rw [Matrix.transpose_nonsing_inv, hA.1]
  refine ⟨hsym_inv, fun y hy => ?_⟩
  let x : Fin d → ℝ := A⁻¹.mulVec y
  have hx : x ≠ 0 := by
    intro hx0
    apply hy
    have h1 : A.mulVec x = y := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, thetaPosDef_mul_inv hA, Matrix.one_mulVec]
    rw [hx0, Matrix.mulVec_zero] at h1
    exact h1.symm
  have hpos := hA.2 x hx
  have heq : thetaQuad A⁻¹ y = thetaQuad A x := by
    unfold thetaQuad
    have hAx : A.mulVec x = y := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, thetaPosDef_mul_inv hA, Matrix.one_mulVec]
    rw [hAx, dotProduct_comm]
  rw [heq]
  exact hpos

lemma thetaQuad_inv_schur {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hA : ThetaPosDef A) (y₀ : ℝ) (y' : Fin d → ℝ) :
    thetaQuad A⁻¹ (Fin.cons y₀ y') =
      (A 0 0)⁻¹ * y₀ ^ 2 +
        thetaQuad (thetaSchur A)⁻¹ (fun i : Fin d => y' i - y₀ * (A 0 0)⁻¹ * A 0 i.succ) := by
  have ha0 : A 0 0 ≠ 0 := (theta_diag_zero_pos hA).ne'
  have hS : ThetaPosDef (thetaSchur A) := thetaPosDef_schur hA
  have hsym : ∀ i : Fin d, A i.succ 0 = A 0 i.succ := fun i => by
    have h := congrFun (congrFun hA.1 i.succ) 0
    simpa [Matrix.transpose_apply] using h.symm
  let u' : Fin d → ℝ := fun i => y' i - y₀ * (A 0 0)⁻¹ * A 0 i.succ
  let z' : Fin d → ℝ := (thetaSchur A)⁻¹.mulVec u'
  let z₀ : ℝ := (A 0 0)⁻¹ * (y₀ - ∑ i : Fin d, A 0 i.succ * z' i)
  let z : Fin (d + 1) → ℝ := Fin.cons z₀ z'
  have hAz : A.mulVec z = Fin.cons y₀ y' := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ]
      dsimp [z₀]
      field_simp
      ring
    · intro i
      have hSz : (thetaSchur A).mulVec z' = u' := by
        dsimp [z']; rw [Matrix.mulVec_mulVec, thetaPosDef_mul_inv hS, Matrix.one_mulVec]
      have hSzi := congrFun hSz i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ]
      simp only [Matrix.mulVec, dotProduct, thetaSchur, Matrix.of_apply] at hSzi
      rw [hsym i]
      have hsub : ∑ j : Fin d, (A i.succ j.succ - (A 0 0)⁻¹ * A 0 i.succ * A 0 j.succ) * z' j =
          (∑ j : Fin d, A i.succ j.succ * z' j) -
          (A 0 0)⁻¹ * A 0 i.succ * (∑ j : Fin d, A 0 j.succ * z' j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      rw [hsub] at hSzi
      dsimp [z₀, u'] at hSzi ⊢
      linarith
  have hz_eq : A⁻¹.mulVec (Fin.cons y₀ y') = z := by
    rw [← hAz, Matrix.mulVec_mulVec, thetaPosDef_inv_mul hA, Matrix.one_mulVec]
  unfold thetaQuad
  rw [hz_eq]
  simp only [dotProduct, Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ]
  have hu_dot : ∑ i : Fin d, u' i * z' i =
      (∑ i : Fin d, y' i * z' i) - y₀ * (A 0 0)⁻¹ * (∑ i : Fin d, A 0 i.succ * z' i) := by
    dsimp [u']
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  dsimp [z₀] at hu_dot ⊢
  linarith [show y₀ * ((A 0 0)⁻¹ * (y₀ - ∑ i : Fin d, A 0 i.succ * z' i)) =
    (A 0 0)⁻¹ * y₀ ^ 2 - y₀ * (A 0 0)⁻¹ * (∑ i : Fin d, A 0 i.succ * z' i) by ring]

/-- Constructive uniform ellipticity of any symmetric positive-definite matrix (by Schur induction). -/
lemma thetaPosDef_coercive : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ},
    ThetaPosDef A → ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℝ, c * (∑ i : Fin d, (x i) ^ 2) ≤ thetaQuad A x
  | 0, A, _ => ⟨1, zero_lt_one, fun x => by simp [thetaQuad]⟩
  | d + 1, A, hA => by
    obtain ⟨cS, hcS, hbdS⟩ := thetaPosDef_coercive (thetaPosDef_schur hA)
    have ha : 0 < A 0 0 := theta_diag_zero_pos hA
    let B : ℝ := ∑ i : Fin d, ((A 0 0)⁻¹ * A 0 i.succ) ^ 2
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
    let δ : ℝ := min (1 / 2) (cS / (4 * A 0 0 * B + cS + 1))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hcS (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_B : 2 * A 0 0 * δ * B ≤ cS / 2 := by
      have h1 : δ ≤ cS / (4 * A 0 0 * B + cS + 1) := min_le_right _ _
      have hden : 0 < 4 * A 0 0 * B + cS + 1 := by positivity
      have h2 : δ * (4 * A 0 0 * B + cS + 1) ≤ cS := (le_div_iff₀ hden).mp h1
      nlinarith
    refine ⟨min (A 0 0 * δ) (cS / 2), lt_min (mul_pos ha hδ0) (half_pos hcS), fun x => ?_⟩
    have hx_eq : x = Fin.cons (x 0) (fun i : Fin d => x i.succ) := by
      ext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hx_eq, thetaQuad_schur hA]
    set x₀ : ℝ := x 0
    set x' : Fin d → ℝ := fun i => x i.succ
    set s : ℝ := (A 0 0)⁻¹ * ∑ i : Fin d, A 0 i.succ * x' i
    have hs_sq : s ^ 2 ≤ B * ∑ i : Fin d, (x' i) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin d => (A 0 0)⁻¹ * A 0 i.succ) x'
      have hseq : s = ∑ i : Fin d, ((A 0 0)⁻¹ * A 0 i.succ) * x' i := by
        dsimp [s]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rwa [← hseq] at hcs
    -- Elementary inequality: (x₀ + s)^2 ≥ δ * x₀^2 - 2 * δ * s^2 (since 0 < δ ≤ 1/2)
    have hquad_lb : δ * x₀ ^ 2 - 2 * δ * s ^ 2 ≤ (x₀ + s) ^ 2 := by
      have h1 : (0 : ℝ) ≤ (1 - δ) * (x₀ + s / (1 - δ)) ^ 2 := by
        apply mul_nonneg (by linarith) (sq_nonneg _)
      have hne : 1 - δ ≠ 0 := by linarith
      have hexp : (x₀ + s) ^ 2 - (δ * x₀ ^ 2 - (δ / (1 - δ)) * s ^ 2) =
          (1 - δ) * (x₀ + s / (1 - δ)) ^ 2 := by field_simp; ring
      have hfrac : δ / (1 - δ) ≤ 2 * δ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h2 : (δ / (1 - δ)) * s ^ 2 ≤ 2 * δ * s ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg s)
      linarith
    have hS_lb := hbdS x'
    have h1 : A 0 0 * (δ * x₀ ^ 2 - 2 * δ * s ^ 2) ≤ A 0 0 * (x₀ + s) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad_lb ha.le
    have h2 : 2 * A 0 0 * δ * s ^ 2 ≤ (cS / 2) * ∑ i : Fin d, (x' i) ^ 2 := by
      calc 2 * A 0 0 * δ * s ^ 2
          ≤ 2 * A 0 0 * δ * (B * ∑ i : Fin d, (x' i) ^ 2) :=
            mul_le_mul_of_nonneg_left hs_sq (by positivity)
        _ = (2 * A 0 0 * δ * B) * ∑ i : Fin d, (x' i) ^ 2 := by ring
        _ ≤ (cS / 2) * ∑ i : Fin d, (x' i) ^ 2 :=
            mul_le_mul_of_nonneg_right hδ_B (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hm1 : min (A 0 0 * δ) (cS / 2) ≤ A 0 0 * δ := min_le_left _ _
    have hm2 : min (A 0 0 * δ) (cS / 2) ≤ cS / 2 := min_le_right _ _
    have hnn' : 0 ≤ ∑ i : Fin d, (x' i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [sq_nonneg x₀]

/-- Order-reversing monotonicity of quadratic forms under matrix inversion (`A ≤ B → B⁻¹ ≤ A⁻¹`). -/
lemma thetaQuad_inv_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : ThetaPosDef A) (hB : ThetaPosDef B)
    (hle : ∀ x : Fin d → ℝ, thetaQuad A x ≤ thetaQuad B x) (y : Fin d → ℝ) :
    thetaQuad B⁻¹ y ≤ thetaQuad A⁻¹ y := by
  by_cases hy : y = 0
  · subst hy; simp [thetaQuad]
  · let x : Fin d → ℝ := B⁻¹.mulVec y
    let z : Fin d → ℝ := A⁻¹.mulVec y
    have hBx : B.mulVec x = y := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, thetaPosDef_mul_inv hB, Matrix.one_mulVec]
    have hAz : A.mulVec z = y := by
      dsimp [z]; rw [Matrix.mulVec_mulVec, thetaPosDef_mul_inv hA, Matrix.one_mulVec]
    have hsym_bilin : ∀ u v : Fin d → ℝ, dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
      intro u v
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.1, dotProduct_comm]
    -- Cauchy-Schwarz for ⟨u, v⟩_A: (dotProduct x (A.mulVec z))^2 ≤ Q_A(x) * Q_A(z)
    have hcs : (dotProduct x (A.mulVec z)) ^ 2 ≤ thetaQuad A x * thetaQuad A z := by
      have hquad : ∀ t : ℝ, 0 ≤ thetaQuad A (x + t • z) := fun t => thetaQuad_nonneg hA _
      have hexp : ∀ t : ℝ, thetaQuad A (x + t • z) =
          thetaQuad A z * t ^ 2 + (2 * dotProduct x (A.mulVec z)) * t + thetaQuad A x := by
        intro t
        unfold thetaQuad
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsym_bilin z x]
        simp only [smul_eq_mul]
        ring
      have hqAz : 0 < thetaQuad A z := by
        have hz0 : z ≠ 0 := by
          intro h0; apply hy; rw [← hAz, h0, Matrix.mulVec_zero]
        exact hA.2 z hz0
      have hmin := hquad (-(dotProduct x (A.mulVec z) / thetaQuad A z))
      rw [hexp] at hmin
      have hne : thetaQuad A z ≠ 0 := hqAz.ne'
      have hsimp : thetaQuad A z * (-(dotProduct x (A.mulVec z) / thetaQuad A z)) ^ 2 +
          2 * dotProduct x (A.mulVec z) * (-(dotProduct x (A.mulVec z) / thetaQuad A z)) +
          thetaQuad A x =
          thetaQuad A x - (dotProduct x (A.mulVec z)) ^ 2 / thetaQuad A z := by
        field_simp; ring
      rw [hsimp] at hmin
      have hdiv : (dotProduct x (A.mulVec z)) ^ 2 / thetaQuad A z ≤ thetaQuad A x := by linarith
      exact (div_le_iff₀ hqAz).mp hdiv
    have hlhs : dotProduct x (A.mulVec z) = thetaQuad B⁻¹ y := by
      rw [hAz, dotProduct_comm]; rfl
    have hqAz_eq : thetaQuad A z = thetaQuad A⁻¹ y := by
      unfold thetaQuad; rw [hAz, dotProduct_comm]
    have hqBx_eq : thetaQuad B x = thetaQuad B⁻¹ y := by
      unfold thetaQuad; rw [hBx, dotProduct_comm]
    have hqB_pos : 0 < thetaQuad B⁻¹ y := (thetaPosDef_inv hB).2 y hy
    have hle1 : (thetaQuad B⁻¹ y) ^ 2 ≤ thetaQuad B⁻¹ y * thetaQuad A⁻¹ y := by
      calc (thetaQuad B⁻¹ y) ^ 2 = (dotProduct x (A.mulVec z)) ^ 2 := by rw [hlhs]
        _ ≤ thetaQuad A x * thetaQuad A z := hcs
        _ ≤ thetaQuad B x * thetaQuad A z :=
            mul_le_mul_of_nonneg_right (hle x) (thetaQuad_nonneg hA z)
        _ = thetaQuad B⁻¹ y * thetaQuad A⁻¹ y := by rw [hqBx_eq, hqAz_eq]
    nlinarith

/-! ### Section 3: `d`-Dimensional Shifted Gaussian Poisson Summation -/

/-- Simple explicit equivalence `ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ)` via `Fin.cons`. -/
def thetaFinSuccEquiv (d : ℕ) : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun n := (n 0, fun i => n i.succ)
  left_inv p := by rcases p with ⟨n₀, n'⟩; ext <;> simp
  right_inv n := by ext i; refine Fin.cases (by simp) (fun _ => by simp) i

lemma theta_summable_gaussian_fin : ∀ {d : ℕ} {c : ℝ} (_hc : 0 < c) (v : Fin d → ℝ),
    Summable (fun n : Fin d → ℤ => Real.exp (-c * ∑ i : Fin d, ((n i : ℝ) + v i) ^ 2))
  | 0, c, _, v => (hasSum_fintype _).summable
  | d + 1, c, hc, v => by
    let e := thetaFinSuccEquiv d
    rw [← e.summable_iff]
    have hfac : ∀ p : ℤ × (Fin d → ℤ),
        Real.exp (-c * ∑ i : Fin (d + 1), ((e p i : ℝ) + v i) ^ 2) =
        Real.exp (-c * ((p.1 : ℝ) + v 0) ^ 2) *
          Real.exp (-c * ∑ i : Fin d, ((p.2 i : ℝ) + v i.succ) ^ 2) := by
      intro ⟨n₀, n'⟩
      rw [← Real.exp_add]
      congr 1
      rw [Fin.sum_univ_succ]
      simp [e, thetaFinSuccEquiv]
      ring
    change Summable (fun p : ℤ × (Fin d → ℤ) =>
        Real.exp (-c * ∑ i : Fin (d + 1), ((e p i : ℝ) + v i) ^ 2))
    simp_rw [hfac]
    exact (theta_summable_gaussian_1d hc (v 0)).mul_of_nonneg
      (theta_summable_gaussian_fin hc (fun i => v i.succ))
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

lemma theta_summable_cexp_quad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ThetaPosDef A) (v w : Fin d → ℝ) :
    Summable (fun n : Fin d → ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, w i * ((n i : ℝ) + v i) : ℝ) : ℂ) -
        Real.pi * (thetaQuad A (fun i => (n i : ℝ) + v i) : ℂ))) := by
  obtain ⟨c, hc, hbd⟩ := thetaPosDef_coercive hA
  refine Summable.of_norm_bounded (g := fun n : Fin d → ℤ =>
      Real.exp (-(Real.pi * c) * ∑ i : Fin d, ((n i : ℝ) + v i) ^ 2))
    (theta_summable_gaussian_fin (mul_pos Real.pi_pos hc) v) (fun n => ?_)
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * ((∑ i : Fin d, w i * ((n i : ℝ) + v i) : ℝ) : ℂ) -
      Real.pi * (thetaQuad A (fun i => (n i : ℝ) + v i) : ℂ)).re =
      -Real.pi * thetaQuad A (fun i => (n i : ℝ) + v i) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre]
  apply Real.exp_le_exp.mpr
  have h1 := hbd (fun i => (n i : ℝ) + v i)
  nlinarith [Real.pi_pos]

set_option maxHeartbeats 600000 in
/-- **`d`-Dimensional Shifted Gaussian Poisson Summation**:
For any symmetric positive-definite `A : Matrix (Fin d) (Fin d) ℝ` and `v, w : Fin d → ℝ`,
`∑_{n ∈ ℤ^d} exp(2πi ⟨w, n + v⟩ - π Q_A(n + v)) = (det A)^(-1/2) ∑_{m ∈ ℤ^d} exp(2πi ⟨m, v⟩ - π Q_{A⁻¹}(m - w))`. -/
theorem theta_gaussian_poisson : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (_hA : ThetaPosDef A) (v w : Fin d → ℝ),
    (∑' n : Fin d → ℤ,
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, w i * ((n i : ℝ) + v i) : ℝ) : ℂ) -
        Real.pi * (thetaQuad A (fun i => (n i : ℝ) + v i) : ℂ))) =
    (((A.det) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑' m : Fin d → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin d, (m i : ℝ) * v i : ℝ) : ℂ) -
          Real.pi * (thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) : ℂ))
  | 0, A, _, v, w => by
    have huniq : ∀ f : (Fin 0 → ℤ) → ℂ, ∑' n : Fin 0 → ℤ, f n = f Fin.elim0 := fun f => by
      rw [tsum_eq_single Fin.elim0]
      intro x hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
    rw [huniq, huniq]
    simp [thetaQuad]
  | d + 1, A, hA, v, w => by
    have ha : 0 < A 0 0 := theta_diag_zero_pos hA
    have hS : ThetaPosDef (thetaSchur A) := thetaPosDef_schur hA
    have hdetS : 0 < (thetaSchur A).det := thetaPosDef_det_pos hS
    let e := thetaFinSuccEquiv d
    let v' : Fin d → ℝ := fun i => v i.succ
    let w' : Fin d → ℝ := fun i => w i.succ
    let shift : (Fin d → ℤ) → ℝ := fun n' =>
      (A 0 0)⁻¹ * ∑ i : Fin d, A 0 i.succ * ((n' i : ℝ) + v' i)
    have hsum_lhs : Summable (fun p : ℤ × (Fin d → ℤ) =>
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e p i : ℝ) + v i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad A (fun i => (e p i : ℝ) + v i) : ℂ))) :=
      e.summable_iff.mpr (theta_summable_cexp_quad hA v w)
    rw [← e.tsum_eq, hsum_lhs.tsum_prod' (fun b => hsum_lhs.comp_injective (fun _ _ h => congrArg Prod.snd h))]
    have hlhs_swap : (∑' n' : Fin d → ℤ, ∑' n₀ : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ))) =
      (((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' n' : Fin d → ℤ, ∑' m₀ : ℤ,
          Complex.exp (2 * Real.pi * Complex.I * (((m₀ : ℝ) * v 0 : ℝ) : ℂ) -
            Real.pi / A 0 0 * ((((m₀ : ℝ) - w 0) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((n' i : ℝ) + v' i) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n' => ?_
      have hinner : ∀ n₀ : ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
            Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I *
              (((∑ i : Fin d, w' i * ((n' i : ℝ) + v' i)) - w 0 * shift n' : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((w 0 * ((n₀ : ℝ) + (v 0 + shift n')) : ℝ) : ℂ) -
            Real.pi * A 0 0 * ((((n₀ : ℝ) + (v 0 + shift n')) ^ 2 : ℝ) : ℂ)) := by
        intro n₀
        rw [← Complex.exp_add]
        congr 1
        have hvec : (fun i : Fin (d + 1) => (e (n₀, n') i : ℝ) + v i) =
            Fin.cons ((n₀ : ℝ) + v 0) (fun i : Fin d => (n' i : ℝ) + v' i) := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [e, thetaFinSuccEquiv, v']
        rw [hvec, thetaQuad_schur hA]
        have hsum_w : ∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) =
            w 0 * ((n₀ : ℝ) + v 0) + ∑ i : Fin d, w' i * ((n' i : ℝ) + v' i) := by
          rw [Fin.sum_univ_succ]; simp [e, thetaFinSuccEquiv, w', v']
        rw [hsum_w]
        dsimp [shift]
        push_cast
        ring
      simp_rw [hinner, tsum_mul_left, theta_gaussian_poisson_1d ha (v 0 + shift n') (w 0)]
      rw [mul_left_comm, ← tsum_mul_left]
      refine congrArg ((((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ·) (tsum_congr fun m₀ => ?_)
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hshift_sum : ∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) *
            ((n' i : ℝ) + v' i) =
          (∑ i : Fin d, w' i * ((n' i : ℝ) + v' i)) + ((m₀ : ℝ) - w 0) * shift n' := by
        dsimp [shift]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hshift_sum]
      push_cast
      ring
    have hreidx : (∑' n₀ : ℤ, ∑' n' : Fin d → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ))) =
      ∑' n' : Fin d → ℤ, ∑' n₀ : ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ)) :=
      (Summable.tsum_comm (f := fun n₀ n' =>
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ)))
        (hsum_lhs.congr fun ⟨_, _⟩ => rfl)).symm
    have hsum_mid : Summable (fun q : (Fin d → ℤ) × ℤ =>
        Complex.exp (2 * Real.pi * Complex.I * (((q.2 : ℝ) * v 0 : ℝ) : ℂ) -
          Real.pi / A 0 0 * ((((q.2 : ℝ) - w 0) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin d, (w' i + ((q.2 : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((q.1 i : ℝ) + v' i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaSchur A) (fun i => (q.1 i : ℝ) + v' i) : ℂ))) := by
      obtain ⟨cS, hcS, hbdS⟩ := thetaPosDef_coercive hS
      have h1 : Summable (fun n' : Fin d → ℤ =>
          Real.exp (-(Real.pi * cS) * ∑ i : Fin d, ((n' i : ℝ) + v' i) ^ 2)) :=
        theta_summable_gaussian_fin (mul_pos Real.pi_pos hcS) v'
      have h2 : Summable (fun m₀ : ℤ =>
          Real.exp (-(Real.pi / A 0 0) * ((m₀ : ℝ) + (-w 0)) ^ 2)) :=
        theta_summable_gaussian_1d (div_pos Real.pi_pos ha) (-w 0)
      refine Summable.of_norm_bounded (g := fun q : (Fin d → ℤ) × ℤ =>
          Real.exp (-(Real.pi * cS) * ∑ i : Fin d, ((q.1 i : ℝ) + v' i) ^ 2) *
          Real.exp (-(Real.pi / A 0 0) * ((q.2 : ℝ) + (-w 0)) ^ 2))
        (h1.mul_of_nonneg h2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)) ?_
      intro ⟨n', m₀⟩
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, mul_comm]
      have hre1 : (2 * Real.pi * Complex.I * (((m₀ : ℝ) * v 0 : ℝ) : ℂ) -
          Real.pi / A 0 0 * ((((m₀ : ℝ) - w 0) ^ 2 : ℝ) : ℂ)).re =
          -(Real.pi / A 0 0) * ((m₀ : ℝ) + (-w 0)) ^ 2 := by
        have hpi_div : ((Real.pi : ℂ) / (A 0 0 : ℂ)) = ((Real.pi / A 0 0 : ℝ) : ℂ) := by
          rw [Complex.ofReal_div]
        rw [hpi_div]
        simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hre2 : (2 * Real.pi * Complex.I *
            ((∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((n' i : ℝ) + v' i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ)).re =
          -Real.pi * thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [hre1, hre2]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hb := hbdS (fun i => (n' i : ℝ) + v' i)
      nlinarith [Real.pi_pos]
    have hcomm := Summable.tsum_comm (f := fun (n' : Fin d → ℤ) (m₀ : ℤ) =>
        Complex.exp (2 * Real.pi * Complex.I * (((m₀ : ℝ) * v 0 : ℝ) : ℂ) -
          Real.pi / A 0 0 * ((((m₀ : ℝ) - w 0) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((n' i : ℝ) + v' i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ)))
      (hsum_mid.congr fun ⟨_, _⟩ => rfl)
    have hih_step : (∑' m₀ : ℤ, ∑' n' : Fin d → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * (((m₀ : ℝ) * v 0 : ℝ) : ℂ) -
          Real.pi / A 0 0 * ((((m₀ : ℝ) - w 0) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((n' i : ℝ) + v' i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ))) =
      ((((thetaSchur A).det) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' m : Fin (d + 1) → ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), (m i : ℝ) * v i : ℝ) : ℂ) -
            Real.pi * (thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) : ℂ)) := by
      have hsum_rhs : Summable (fun p : ℤ × (Fin d → ℤ) =>
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), (e p i : ℝ) * v i : ℝ) : ℂ) -
            Real.pi * (thetaQuad A⁻¹ (fun i => (e p i : ℝ) - w i) : ℂ))) := by
        obtain ⟨cI, hcI, hbdI⟩ := thetaPosDef_coercive (thetaPosDef_inv hA)
        have hsum_m : Summable (fun m : Fin (d + 1) → ℤ =>
            Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), (m i : ℝ) * v i : ℝ) : ℂ) -
              Real.pi * (thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) : ℂ))) := by
          refine Summable.of_norm_bounded
            (g := fun m : Fin (d + 1) → ℤ => Real.exp (-(Real.pi * cI) * ∑ i, ((m i : ℝ) + (-w i)) ^ 2))
            (theta_summable_gaussian_fin (mul_pos Real.pi_pos hcI) (fun i => -w i)) (fun m => ?_)
          rw [Complex.norm_exp]
          have hre : (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), (m i : ℝ) * v i : ℝ) : ℂ) -
              Real.pi * (thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) : ℂ)).re =
              -Real.pi * thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) := by
            simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
            ring
          rw [hre]
          apply Real.exp_le_exp.mpr
          have hb := hbdI (fun i => (m i : ℝ) - w i)
          have hsub : ∀ i : Fin (d + 1), ((m i : ℝ) + -w i) ^ 2 = ((m i : ℝ) - w i) ^ 2 := fun i => by ring
          simp_rw [hsub]
          nlinarith [Real.pi_pos]
        exact e.summable_iff.mpr hsum_m
      rw [← e.tsum_eq, hsum_rhs.tsum_prod' (fun b => hsum_rhs.comp_injective (fun _ _ h => congrArg Prod.snd h)),
        ← tsum_mul_left]
      refine tsum_congr fun m₀ => ?_
      rw [tsum_mul_left, theta_gaussian_poisson hS v'
        (fun i => w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ)]
      rw [mul_left_comm, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun m' => ?_
      rw [← Complex.exp_add]
      congr 1
      have hvec : (fun i : Fin (d + 1) => (e (m₀, m') i : ℝ) - w i) =
          Fin.cons ((m₀ : ℝ) - w 0) (fun i : Fin d => (m' i : ℝ) - w' i) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e, thetaFinSuccEquiv, w']
      rw [hvec, thetaQuad_inv_schur hA]
      have hsum_v : ∑ i : Fin (d + 1), (e (m₀, m') i : ℝ) * v i =
          (m₀ : ℝ) * v 0 + ∑ i : Fin d, (m' i : ℝ) * v' i := by
        rw [Fin.sum_univ_succ]; simp [e, thetaFinSuccEquiv, v']
      rw [hsum_v]
      have harg : (fun i : Fin d => (m' i : ℝ) - (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ)) =
          (fun i : Fin d => (m' i : ℝ) - w' i - ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) := by
        ext i; ring
      rw [harg]
      push_cast
      ring
    have hdet_mul : (((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((((thetaSchur A).det) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        (((A.det) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.mul_rpow ha.le hdetS.le, thetaDet_schur hA]
    calc (∑' n₀ : ℤ, ∑' n' : Fin d → ℤ,
            Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
              Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ)))
        = ∑' n' : Fin d → ℤ, ∑' n₀ : ℤ,
            Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), w i * ((e (n₀, n') i : ℝ) + v i) : ℝ) : ℂ) -
              Real.pi * (thetaQuad A (fun i => (e (n₀, n') i : ℝ) + v i) : ℂ)) := hreidx
      _ = (((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' n' : Fin d → ℤ, ∑' m₀ : ℤ,
              Complex.exp (2 * Real.pi * Complex.I * (((m₀ : ℝ) * v 0 : ℝ) : ℂ) -
                Real.pi / A 0 0 * ((((m₀ : ℝ) - w 0) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((n' i : ℝ) + v' i) : ℝ) : ℂ) -
                Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ)) := hlhs_swap
      _ = (((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' m₀ : ℤ, ∑' n' : Fin d → ℤ,
              Complex.exp (2 * Real.pi * Complex.I * (((m₀ : ℝ) * v 0 : ℝ) : ℂ) -
                Real.pi / A 0 0 * ((((m₀ : ℝ) - w 0) ^ 2 : ℝ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ i : Fin d, (w' i + ((m₀ : ℝ) - w 0) * (A 0 0)⁻¹ * A 0 i.succ) * ((n' i : ℝ) + v' i) : ℝ) : ℂ) -
                Real.pi * (thetaQuad (thetaSchur A) (fun i => (n' i : ℝ) + v' i) : ℂ)) :=
          congrArg ((((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ·) hcomm.symm
      _ = (((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (((((thetaSchur A).det) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ∑' m : Fin (d + 1) → ℤ,
                Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), (m i : ℝ) * v i : ℝ) : ℂ) -
                  Real.pi * (thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) : ℂ))) :=
          congrArg ((((A 0 0) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ·) hih_step
      _ = (((A.det) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ∑' m : Fin (d + 1) → ℤ,
              Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin (d + 1), (m i : ℝ) * v i : ℝ) : ℂ) -
                Real.pi * (thetaQuad A⁻¹ (fun i => (m i : ℝ) - w i) : ℂ)) := by
          rw [← mul_assoc, hdet_mul]

/-! ### Section 4: Specialization to `Cyc5` (`d = 4`) and Hecke Theta Function -/

/-- Coordinate equivalence `Cyc5 ≃ (Fin 4 → ℤ)`. -/
def thetaCyc5Equiv : Cyc5 ≃ (Fin 4 → ℤ) where
  toFun x := ![x.c0, x.c1, x.c2, x.c3]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv x := by rcases x with ⟨c0, c1, c2, c3⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl

lemma thetaCoord_eq (x : Cyc5) :
    heckeCoord x = fun i : Fin 4 => (thetaCyc5Equiv x i : ℝ) := by
  ext i; fin_cases i <;> simp [heckeCoord, thetaCyc5Equiv]

/-- Positive-definite `4 × 4` matrix representing `t₁ * ‖heckeEmb1 v‖^2 + t₂ * ‖heckeEmb2 v‖^2`. -/
noncomputable def thetaMat (t₁ t₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (LinearMap.toMatrix' heckeLin).transpose *
    Matrix.diagonal ![t₁, t₁, t₂, t₂] *
    LinearMap.toMatrix' heckeLin

lemma thetaQuad_thetaMat (t₁ t₂ : ℝ) (v : Fin 4 → ℝ) :
    thetaQuad (thetaMat t₁ t₂) v = t₁ * ‖heckeEmb1 v‖ ^ 2 + t₂ * ‖heckeEmb2 v‖ ^ 2 := by
  unfold thetaQuad thetaMat
  let M := LinearMap.toMatrix' heckeLin
  let D := Matrix.diagonal ![t₁, t₁, t₂, t₂]
  have hMv : M.mulVec v = heckeLin v := by
    change (LinearMap.toMatrix' heckeLin).mulVec v = heckeLin v
    exact LinearMap.toMatrix'_mulVec heckeLin v
  calc dotProduct v ((M.transpose * D * M).mulVec v)
      = dotProduct v (M.transpose.mulVec (D.mulVec (M.mulVec v))) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = dotProduct (M.mulVec v) (D.mulVec (M.mulVec v)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = dotProduct (heckeLin v) (D.mulVec (heckeLin v)) := by rw [hMv]
    _ = t₁ * ‖heckeEmb1 v‖ ^ 2 + t₂ * ‖heckeEmb2 v‖ ^ 2 := by
        have hsq : ∀ w : ℂ, w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := fun w => by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rw [dotProduct, Fin.sum_univ_four]
        simp only [D, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, heckeLin_apply_0, heckeLin_apply_1, heckeLin_apply_2, heckeLin_apply_3]
        linear_combination t₁ * hsq (heckeEmb1 v) + t₂ * hsq (heckeEmb2 v)

lemma thetaPosDef_thetaMat {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ThetaPosDef (thetaMat t₁ t₂) := by
  refine ⟨?_, ?_⟩
  · unfold thetaMat
    change ((LinearMap.toMatrix' heckeLin).transpose * Matrix.diagonal ![t₁, t₁, t₂, t₂] *
        LinearMap.toMatrix' heckeLin).transpose = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · intro v hv
    rw [thetaQuad_thetaMat]
    have hsum : 0 < ‖heckeEmb1 v‖ ^ 2 + ‖heckeEmb2 v‖ ^ 2 := by
      rw [hecke_normSq_sum_eq]
      have hcs : (v 0 + v 1 + v 2 + v 3) ^ 2 ≤ 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 0 - v 3),
          sq_nonneg (v 1 - v 2), sq_nonneg (v 1 - v 3), sq_nonneg (v 2 - v 3)]
      have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
        have hex : ∃ i : Fin 4, v i ≠ 0 := by
          by_contra hall; exact hv (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
        rcases hex with ⟨i, hi⟩
        have hlt : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
        have hle := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        rw [Fin.sum_univ_four] at hle
        linarith
      linarith
    have hm : 0 < min t₁ t₂ := lt_min ht₁ ht₂
    have h1 : min t₁ t₂ ≤ t₁ := min_le_left _ _
    have h2 : min t₁ t₂ ≤ t₂ := min_le_right _ _
    nlinarith [sq_nonneg ‖heckeEmb1 v‖, sq_nonneg ‖heckeEmb2 v‖]

lemma thetaMat_det (t₁ t₂ : ℝ) : (thetaMat t₁ t₂).det = (125 / 16 : ℝ) * (t₁ * t₂) ^ 2 := by
  unfold thetaMat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hdet : (LinearMap.toMatrix' heckeLin).det ^ 2 = 125 / 16 := by
    rw [LinearMap.det_toMatrix']
    exact heckeLin_det_sq
  calc (LinearMap.toMatrix' heckeLin).det * (t₁ * t₁ * t₂ * t₂) * (LinearMap.toMatrix' heckeLin).det
      = (LinearMap.toMatrix' heckeLin).det ^ 2 * (t₁ * t₂) ^ 2 := by ring
    _ = (125 / 16 : ℝ) * (t₁ * t₂) ^ 2 := by rw [hdet]

/-- Exact lattice density constant `c_K = 4 / (5 * √5)` for `ζ_K` theta inversion. -/
noncomputable def thetaDensityConst : ℝ := 4 / (5 * Real.sqrt 5)

lemma thetaDensityConst_pos : 0 < thetaDensityConst := by
  unfold thetaDensityConst; positivity

lemma thetaMat_det_rpow_neg_half {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ((thetaMat t₁ t₂).det) ^ (-(1 / 2 : ℝ)) = thetaDensityConst / (t₁ * t₂) := by
  rw [thetaMat_det]
  have h125 : (125 / 16 : ℝ) * (t₁ * t₂) ^ 2 = ((5 * Real.sqrt 5 / 4) * (t₁ * t₂)) ^ 2 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; ring
  rw [h125]
  have hpos : 0 < (5 * Real.sqrt 5 / 4) * (t₁ * t₂) := by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
  norm_num
  rw [Real.rpow_neg_one]
  unfold thetaDensityConst
  field_simp

/-- Scaled matrix `q^2 • thetaMat t₁ t₂` for congruence classes modulo `q`. -/
noncomputable def thetaModMat (q : ℕ) (t₁ t₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((q : ℝ) ^ 2) • thetaMat t₁ t₂

lemma thetaQuad_modMat (q : ℕ) (t₁ t₂ : ℝ) (v : Fin 4 → ℝ) :
    thetaQuad (thetaModMat q t₁ t₂) v = (q : ℝ) ^ 2 * thetaQuad (thetaMat t₁ t₂) v := by
  unfold thetaQuad thetaModMat
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma thetaPosDef_modMat {q : ℕ} [NeZero q] {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ThetaPosDef (thetaModMat q t₁ t₂) := by
  have hq : (0 : ℝ) < (q : ℝ) ^ 2 := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  have hM := thetaPosDef_thetaMat ht₁ ht₂
  refine ⟨?_, fun x hx => ?_⟩
  · unfold thetaModMat; change (((q : ℝ) ^ 2) • thetaMat t₁ t₂).transpose = _
    rw [Matrix.transpose_smul, hM.1]
  · rw [thetaQuad_modMat]; exact mul_pos hq (hM.2 x hx)

lemma thetaModMat_det_rpow_neg_half {q : ℕ} [NeZero q] {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    ((thetaModMat q t₁ t₂).det) ^ (-(1 / 2 : ℝ)) = thetaDensityConst / ((q : ℝ) ^ 4 * (t₁ * t₂)) := by
  unfold thetaModMat
  rw [Matrix.det_smul, Fintype.card_fin]
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdet_pos : 0 < (thetaMat t₁ t₂).det := thetaPosDef_det_pos (thetaPosDef_thetaMat ht₁ ht₂)
  rw [Real.mul_rpow (by positivity) hdet_pos.le, thetaMat_det_rpow_neg_half ht₁ ht₂]
  have hqpow : (((q : ℝ) ^ 2) ^ 4) ^ (-(1 / 2 : ℝ)) = ((q : ℝ) ^ 4)⁻¹ := by
    rw [← pow_mul, show 2 * 4 = 8 by norm_num, ← Real.rpow_natCast _ 8, ← Real.rpow_mul hqpos.le,
      show ((8 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hqpos.le, Real.rpow_natCast]
  rw [hqpow]
  field_simp

lemma theta_natCast_mul_coords (k : ℕ) (y : Cyc5) :
    (k : Cyc5) * y = ⟨(k : ℤ) * y.c0, (k : ℤ) * y.c1, (k : ℤ) * y.c2, (k : ℤ) * y.c3⟩ := by
  apply Cyc5.ext <;> simp [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3]

lemma theta_heckeCoord_natCast_mul (k : ℕ) (y : Cyc5) :
    heckeCoord ((k : Cyc5) * y) = (k : ℝ) • heckeCoord y := by
  rw [theta_natCast_mul_coords]
  ext j; fin_cases j <;> simp [heckeCoord]

lemma theta_heckeCoord_add (a b : Cyc5) :
    heckeCoord (a + b) = heckeCoord a + heckeCoord b := by
  ext j; fin_cases j <;> simp [heckeCoord]

set_option maxHeartbeats 400000 in
/-- 4D Poisson summation on a single congruence coset `r + q * Cyc5`. -/
theorem theta_coset_poisson (q : ℕ) [NeZero q] (r : Cyc5) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (∑' x : Cyc5,
      Complex.exp (-Real.pi * ((t₁ * ‖emb1 (r + (q : Cyc5) * x)‖ ^ 2 +
        t₂ * ‖emb2 (r + (q : Cyc5) * x)‖ ^ 2 : ℝ) : ℂ))) =
    ((thetaDensityConst / ((q : ℝ) ^ 4 * (t₁ * t₂)) : ℝ) : ℂ) *
      ∑' m : Fin 4 → ℤ,
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hA := thetaPosDef_modMat (q := q) ht₁ ht₂
  let v : Fin 4 → ℝ := fun i => heckeCoord r i / (q : ℝ)
  have hpois := theta_gaussian_poisson hA v 0
  rw [thetaModMat_det_rpow_neg_half ht₁ ht₂] at hpois
  rw [← thetaCyc5Equiv.symm.tsum_eq]
  have hlhs : (∑' n : Fin 4 → ℤ,
      Complex.exp (-Real.pi * ((t₁ * ‖emb1 (r + (q : Cyc5) * thetaCyc5Equiv.symm n)‖ ^ 2 +
        t₂ * ‖emb2 (r + (q : Cyc5) * thetaCyc5Equiv.symm n)‖ ^ 2 : ℝ) : ℂ))) =
      ∑' n : Fin 4 → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i : Fin 4, (0 : Fin 4 → ℝ) i * ((n i : ℝ) + v i) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂) (fun i => (n i : ℝ) + v i) : ℂ)) := by
    refine tsum_congr fun n => ?_
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero,
      zero_sub, neg_mul]
    refine congrArg (fun x : ℝ => Complex.exp (-((Real.pi : ℂ) * (x : ℂ)))) ?_
    -- Check heckeCoord (r + q * x) = q • (n + v)
    have hcoord : heckeCoord (r + (q : Cyc5) * thetaCyc5Equiv.symm n) =
        (q : ℝ) • (fun i : Fin 4 => (n i : ℝ) + v i) := by
      ext i
      rw [theta_heckeCoord_add, theta_heckeCoord_natCast_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
      have hn : heckeCoord (thetaCyc5Equiv.symm n) i = (n i : ℝ) := by
        fin_cases i <;> simp [heckeCoord, thetaCyc5Equiv]
      rw [hn, mul_add, mul_div_cancel₀ _ hqpos.ne']
      ring
    have he1 : emb1 (r + (q : Cyc5) * thetaCyc5Equiv.symm n) =
        (q : ℂ) * heckeEmb1 (fun i => (n i : ℝ) + v i) := by
      rw [← heckeEmb1_coord, hcoord, heckeEmb1_smul, Complex.ofReal_natCast]
    have he2 : emb2 (r + (q : Cyc5) * thetaCyc5Equiv.symm n) =
        (q : ℂ) * heckeEmb2 (fun i => (n i : ℝ) + v i) := by
      rw [← heckeEmb2_coord, hcoord, heckeEmb2_smul, Complex.ofReal_natCast]
    rw [he1, he2, norm_mul, norm_mul, Complex.norm_natCast, mul_pow, mul_pow,
      thetaQuad_modMat, thetaQuad_thetaMat]
    ring
  rw [hlhs, hpois]
  exact congrArg (((thetaDensityConst / ((q : ℝ) ^ 4 * (t₁ * t₂)) : ℝ) : ℂ) * ·)
    (tsum_congr fun m => by simp only [Pi.zero_apply, sub_zero, v])

/-- Hecke theta function `Θ(q, χ; t₁, t₂) = ∑_{x ∈ Cyc5} χ(x) exp(-π (t₁ ‖emb1 x‖^2 + t₂ ‖emb2 x‖^2))`. -/
noncomputable def heckeTheta (q : ℕ) (χ : hecke_Char q) (t₁ t₂ : ℝ) : ℂ :=
  ∑' x : Cyc5, hecke_charEval χ x *
    Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))

lemma theta_summable_heckeTheta (q : ℕ) [NeZero q] (χ : hecke_Char q) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    Summable (fun x : Cyc5 => hecke_charEval χ x *
      Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))) := by
  rw [← thetaCyc5Equiv.symm.summable_iff]
  obtain ⟨c, hc, hbd⟩ := thetaPosDef_coercive (thetaPosDef_thetaMat ht₁ ht₂)
  refine Summable.of_norm_bounded
    (g := fun n : Fin 4 → ℤ => Real.exp (-(Real.pi * c) * ∑ i : Fin 4, ((n i : ℝ) + 0) ^ 2))
    (theta_summable_gaussian_fin (mul_pos Real.pi_pos hc) 0) (fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [norm_mul, Complex.norm_exp]
  have hre : (-Real.pi * ((t₁ * ‖emb1 (thetaCyc5Equiv.symm n)‖ ^ 2 +
      t₂ * ‖emb2 (thetaCyc5Equiv.symm n)‖ ^ 2 : ℝ) : ℂ)).re =
      -Real.pi * (t₁ * ‖emb1 (thetaCyc5Equiv.symm n)‖ ^ 2 +
        t₂ * ‖emb2 (thetaCyc5Equiv.symm n)‖ ^ 2) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  calc ‖hecke_charEval χ (thetaCyc5Equiv.symm n)‖ *
        Real.exp (-Real.pi * (t₁ * ‖emb1 (thetaCyc5Equiv.symm n)‖ ^ 2 +
          t₂ * ‖emb2 (thetaCyc5Equiv.symm n)‖ ^ 2))
      ≤ 1 * Real.exp (-Real.pi * (t₁ * ‖emb1 (thetaCyc5Equiv.symm n)‖ ^ 2 +
          t₂ * ‖emb2 (thetaCyc5Equiv.symm n)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (hecke_norm_charEval_le_one χ _) (Real.exp_pos _).le
    _ = Real.exp (-Real.pi * thetaQuad (thetaMat t₁ t₂) (fun i => (n i : ℝ))) := by
        rw [one_mul, thetaQuad_thetaMat]
        have h1 : heckeEmb1 (fun i => (n i : ℝ)) = emb1 (thetaCyc5Equiv.symm n) := by
          rw [← heckeEmb1_coord]; congr 1; ext i; fin_cases i <;> simp [heckeCoord, thetaCyc5Equiv]
        have h2 : heckeEmb2 (fun i => (n i : ℝ)) = emb2 (thetaCyc5Equiv.symm n) := by
          rw [← heckeEmb2_coord]; congr 1; ext i; fin_cases i <;> simp [heckeCoord, thetaCyc5Equiv]
        rw [h1, h2]
    _ ≤ Real.exp (-(Real.pi * c) * ∑ i : Fin 4, ((n i : ℝ) + 0) ^ 2) := by
        apply Real.exp_le_exp.mpr
        simp only [add_zero]
        have hb := hbd (fun i => (n i : ℝ))
        nlinarith [Real.pi_pos]

/-- Split `heckeTheta` into a finite sum over `r ∈ hecke_completeRep q` of coset theta sums. -/
lemma theta_heckeTheta_eq_sum_cosets (q : ℕ) [NeZero q] (χ : hecke_Char q) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    heckeTheta q χ t₁ t₂ =
      ∑ r ∈ hecke_completeRep q, hecke_charEval χ r *
        ∑' y : Cyc5, Complex.exp (-Real.pi * ((t₁ * ‖emb1 (r + (q : Cyc5) * y)‖ ^ 2 +
          t₂ * ‖emb2 (r + (q : Cyc5) * y)‖ ^ 2 : ℝ) : ℂ)) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqint : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq0
  -- Bijection (r ∈ hecke_completeRep q) × Cyc5 ≃ Cyc5 via (r, y) ↦ r + q * y
  let eMod : (hecke_completeRep q × Cyc5) ≃ Cyc5 :=
    { toFun := fun p => p.1.1 + (q : Cyc5) * p.2
      invFun := fun x =>
        let r : Cyc5 := ⟨x.c0 % (q : ℤ), x.c1 % (q : ℤ), x.c2 % (q : ℤ), x.c3 % (q : ℤ)⟩
        let y : Cyc5 := ⟨x.c0 / (q : ℤ), x.c1 / (q : ℤ), x.c2 / (q : ℤ), x.c3 / (q : ℤ)⟩
        have hr : r ∈ hecke_completeRep q := by
          simp only [hecke_completeRep, Finset.mem_image, Finset.mem_product, Finset.mem_range]
          have hqpos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hq0)
          refine ⟨((((x.c0 % (q : ℤ)).toNat, (x.c1 % (q : ℤ)).toNat),
            (x.c2 % (q : ℤ)).toNat), (x.c3 % (q : ℤ)).toNat), ?_, ?_⟩
          · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
              exact Int.toNat_lt (Int.emod_nonneg _ hqint) |>.mpr (Int.emod_lt_of_pos _ hqpos)
          · apply Cyc5.ext <;> simp [r, Int.toNat_of_nonneg (Int.emod_nonneg _ hqint)]
        (⟨r, hr⟩, y)
      left_inv := fun ⟨⟨r, hr⟩, y⟩ => by
        simp only [hecke_completeRep, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hr
        rcases hr with ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, rfl⟩
        ext
        · apply Cyc5.ext <;> simp [theta_natCast_mul_coords, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha0 : (a0 : ℤ) < q),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha1 : (a1 : ℤ) < q),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha2 : (a2 : ℤ) < q),
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha3 : (a3 : ℤ) < q)]
        · apply Cyc5.ext <;> simp [theta_natCast_mul_coords, Int.add_mul_ediv_left _ _ hqint,
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha0 : (a0 : ℤ) < q),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha1 : (a1 : ℤ) < q),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha2 : (a2 : ℤ) < q),
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha3 : (a3 : ℤ) < q)]
      right_inv := fun x => by
        dsimp only
        rw [theta_natCast_mul_coords]
        apply Cyc5.ext <;> simp [Int.emod_add_mul_ediv] }
  unfold heckeTheta
  rw [← eMod.tsum_eq]
  have hsum : Summable (fun p : hecke_completeRep q × Cyc5 =>
      hecke_charEval χ (eMod p) *
        Complex.exp (-Real.pi * ((t₁ * ‖emb1 (eMod p)‖ ^ 2 + t₂ * ‖emb2 (eMod p)‖ ^ 2 : ℝ) : ℂ))) :=
    eMod.summable_iff.mpr (theta_summable_heckeTheta q χ ht₁ ht₂)
  rw [hsum.tsum_prod' (fun r => hsum.comp_injective (fun y1 y2 h => by cases h; rfl)),
    tsum_fintype, ← Finset.sum_attach (hecke_completeRep q)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  have hchar : hecke_charEval χ (r.1 + (q : Cyc5) * y) = hecke_charEval χ r.1 := by
    apply hecke_charEval_eq_of_dvd
    exact ⟨y, by ring⟩
  simp [eMod, hchar]

/-! ### Section 5: Uniform Exponential Decay Bounds on the Unit Strip `λ ∈ [0, 4 log φ]` -/

/-- Tail bound for a 1D integer Gaussian sum `∑_{n ∈ ℤ} exp(-c n^2)` when `c ≥ c₀ > 0`. -/
lemma theta_1d_gaussian_sum_le {c c₀ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) :
    ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) ≤ 1 + 2 / (1 - Real.exp (-c₀)) := by
  have hpos : 0 < c := lt_of_lt_of_le hc₀ hc
  have hgeom : Summable (fun k : ℕ => Real.exp (-c₀) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hsum_nat : Summable (fun k : ℕ => Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hnat_le : ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (1 - Real.exp (-c₀)) := by
    calc ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑' k : ℕ, Real.exp (-c₀) ^ k := by
          refine hsum_nat.tsum_le_tsum (fun k => ?_) hgeom
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith
      _ = (1 - Real.exp (-c₀))⁻¹ := tsum_geometric_of_lt_one (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by linarith))
      _ = 1 / (1 - Real.exp (-c₀)) := by rw [one_div]
  have hsplit : ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2) =
      1 + 2 * ∑' k : ℕ, Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have hsum_neg : Summable (fun k : ℕ => Real.exp (-c * ((-(k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) := by
      refine hsum_nat.congr fun k => ?_
      congr 1; push_cast; ring
    have h0 := tsum_of_add_one_of_neg_add_one (f := fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2))
      (by simpa using hsum_nat) (by simpa [Int.negSucc_eq] using hsum_neg)
    rw [h0]
    have hneg : ∀ k : ℕ, Real.exp (-c * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
        Real.exp (-c * (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2) := fun k => by
      congr 1; push_cast; ring
    have hpos_k : ∀ k : ℕ, Real.exp (-c * (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2) =
        Real.exp (-c * ((k + 1 : ℕ) : ℝ) ^ 2) := fun k => by
      push_cast; rfl
    simp_rw [hneg, hpos_k]
    simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero]
    ring
  rw [hsplit]
  have h2 : 2 * (1 / (1 - Real.exp (-c₀))) = 2 / (1 - Real.exp (-c₀)) := by ring
  linarith

/-- Uniform nonzero-lattice Gaussian tail bound in dimension 4:
for `0 < c₀ ≤ c`, `∑_{m ≠ 0} exp(-c * ∑ i, (m i)^2) ≤ C(c₀) * exp(-c / 2)`. -/
lemma theta_4d_nonzero_gaussian_le {c c₀ : ℝ} (hc₀ : 0 < c₀) (hc : c₀ ≤ c) :
    ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℝ) else Real.exp (-c * ∑ i : Fin 4, (m i : ℝ) ^ 2)) ≤
      (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-c / 2) := by
  have hpos : 0 < c := lt_of_lt_of_le hc₀ hc
  have hsum_half : Summable (fun m : Fin 4 → ℤ =>
      Real.exp (-(c / 2) * ∑ i : Fin 4, (m i : ℝ) ^ 2)) := by
    simpa using theta_summable_gaussian_fin (half_pos hpos) (0 : Fin 4 → ℝ)
  have hsum_full : Summable (fun m : Fin 4 → ℤ =>
      if m = 0 then (0 : ℝ) else Real.exp (-c * ∑ i : Fin 4, (m i : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
      (hsum_half.mul_right (Real.exp (-c / 2)))
    split_ifs with hm
    · positivity
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hge1 : (1 : ℝ) ≤ ∑ i : Fin 4, (m i : ℝ) ^ 2 := by
        have hex : ∃ i : Fin 4, m i ≠ 0 := by
          by_contra hall; exact hm (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
        rcases hex with ⟨i, hi⟩
        have h1 : (1 : ℤ) ≤ (m i) ^ 2 := by
          have ha1 : (1 : ℤ) ≤ ((m i).natAbs : ℤ) := by
            exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
          have hsq : (m i) ^ 2 = ((m i).natAbs : ℤ) ^ 2 := (Int.natAbs_sq (m i)).symm
          rw [hsq]; nlinarith
        have h1r : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by exact_mod_cast h1
        exact h1r.trans (Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i))
      nlinarith
  have hprod_eq : ∑' m : Fin 4 → ℤ, Real.exp (-(c / 2) * ∑ i : Fin 4, (m i : ℝ) ^ 2) =
      (∑' n : ℤ, Real.exp (-(c / 2) * (n : ℝ) ^ 2)) ^ 4 := by
    let e4 : (ℤ × ℤ × ℤ × ℤ) ≃ (Fin 4 → ℤ) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
        invFun := fun m => (m 0, m 1, m 2, m 3)
        left_inv := fun ⟨a, b, c, d⟩ => rfl
        right_inv := fun m => by ext i; fin_cases i <;> rfl }
    rw [← e4.tsum_eq]
    have hfac : ∀ p : ℤ × ℤ × ℤ × ℤ,
        Real.exp (-(c / 2) * ∑ i : Fin 4, (e4 p i : ℝ) ^ 2) =
        Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) *
          (Real.exp (-(c / 2) * (p.2.1 : ℝ) ^ 2) *
            (Real.exp (-(c / 2) * (p.2.2.1 : ℝ) ^ 2) *
              Real.exp (-(c / 2) * (p.2.2.2 : ℝ) ^ 2))) := by
      intro ⟨a, b, d, e'⟩
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; rw [Fin.sum_univ_four]; simp [e4]; ring
    simp_rw [hfac]
    have h1d : Summable (fun n : ℤ => Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
      simpa using theta_summable_gaussian_1d (half_pos hpos) 0
    have h2d := h1d.mul_of_nonneg h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    have h3d := h1d.mul_of_nonneg h2d (fun _ => (Real.exp_pos _).le) (fun _ => by positivity)
    have h4d := h1d.mul_of_nonneg h3d (fun _ => (Real.exp_pos _).le) (fun _ => by positivity)
    have h2eq : (∑' p : ℤ × ℤ, Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) *
          Real.exp (-(c / 2) * (p.2 : ℝ) ^ 2)) =
        (∑' n : ℤ, Real.exp (-(c / 2) * (n : ℝ) ^ 2)) *
          (∑' n : ℤ, Real.exp (-(c / 2) * (n : ℝ) ^ 2)) :=
      (h1d.tsum_mul_tsum h1d h2d).symm
    have h3eq : (∑' p : ℤ × ℤ × ℤ, Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) *
          (Real.exp (-(c / 2) * (p.2.1 : ℝ) ^ 2) * Real.exp (-(c / 2) * (p.2.2 : ℝ) ^ 2))) =
        (∑' n : ℤ, Real.exp (-(c / 2) * (n : ℝ) ^ 2)) *
          (∑' p : ℤ × ℤ, Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) * Real.exp (-(c / 2) * (p.2 : ℝ) ^ 2)) :=
      (h1d.tsum_mul_tsum h2d h3d).symm
    have h4eq : (∑' p : ℤ × ℤ × ℤ × ℤ, Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) *
          (Real.exp (-(c / 2) * (p.2.1 : ℝ) ^ 2) *
            (Real.exp (-(c / 2) * (p.2.2.1 : ℝ) ^ 2) *
              Real.exp (-(c / 2) * (p.2.2.2 : ℝ) ^ 2)))) =
        (∑' n : ℤ, Real.exp (-(c / 2) * (n : ℝ) ^ 2)) *
          (∑' p : ℤ × ℤ × ℤ, Real.exp (-(c / 2) * (p.1 : ℝ) ^ 2) *
            (Real.exp (-(c / 2) * (p.2.1 : ℝ) ^ 2) * Real.exp (-(c / 2) * (p.2.2 : ℝ) ^ 2))) :=
      (h1d.tsum_mul_tsum h3d h4d).symm
    rw [h4eq, h3eq, h2eq]
    ring
  calc ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℝ) else Real.exp (-c * ∑ i : Fin 4, (m i : ℝ) ^ 2))
      ≤ ∑' m : Fin 4 → ℤ, Real.exp (-(c / 2) * ∑ i : Fin 4, (m i : ℝ) ^ 2) * Real.exp (-c / 2) := by
        refine hsum_full.tsum_le_tsum (fun m => ?_) (hsum_half.mul_right _)
        split_ifs with hm
        · positivity
        · rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hge1 : (1 : ℝ) ≤ ∑ i : Fin 4, (m i : ℝ) ^ 2 := by
            have hex : ∃ i : Fin 4, m i ≠ 0 := by
              by_contra hall; exact hm (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
            rcases hex with ⟨i, hi⟩
            have h1 : (1 : ℤ) ≤ (m i) ^ 2 := by
              have ha1 : (1 : ℤ) ≤ ((m i).natAbs : ℤ) := by
                exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
              have hsq : (m i) ^ 2 = ((m i).natAbs : ℤ) ^ 2 := (Int.natAbs_sq (m i)).symm
              rw [hsq]; nlinarith
            have h1r : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by exact_mod_cast h1
            exact h1r.trans (Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i))
          nlinarith
    _ = (∑' m : Fin 4 → ℤ, Real.exp (-(c / 2) * ∑ i : Fin 4, (m i : ℝ) ^ 2)) * Real.exp (-c / 2) :=
        tsum_mul_right
    _ = (∑' n : ℤ, Real.exp (-(c / 2) * (n : ℝ) ^ 2)) ^ 4 * Real.exp (-c / 2) := by rw [hprod_eq]
    _ ≤ (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-c / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (tsum_nonneg fun _ => (Real.exp_pos _).le)
          (theta_1d_gaussian_sum_le (half_pos hc₀) (by linarith)) 4

/-- **Large-`u` Uniform Exponential Decay of `heckeTheta`**:
For any `q ≥ 1`, `χ : hecke_Char q`, `u ≥ 1`, `λ ∈ [0, 4 log φ]`,
`‖heckeTheta q χ (u e^(λ/2)) (u e^(-λ/2)) - hecke_charEval χ 0‖ ≤ C * exp(-c * u)`. -/
theorem theta_heckeTheta_large_u (q : ℕ) [NeZero q] (χ : hecke_Char q) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (u l : ℝ), 1 ≤ u → 0 ≤ l → l ≤ 4 * Real.log phi →
      ‖heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) -
        hecke_charEval χ 0‖ ≤ C * Real.exp (-c * u) := by
  have hphi_pos : 0 < phi := phi_pos
  let c₀ : ℝ := Real.pi / (2 * phi ^ 2)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨(1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4, c₀ / 2, ?_, half_pos hc₀, ?_⟩
  · have hlt : Real.exp (-(c₀ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 0 < 1 + 2 / (1 - Real.exp (-(c₀ / 2))) := by
      have : 0 < 1 - Real.exp (-(c₀ / 2)) := by linarith
      positivity
    positivity
  · intro u l hu hl0 hl1
    set t₁ : ℝ := u * Real.exp (l / 2)
    set t₂ : ℝ := u * Real.exp (-(l / 2))
    have ht₁ : 0 < t₁ := mul_pos (by linarith) (Real.exp_pos _)
    have ht₂ : 0 < t₂ := mul_pos (by linarith) (Real.exp_pos _)
    have hexp_lo2 : (phi ^ 2)⁻¹ ≤ Real.exp (-(l / 2)) := by
      rw [← Real.exp_log (pow_pos phi_pos 2), ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]; push_cast; linarith
    have ht_lo : u / phi ^ 2 ≤ min t₁ t₂ := by
      rw [le_min_iff]
      constructor
      · have h1 : (phi ^ 2)⁻¹ ≤ Real.exp (l / 2) := by
          exact (inv_le_one_of_one_le₀ (by nlinarith [phi_gt_one])).trans (Real.one_le_exp (by linarith))
        calc u / phi ^ 2 = u * (phi ^ 2)⁻¹ := by ring
          _ ≤ u * Real.exp (l / 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      · calc u / phi ^ 2 = u * (phi ^ 2)⁻¹ := by ring
          _ ≤ u * Real.exp (-(l / 2)) := mul_le_mul_of_nonneg_left hexp_lo2 (by linarith)
    -- Isolate the x = 0 term from heckeTheta
    have hsum := theta_summable_heckeTheta q χ ht₁ ht₂
    have hsub : heckeTheta q χ t₁ t₂ - hecke_charEval χ 0 =
        ∑' x : Cyc5, (if x = 0 then (0 : ℂ) else
          hecke_charEval χ x * Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))) := by
      unfold heckeTheta
      have h0 : hecke_charEval χ 0 =
          hecke_charEval χ 0 * Complex.exp (-Real.pi * ((t₁ * ‖emb1 0‖ ^ 2 + t₂ * ‖emb2 0‖ ^ 2 : ℝ) : ℂ)) := by
        simp
      have hsplit : ∑' x : Cyc5, hecke_charEval χ x *
            Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ)) =
          (hecke_charEval χ 0 *
            Complex.exp (-Real.pi * ((t₁ * ‖emb1 0‖ ^ 2 + t₂ * ‖emb2 0‖ ^ 2 : ℝ) : ℂ))) +
          ∑' x : Cyc5, (if x = 0 then (0 : ℂ) else
            hecke_charEval χ x * Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))) := by
        have hsing : Summable (fun x : Cyc5 => if x = 0 then
            hecke_charEval χ 0 * Complex.exp (-Real.pi * ((t₁ * ‖emb1 0‖ ^ 2 + t₂ * ‖emb2 0‖ ^ 2 : ℝ) : ℂ)) else 0) :=
          (hasSum_ite_eq (0 : Cyc5) _).summable
        have hrem : Summable (fun x : Cyc5 => if x = 0 then (0 : ℂ) else
            hecke_charEval χ x * Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))) := by
          have heq : (fun x : Cyc5 => if x = 0 then (0 : ℂ) else
              hecke_charEval χ x * Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))) =
              fun x => (hecke_charEval χ x *
                Complex.exp (-Real.pi * ((t₁ * ‖emb1 x‖ ^ 2 + t₂ * ‖emb2 x‖ ^ 2 : ℝ) : ℂ))) -
                (if x = 0 then hecke_charEval χ 0 *
                  Complex.exp (-Real.pi * ((t₁ * ‖emb1 0‖ ^ 2 + t₂ * ‖emb2 0‖ ^ 2 : ℝ) : ℂ)) else 0) := by
            ext x; by_cases hx : x = 0 <;> simp [hx]
          rw [heq]; exact hsum.sub hsing
        rw [← tsum_ite_eq (0 : Cyc5) (fun _ => hecke_charEval χ 0 *
            Complex.exp (-Real.pi * ((t₁ * ‖emb1 0‖ ^ 2 + t₂ * ‖emb2 0‖ ^ 2 : ℝ) : ℂ))),
          ← hsing.tsum_add hrem]
        refine tsum_congr fun x => by by_cases hx : x = 0 <;> simp [hx]
      rw [hsplit, ← h0]; ring
    rw [hsub, ← thetaCyc5Equiv.symm.tsum_eq]
    have hnorm_le : ∀ m : Fin 4 → ℤ,
        ‖if thetaCyc5Equiv.symm m = 0 then (0 : ℂ) else
          hecke_charEval χ (thetaCyc5Equiv.symm m) *
            Complex.exp (-Real.pi * ((t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
              t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2 : ℝ) : ℂ))‖ ≤
        if m = 0 then (0 : ℝ) else Real.exp (-(c₀ * u) * ∑ i : Fin 4, (m i : ℝ) ^ 2) := by
      intro m
      have h0iff : thetaCyc5Equiv.symm m = 0 ↔ m = 0 := by
        constructor
        · intro h; ext j
          have hj := congrArg (fun x : Cyc5 => ![x.c0, x.c1, x.c2, x.c3] j) h
          fin_cases j <;> simpa [thetaCyc5Equiv] using hj
        · intro h; subst h; rfl
      by_cases hm : m = 0
      · subst hm
        have h0 : thetaCyc5Equiv.symm 0 = 0 := rfl
        simp [h0]
      · simp only [mt h0iff.mp hm, hm, ↓reduceIte]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-Real.pi * ((t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
            t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2 : ℝ) : ℂ)).re =
            -Real.pi * (t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
              t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2) := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        calc ‖hecke_charEval χ (thetaCyc5Equiv.symm m)‖ *
              Real.exp (-Real.pi * (t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
                t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2))
            ≤ 1 * Real.exp (-Real.pi * (t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
                t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right (hecke_norm_charEval_le_one χ _) (Real.exp_pos _).le
          _ ≤ Real.exp (-(c₀ * u) * ∑ i : Fin 4, (m i : ℝ) ^ 2) := by
              rw [one_mul]; apply Real.exp_le_exp.mpr
              have hcoord := coord_sq_sum_le_two_normSq_sum (thetaCyc5Equiv.symm m)
              have hmsum : ∑ i : Fin 4, (m i : ℝ) ^ 2 =
                  ((thetaCyc5Equiv.symm m).c0 : ℝ) ^ 2 + ((thetaCyc5Equiv.symm m).c1 : ℝ) ^ 2 +
                  ((thetaCyc5Equiv.symm m).c2 : ℝ) ^ 2 + ((thetaCyc5Equiv.symm m).c3 : ℝ) ^ 2 := by
                rw [Fin.sum_univ_four]; rfl
              have hqt : (u / phi ^ 2) * (‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
                  ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2) ≤
                  t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 + t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2 := by
                have h1 : u / phi ^ 2 ≤ t₁ := ht_lo.trans (min_le_left _ _)
                have h2 : u / phi ^ 2 ≤ t₂ := ht_lo.trans (min_le_right _ _)
                nlinarith [sq_nonneg ‖emb1 (thetaCyc5Equiv.symm m)‖,
                  sq_nonneg ‖emb2 (thetaCyc5Equiv.symm m)‖]
              have hc_eq : c₀ * u = Real.pi * (u / phi ^ 2) / 2 := by dsimp [c₀]; ring
              rw [hc_eq, hmsum]
              have hstep1 : Real.pi * (u / phi ^ 2) / 2 *
                  (((thetaCyc5Equiv.symm m).c0 : ℝ) ^ 2 + ((thetaCyc5Equiv.symm m).c1 : ℝ) ^ 2 +
                   ((thetaCyc5Equiv.symm m).c2 : ℝ) ^ 2 + ((thetaCyc5Equiv.symm m).c3 : ℝ) ^ 2) ≤
                  Real.pi * ((u / phi ^ 2) * (‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
                    ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2)) := by
                have hpiu : 0 ≤ Real.pi * (u / phi ^ 2) := by positivity
                nlinarith [hcoord]
              nlinarith [Real.pi_pos, hqt, hstep1]
    have hsum_rhs : Summable (fun m : Fin 4 → ℤ =>
        if m = 0 then (0 : ℝ) else Real.exp (-(c₀ * u) * ∑ i : Fin 4, (m i : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
        (by simpa using theta_summable_gaussian_fin (mul_pos hc₀ (by linarith : 0 < u)) (0 : Fin 4 → ℝ))
      split_ifs
      · positivity
      · exact le_of_eq (by ring_nf)
    calc ‖∑' m : Fin 4 → ℤ, (if thetaCyc5Equiv.symm m = 0 then (0 : ℂ) else
            hecke_charEval χ (thetaCyc5Equiv.symm m) *
              Complex.exp (-Real.pi * ((t₁ * ‖emb1 (thetaCyc5Equiv.symm m)‖ ^ 2 +
                t₂ * ‖emb2 (thetaCyc5Equiv.symm m)‖ ^ 2 : ℝ) : ℂ)))‖
        ≤ ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℝ) else
            Real.exp (-(c₀ * u) * ∑ i : Fin 4, (m i : ℝ) ^ 2)) :=
          (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_rhs hnorm_le).norm).trans
            ((Summable.of_norm_bounded hsum_rhs hnorm_le).norm.tsum_le_tsum hnorm_le hsum_rhs)
      _ ≤ (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ * u) / 2) :=
          theta_4d_nonzero_gaussian_le hc₀ (le_mul_of_one_le_right hc₀.le hu)
      _ = (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) * u) := by
          congr 2; ring

set_option maxHeartbeats 400000 in
/-- **Small-`u` Uniform Exponential Decay via 4D Poisson Summation**:
For any `q ≥ 1`, `χ : hecke_Char q`, `0 < u ≤ 1`, `λ ∈ [0, 4 log φ]`,
`‖heckeTheta q χ (u e^(λ/2)) (u e^(-λ/2)) - (if χ = 1 then cTotientNat q * c_K / (q^4 * u^2) else 0)‖ ≤ (C / u^2) * exp(-c / u)`. -/
theorem theta_heckeTheta_small_u (q : ℕ) [NeZero q] (χ : hecke_Char q) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (u l : ℝ), 0 < u → u ≤ 1 → 0 ≤ l → l ≤ 4 * Real.log phi →
      ‖heckeTheta q χ (u * Real.exp (l / 2)) (u * Real.exp (-(l / 2))) -
        (if χ = 1 then (((cTotientNat q : ℝ) * thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) : ℝ) : ℂ)
          else 0)‖ ≤
        (C / u ^ 2) * Real.exp (-c / u) := by
  have hphi_pos : 0 < phi := phi_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  let c₀ : ℝ := Real.pi / (3 * (q : ℝ) ^ 2 * phi ^ 2)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  let C : ℝ := thetaDensityConst * (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4
  have hC : 0 < C := by
    have hlt : Real.exp (-(c₀ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 0 < 1 + 2 / (1 - Real.exp (-(c₀ / 2))) := by
      have : 0 < 1 - Real.exp (-(c₀ / 2)) := by linarith
      positivity
    dsimp [C]; exact mul_pos thetaDensityConst_pos (pow_pos h1 4)
  refine ⟨C, c₀ / 2, hC, half_pos hc₀, fun u l hu0 hu1 hl0 hl1 => ?_⟩
  set t₁ : ℝ := u * Real.exp (l / 2)
  set t₂ : ℝ := u * Real.exp (-(l / 2))
  have ht₁ : 0 < t₁ := mul_pos hu0 (Real.exp_pos _)
  have ht₂ : 0 < t₂ := mul_pos hu0 (Real.exp_pos _)
  have htprod : t₁ * t₂ = u ^ 2 := by
    dsimp [t₁, t₂]
    calc u * Real.exp (l / 2) * (u * Real.exp (-(l / 2)))
        = u ^ 2 * (Real.exp (l / 2) * Real.exp (-(l / 2))) := by ring
      _ = u ^ 2 * Real.exp (l / 2 + -(l / 2)) := by rw [← Real.exp_add]
      _ = u ^ 2 := by simp
  -- Upper bound on thetaModMat q t₁ t₂ by (3 * q^2 * u * phi^2) • 1, hence lower bound on inverse!
  have hA := thetaPosDef_modMat (q := q) ht₁ ht₂
  let K : ℝ := 3 * (q : ℝ) ^ 2 * u * phi ^ 2
  have hK : 0 < K := by positivity
  have hB : ThetaPosDef (K • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    refine ⟨?_, fun v hv => ?_⟩
    · change (K • (1 : Matrix (Fin 4) (Fin 4) ℝ)).transpose = _
      rw [Matrix.transpose_smul, Matrix.transpose_one]
    · unfold thetaQuad
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hpos : 0 < dotProduct v v := by
        rw [dotProduct, Fin.sum_univ_four]
        have hex : ∃ i : Fin 4, v i ≠ 0 := by
          by_contra hall
          exact hv (funext fun i => not_not.mp fun hi => hall ⟨i, hi⟩)
        rcases hex with ⟨i, hi⟩
        fin_cases i <;>
          (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi;
           nlinarith [mul_self_pos.mpr hi, mul_self_nonneg (v 0), mul_self_nonneg (v 1),
            mul_self_nonneg (v 2), mul_self_nonneg (v 3)])
      exact mul_pos hK hpos
  have hAB : ∀ v : Fin 4 → ℝ, thetaQuad (thetaModMat q t₁ t₂) v ≤
      thetaQuad (K • (1 : Matrix (Fin 4) (Fin 4) ℝ)) v := by
    intro v
    rw [thetaQuad_modMat, thetaQuad_thetaMat]
    unfold thetaQuad
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have he1 : Real.exp (l / 2) ≤ phi ^ 2 := by
      rw [← Real.exp_log (pow_pos phi_pos 2)]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]; push_cast; linarith
    have he2 : Real.exp (-(l / 2)) ≤ phi ^ 2 :=
      (Real.exp_le_one_iff.mpr (by linarith)).trans (by nlinarith [phi_gt_one])
    have hqt : t₁ * ‖heckeEmb1 v‖ ^ 2 + t₂ * ‖heckeEmb2 v‖ ^ 2 ≤
        (u * phi ^ 2) * (‖heckeEmb1 v‖ ^ 2 + ‖heckeEmb2 v‖ ^ 2) := by
      have h1 : t₁ ≤ u * phi ^ 2 := mul_le_mul_of_nonneg_left he1 hu0.le
      have h2 : t₂ ≤ u * phi ^ 2 := mul_le_mul_of_nonneg_left he2 hu0.le
      nlinarith [sq_nonneg ‖heckeEmb1 v‖, sq_nonneg ‖heckeEmb2 v‖]
    have hnorm : ‖heckeEmb1 v‖ ^ 2 + ‖heckeEmb2 v‖ ^ 2 ≤ 3 * dotProduct v v := by
      rw [hecke_normSq_sum_eq, dotProduct, Fin.sum_univ_four]
      nlinarith [sq_nonneg (v 0 + v 1 + v 2 + v 3), sq_nonneg (v 0), sq_nonneg (v 1),
        sq_nonneg (v 2), sq_nonneg (v 3)]
    have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
    dsimp [K]
    nlinarith [mul_nonneg hu0.le (sq_nonneg phi)]
  have hinv_lb : ∀ m : Fin 4 → ℝ, K⁻¹ * (∑ i : Fin 4, (m i) ^ 2) ≤
      thetaQuad (thetaModMat q t₁ t₂)⁻¹ m := by
    intro m
    have hmono := thetaQuad_inv_mono hA hB hAB m
    have hBinv : (K • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ = K⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hK.ne', one_smul]
    rw [hBinv] at hmono
    unfold thetaQuad at hmono
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hmono
    have hdot : dotProduct m m = ∑ i : Fin 4, (m i) ^ 2 := by
      unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
    rwa [hdot] at hmono
  -- Apply theta_heckeTheta_eq_sum_cosets + theta_coset_poisson and separate m = 0
  rw [theta_heckeTheta_eq_sum_cosets q χ ht₁ ht₂]
  simp_rw [theta_coset_poisson q _ ht₁ ht₂, htprod]
  let pref : ℂ := ((thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) : ℝ) : ℂ)
  -- For each r, split ∑' m = 1 + ∑'_{m ≠ 0}
  have hcoset_split : ∀ r : Cyc5,
      ∑' m : Fin 4 → ℤ,
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)) =
      1 + ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))) := by
    intro r
    have hsum_m : Summable (fun m : Fin 4 → ℤ =>
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))) := by
      have h1 := theta_summable_cexp_quad (thetaPosDef_inv hA) 0 (fun i => heckeCoord r i / (q : ℝ))
      refine h1.congr fun m => ?_
      simp [mul_comm]
    have hsing : Summable (fun m : Fin 4 → ℤ => if m = 0 then (1 : ℂ) else 0) :=
      (hasSum_ite_eq (0 : Fin 4 → ℤ) (1 : ℂ)).summable
    have hrem : Summable (fun m : Fin 4 → ℤ => if m = 0 then (0 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))) := by
      have heq : (fun m : Fin 4 → ℤ => if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))) =
          fun m => Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)) -
            (if m = 0 then (1 : ℂ) else 0) := by
        ext m; by_cases hm : m = 0
        · subst hm; simp [thetaQuad]
        · simp [hm]
      rw [heq]; exact hsum_m.sub hsing
    rw [← tsum_ite_eq (0 : Fin 4 → ℤ) (fun _ => (1 : ℂ)), ← hsing.tsum_add hrem]
    refine tsum_congr fun m => by
      by_cases hm : m = 0
      · subst hm; simp [thetaQuad]
      · simp [hm]
  simp_rw [hcoset_split]
  have hmain_eq : ∑ r ∈ hecke_completeRep q, hecke_charEval χ r * (pref * (1 +
      ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))))) -
      (if χ = 1 then (((cTotientNat q : ℝ) * thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) : ℝ) : ℂ)
        else 0) =
    pref * ∑ r ∈ hecke_completeRep q, hecke_charEval χ r *
      ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
          Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))) := by
    have hsplit_sum : ∑ r ∈ hecke_completeRep q, hecke_charEval χ r * (pref * (1 +
        ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))))) =
      pref * (∑ r ∈ hecke_completeRep q, hecke_charEval χ r) +
      pref * ∑ r ∈ hecke_completeRep q, hecke_charEval χ r *
        ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit_sum, hecke_sum_completeRep_charEval]
    have hm0 : pref * (if χ = 1 then (cTotientNat q : ℂ) else 0) =
        if χ = 1 then (((cTotientNat q : ℝ) * thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) : ℝ) : ℂ)
        else 0 := by
      split_ifs with h1
      · dsimp [pref]; push_cast; ring
      · simp
    rw [hm0]; ring
  rw [hmain_eq, norm_mul]
  have hnorm_pref : ‖pref‖ = thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) := by
    dsimp [pref]
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg thetaDensityConst_pos.le (by positivity))]
  rw [hnorm_pref]
  -- Bound each r's nonzero dual sum by (1 + 2 / (1 - exp(-(c₀/2))))^4 * exp(-(c₀/2)/u)
  have htail_r : ∀ r : Cyc5,
      ‖hecke_charEval χ r *
        ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)))‖ ≤
      (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u) := by
    intro r
    rw [norm_mul]
    have hpt : ∀ m : Fin 4 → ℤ,
        ‖if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ))‖ ≤
        if m = 0 then (0 : ℝ) else Real.exp (-(c₀ / u) * ∑ i : Fin 4, (m i : ℝ) ^ 2) := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)).re =
            -Real.pi * thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) := by
          simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
          ring
        rw [hre]
        apply Real.exp_le_exp.mpr
        have hlb := hinv_lb (fun i => (m i : ℝ))
        have hKeq : Real.pi * K⁻¹ = c₀ / u := by dsimp [K, c₀]; field_simp
        rw [← hKeq]
        nlinarith [Real.pi_pos, hlb]
    have hsum_rhs : Summable (fun m : Fin 4 → ℤ =>
        if m = 0 then (0 : ℝ) else Real.exp (-(c₀ / u) * ∑ i : Fin 4, (m i : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
        (by simpa using theta_summable_gaussian_fin (div_pos hc₀ hu0) (0 : Fin 4 → ℝ))
      split_ifs
      · positivity
      · exact le_of_eq (by ring_nf)
    have hle_sum : ‖∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)))‖ ≤
        (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u) := by
      calc _ ≤ ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℝ) else
              Real.exp (-(c₀ / u) * ∑ i : Fin 4, (m i : ℝ) ^ 2)) :=
            (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_rhs hpt).norm).trans
              ((Summable.of_norm_bounded hsum_rhs hpt).norm.tsum_le_tsum hpt hsum_rhs)
        _ ≤ (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / u) / 2) :=
            theta_4d_nonzero_gaussian_le hc₀ (le_div_iff₀ hu0 |>.mpr (by nlinarith))
        _ = (1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u) := by
            congr 2; ring
    calc ‖hecke_charEval χ r‖ * _
        ≤ 1 * ((1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u)) :=
          mul_le_mul (hecke_norm_charEval_le_one χ r) hle_sum (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum_le : ‖∑ r ∈ hecke_completeRep q, hecke_charEval χ r *
        ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I *
              ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
            Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)))‖ ≤
      (q : ℝ) ^ 4 * ((1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u)) := by
    calc _ ≤ ∑ r ∈ hecke_completeRep q,
            ‖hecke_charEval χ r *
              ∑' m : Fin 4 → ℤ, (if m = 0 then (0 : ℂ) else
                Complex.exp (2 * Real.pi * Complex.I *
                    ((∑ i : Fin 4, (m i : ℝ) * (heckeCoord r i / (q : ℝ)) : ℝ) : ℂ) -
                  Real.pi * (thetaQuad (thetaModMat q t₁ t₂)⁻¹ (fun i => (m i : ℝ)) : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ hecke_completeRep q,
            ((1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u)) :=
          Finset.sum_le_sum fun r _ => htail_r r
      _ = (q : ℝ) ^ 4 * ((1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u)) := by
          rw [Finset.sum_const, hecke_card_completeRep, nsmul_eq_mul]; push_cast; rfl
  calc thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) *
        ‖∑ r ∈ hecke_completeRep q, _‖
      ≤ thetaDensityConst / ((q : ℝ) ^ 4 * u ^ 2) *
          ((q : ℝ) ^ 4 * ((1 + 2 / (1 - Real.exp (-(c₀ / 2)))) ^ 4 * Real.exp (-(c₀ / 2) / u))) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg thetaDensityConst_pos.le (by positivity))
    _ = (C / u ^ 2) * Real.exp (-(c₀ / 2) / u) := by
        dsimp [C]; field_simp

end Cyc5Mitsui
