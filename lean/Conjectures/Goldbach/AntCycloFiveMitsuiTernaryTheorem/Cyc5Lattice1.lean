import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared

/-!
# 4D Linear Embedding, Polar-Hyperbolic Jacobian, and Exact Sector Volumes for `Cyc5`

Establishes:
* The real linear embedding `heckeLin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)` sending
  `(c0, c1, c2, c3)` to `(Re emb1, Im emb1, Re emb2, Im emb2)`
* Exact Gram matrix `Aᵀ A = (5/2) I₄ - (1/2) J₄`, determinant `|det heckeLin| = 5 √5 / 4`,
  and linear equivalence `heckeLinEquiv`
* Continuous Grössencharakter weight `heckePsiC` and `heckePsi` with Lipschitz bounds
* Polar-hyperbolic change of variables `heckePolar` with constant Jacobian `|det| = 1/4`
* Exact Lebesgue volume of 4D sectors (`cyc5Rho` normalization) and exact fundamental-domain
  integral of `heckePsiC`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory Set

/-! ### Section 1: Continuous Embeddings, Gram Matrix, and Exact Determinant -/

/-- Coordinate vector of a `Cyc5` integer in `Fin 4 → ℝ`. -/
def heckeCoord (x : Cyc5) : Fin 4 → ℝ :=
  ![(x.c0 : ℝ), (x.c1 : ℝ), (x.c2 : ℝ), (x.c3 : ℝ)]

/-- First complex embedding extended to `Fin 4 → ℝ`. -/
noncomputable def heckeEmb1 (v : Fin 4 → ℝ) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * z1 + (v 2 : ℂ) * z1 ^ 2 + (v 3 : ℂ) * z1 ^ 3

/-- Second complex embedding extended to `Fin 4 → ℝ`. -/
noncomputable def heckeEmb2 (v : Fin 4 → ℝ) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * z2 + (v 2 : ℂ) * z2 ^ 2 + (v 3 : ℂ) * z2 ^ 3

lemma heckeEmb1_coord (x : Cyc5) : heckeEmb1 (heckeCoord x) = emb1 x := by
  simp [heckeEmb1, heckeCoord, emb1]

lemma heckeEmb2_coord (x : Cyc5) : heckeEmb2 (heckeCoord x) = emb2 x := by
  simp [heckeEmb2, heckeCoord, emb2]

lemma heckeEmb1_add (u v : Fin 4 → ℝ) :
    heckeEmb1 (u + v) = heckeEmb1 u + heckeEmb1 v := by
  simp only [heckeEmb1, Pi.add_apply, Complex.ofReal_add]; ring

lemma heckeEmb2_add (u v : Fin 4 → ℝ) :
    heckeEmb2 (u + v) = heckeEmb2 u + heckeEmb2 v := by
  simp only [heckeEmb2, Pi.add_apply, Complex.ofReal_add]; ring

lemma heckeEmb1_sub (u v : Fin 4 → ℝ) :
    heckeEmb1 (u - v) = heckeEmb1 u - heckeEmb1 v := by
  simp only [heckeEmb1, Pi.sub_apply, Complex.ofReal_sub]; ring

lemma heckeEmb2_sub (u v : Fin 4 → ℝ) :
    heckeEmb2 (u - v) = heckeEmb2 u - heckeEmb2 v := by
  simp only [heckeEmb2, Pi.sub_apply, Complex.ofReal_sub]; ring

lemma heckeEmb1_smul (a : ℝ) (v : Fin 4 → ℝ) :
    heckeEmb1 (a • v) = (a : ℂ) * heckeEmb1 v := by
  simp only [heckeEmb1, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

lemma heckeEmb2_smul (a : ℝ) (v : Fin 4 → ℝ) :
    heckeEmb2 (a • v) = (a : ℂ) * heckeEmb2 v := by
  simp only [heckeEmb2, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

lemma norm_heckeEmb1_le (v : Fin 4 → ℝ) :
    ‖heckeEmb1 v‖ ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
  unfold heckeEmb1
  calc ‖(v 0 : ℂ) + (v 1 : ℂ) * z1 + (v 2 : ℂ) * z1 ^ 2 + (v 3 : ℂ) * z1 ^ 3‖
      ≤ ‖(v 0 : ℂ) + (v 1 : ℂ) * z1 + (v 2 : ℂ) * z1 ^ 2‖ + ‖(v 3 : ℂ) * z1 ^ 3‖ := norm_add_le _ _
    _ ≤ ‖(v 0 : ℂ) + (v 1 : ℂ) * z1‖ + ‖(v 2 : ℂ) * z1 ^ 2‖ + ‖(v 3 : ℂ) * z1 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ) * z1‖ + ‖(v 2 : ℂ) * z1 ^ 2‖ + ‖(v 3 : ℂ) * z1 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ = |v 0| + |v 1| + |v 2| + |v 3| := by
        simp [norm_mul, norm_pow, norm_z1]

lemma norm_heckeEmb2_le (v : Fin 4 → ℝ) :
    ‖heckeEmb2 v‖ ≤ |v 0| + |v 1| + |v 2| + |v 3| := by
  unfold heckeEmb2
  calc ‖(v 0 : ℂ) + (v 1 : ℂ) * z2 + (v 2 : ℂ) * z2 ^ 2 + (v 3 : ℂ) * z2 ^ 3‖
      ≤ ‖(v 0 : ℂ) + (v 1 : ℂ) * z2 + (v 2 : ℂ) * z2 ^ 2‖ + ‖(v 3 : ℂ) * z2 ^ 3‖ := norm_add_le _ _
    _ ≤ ‖(v 0 : ℂ) + (v 1 : ℂ) * z2‖ + ‖(v 2 : ℂ) * z2 ^ 2‖ + ‖(v 3 : ℂ) * z2 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(v 0 : ℂ)‖ + ‖(v 1 : ℂ) * z2‖ + ‖(v 2 : ℂ) * z2 ^ 2‖ + ‖(v 3 : ℂ) * z2 ^ 3‖ := by
        gcongr; exact norm_add_le _ _
    _ = |v 0| + |v 1| + |v 2| + |v 3| := by
        simp [norm_mul, norm_pow, norm_z2]

/-- Real linear embedding `(c0, c1, c2, c3) ↦ (Re emb1, Im emb1, Re emb2, Im emb2)`. -/
noncomputable def heckeLin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![(heckeEmb1 v).re, (heckeEmb1 v).im, (heckeEmb2 v).re, (heckeEmb2 v).im]
  map_add' u v := by
    ext i; fin_cases i <;> simp [heckeEmb1_add, heckeEmb2_add]
  map_smul' a v := by
    ext i; fin_cases i <;> simp [heckeEmb1_smul, heckeEmb2_smul]

lemma heckeLin_apply_0 (v : Fin 4 → ℝ) : heckeLin v 0 = (heckeEmb1 v).re := rfl
lemma heckeLin_apply_1 (v : Fin 4 → ℝ) : heckeLin v 1 = (heckeEmb1 v).im := rfl
lemma heckeLin_apply_2 (v : Fin 4 → ℝ) : heckeLin v 2 = (heckeEmb2 v).re := rfl
lemma heckeLin_apply_3 (v : Fin 4 → ℝ) : heckeLin v 3 = (heckeEmb2 v).im := rfl

lemma hecke_normSq_sum_eq (v : Fin 4 → ℝ) :
    ‖heckeEmb1 v‖ ^ 2 + ‖heckeEmb2 v‖ ^ 2 =
      (5 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
      (1 / 2 : ℝ) * (v 0 + v 1 + v 2 + v 3) ^ 2 := by
  have h1 : ‖heckeEmb1 v‖ ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - (v 0 * v 1 + v 1 * v 2 + v 2 * v 3)) +
      ((v 0 * v 1 + v 1 * v 2 + v 2 * v 3) - (v 0 * v 2 + v 1 * v 3 + v 0 * v 3)) * phi := by
    have hmul : heckeEmb1 v * starRingEnd ℂ (heckeEmb1 v) =
        (((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - (v 0 * v 1 + v 1 * v 2 + v 2 * v 3)) +
          ((v 0 * v 1 + v 1 * v 2 + v 2 * v 3) - (v 0 * v 2 + v 1 * v 3 + v 0 * v 3)) * phi : ℝ) : ℂ) := by
      simp only [heckeEmb1, map_add, map_mul, map_pow, Complex.conj_ofReal, conj_z1]
      have h5 := z1_pow_five
      have h14 := z1_add_z1_pow_four
      have h23 := z1_sq_add_z1_cube
      have hp1 : (z1 + z1 ^ 4 : ℂ) = (phi : ℂ) - 1 := by simpa using h14
      have hp2 : (z1 ^ 2 + z1 ^ 3 : ℂ) = -(phi : ℂ) := by simpa using h23
      have h6 : z1 ^ 6 = z1 := by calc z1 ^ 6 = z1 ^ 5 * z1 := by ring
                                      _ = z1 := by rw [h5, one_mul]
      have h7 : z1 ^ 7 = z1 ^ 2 := by calc z1 ^ 7 = z1 ^ 5 * z1 ^ 2 := by ring
                                          _ = z1 ^ 2 := by rw [h5, one_mul]
      have h8 : z1 ^ 8 = z1 ^ 3 := by calc z1 ^ 8 = z1 ^ 5 * z1 ^ 3 := by ring
                                          _ = z1 ^ 3 := by rw [h5, one_mul]
      have h9 : z1 ^ 9 = z1 ^ 4 := by calc z1 ^ 9 = z1 ^ 5 * z1 ^ 4 := by ring
                                          _ = z1 ^ 4 := by rw [h5, one_mul]
      have h10 : z1 ^ 10 = 1 := by calc z1 ^ 10 = (z1 ^ 5) ^ 2 := by ring
                                       _ = 1 := by rw [h5, one_pow]
      have h11 : z1 ^ 11 = z1 := by calc z1 ^ 11 = z1 ^ 10 * z1 := by ring
                                        _ = z1 := by rw [h10, one_mul]
      have h12 : z1 ^ 12 = z1 ^ 2 := by calc z1 ^ 12 = z1 ^ 10 * z1 ^ 2 := by ring
                                            _ = z1 ^ 2 := by rw [h10, one_mul]
      have h13 : z1 ^ 13 = z1 ^ 3 := by calc z1 ^ 13 = z1 ^ 10 * z1 ^ 3 := by ring
                                            _ = z1 ^ 3 := by rw [h10, one_mul]
      have h14p : z1 ^ 14 = z1 ^ 4 := by calc z1 ^ 14 = z1 ^ 10 * z1 ^ 4 := by ring
                                             _ = z1 ^ 4 := by rw [h10, one_mul]
      have h15 : z1 ^ 15 = 1 := by calc z1 ^ 15 = (z1 ^ 5) ^ 3 := by ring
                                       _ = 1 := by rw [h5, one_pow]
      push_cast
      ring_nf
      rw [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14p, h15]
      linear_combination
        ((v 0 : ℂ) * v 1 + v 1 * v 2 + v 2 * v 3) * hp1 +
        ((v 0 : ℂ) * v 2 + v 1 * v 3 + v 0 * v 3) * hp2
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  have h2 : ‖heckeEmb2 v‖ ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - (v 0 * v 1 + v 1 * v 2 + v 2 * v 3)) +
      ((v 0 * v 1 + v 1 * v 2 + v 2 * v 3) - (v 0 * v 2 + v 1 * v 3 + v 0 * v 3)) * phiBar := by
    have hmul : heckeEmb2 v * starRingEnd ℂ (heckeEmb2 v) =
        (((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - (v 0 * v 1 + v 1 * v 2 + v 2 * v 3)) +
          ((v 0 * v 1 + v 1 * v 2 + v 2 * v 3) - (v 0 * v 2 + v 1 * v 3 + v 0 * v 3)) * phiBar : ℝ) : ℂ) := by
      simp only [heckeEmb2, map_add, map_mul, map_pow, Complex.conj_ofReal, conj_z2]
      have h5 := z2_pow_five
      have h14 := z2_add_z2_pow_four
      have h23 := z2_sq_add_z2_cube
      have hp := phi_add_phiBar
      have hp1 : (z2 + z2 ^ 4 : ℂ) = (phiBar : ℂ) - 1 := by
        have : ((-phi : ℝ) : ℂ) = (phiBar : ℂ) - 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; linarith
        rw [← this]; exact h14
      have hp2 : (z2 ^ 2 + z2 ^ 3 : ℂ) = -(phiBar : ℂ) := by
        have : ((phi - 1 : ℝ) : ℂ) = -(phiBar : ℂ) := by
          rw [← Complex.ofReal_neg]; congr 1; linarith
        rw [← this]; exact h23
      have h6 : z2 ^ 6 = z2 := by calc z2 ^ 6 = z2 ^ 5 * z2 := by ring
                                      _ = z2 := by rw [h5, one_mul]
      have h7 : z2 ^ 7 = z2 ^ 2 := by calc z2 ^ 7 = z2 ^ 5 * z2 ^ 2 := by ring
                                          _ = z2 ^ 2 := by rw [h5, one_mul]
      have h8 : z2 ^ 8 = z2 ^ 3 := by calc z2 ^ 8 = z2 ^ 5 * z2 ^ 3 := by ring
                                          _ = z2 ^ 3 := by rw [h5, one_mul]
      have h9 : z2 ^ 9 = z2 ^ 4 := by calc z2 ^ 9 = z2 ^ 5 * z2 ^ 4 := by ring
                                          _ = z2 ^ 4 := by rw [h5, one_mul]
      have h10 : z2 ^ 10 = 1 := by calc z2 ^ 10 = (z2 ^ 5) ^ 2 := by ring
                                       _ = 1 := by rw [h5, one_pow]
      have h11 : z2 ^ 11 = z2 := by calc z2 ^ 11 = z2 ^ 10 * z2 := by ring
                                        _ = z2 := by rw [h10, one_mul]
      have h12 : z2 ^ 12 = z2 ^ 2 := by calc z2 ^ 12 = z2 ^ 10 * z2 ^ 2 := by ring
                                            _ = z2 ^ 2 := by rw [h10, one_mul]
      have h13 : z2 ^ 13 = z2 ^ 3 := by calc z2 ^ 13 = z2 ^ 10 * z2 ^ 3 := by ring
                                            _ = z2 ^ 3 := by rw [h10, one_mul]
      have h14p : z2 ^ 14 = z2 ^ 4 := by calc z2 ^ 14 = z2 ^ 10 * z2 ^ 4 := by ring
                                             _ = z2 ^ 4 := by rw [h10, one_mul]
      have h15 : z2 ^ 15 = 1 := by calc z2 ^ 15 = (z2 ^ 5) ^ 3 := by ring
                                       _ = 1 := by rw [h5, one_pow]
      push_cast
      ring_nf
      rw [h5, h6, h7, h8, h9, h10, h11, h12, h13, h14p, h15]
      linear_combination
        ((v 0 : ℂ) * v 1 + v 1 * v 2 + v 2 * v 3) * hp1 +
        ((v 0 : ℂ) * v 2 + v 1 * v 3 + v 0 * v 3) * hp2
    have hre := congrArg Complex.re hmul
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  rw [h1, h2]
  have hs := phi_add_phiBar
  linear_combination ((v 0 * v 1 + v 1 * v 2 + v 2 * v 3) - (v 0 * v 2 + v 1 * v 3 + v 0 * v 3)) * hs

lemma heckeLin_dot_self (v : Fin 4 → ℝ) :
    dotProduct (heckeLin v) (heckeLin v) =
      (5 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
      (1 / 2 : ℝ) * (v 0 + v 1 + v 2 + v 3) ^ 2 := by
  have hsq : ∀ w : ℂ, w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hdot : dotProduct (heckeLin v) (heckeLin v) = ‖heckeEmb1 v‖ ^ 2 + ‖heckeEmb2 v‖ ^ 2 := by
    rw [dotProduct, Fin.sum_univ_four]
    simp only [heckeLin_apply_0, heckeLin_apply_1, heckeLin_apply_2, heckeLin_apply_3]
    linarith [hsq (heckeEmb1 v), hsq (heckeEmb2 v)]
  rw [hdot, hecke_normSq_sum_eq]

lemma heckeLin_gram_matrix :
    (LinearMap.toMatrix' heckeLin).transpose * (LinearMap.toMatrix' heckeLin) =
      Matrix.of fun i j : Fin 4 => if i = j then (2 : ℝ) else -(1 / 2 : ℝ) := by
  let A := LinearMap.toMatrix' heckeLin
  have hdot : ∀ i j : Fin 4,
      (A.transpose * A) i j = dotProduct (heckeLin (Pi.single i 1)) (heckeLin (Pi.single j 1)) := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, A, LinearMap.toMatrix'_apply]
    rfl
  ext i j
  rw [hdot i j, Matrix.of_apply]
  have hpol : ∀ u v : Fin 4 → ℝ,
      dotProduct (heckeLin u) (heckeLin v) =
        (dotProduct (heckeLin (u + v)) (heckeLin (u + v)) -
          dotProduct (heckeLin u) (heckeLin u) -
          dotProduct (heckeLin v) (heckeLin v)) / 2 := by
    intro u v
    rw [map_add, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (heckeLin v)]
    ring
  rw [hpol, heckeLin_dot_self, heckeLin_dot_self, heckeLin_dot_self]
  fin_cases i <;> fin_cases j <;> simp [Pi.single_apply] <;> norm_num

lemma heckeLin_det_sq : (LinearMap.det heckeLin) ^ 2 = 125 / 16 := by
  let A := LinearMap.toMatrix' heckeLin
  have hdet : LinearMap.det heckeLin = A.det := (LinearMap.det_toMatrix' heckeLin).symm
  rw [hdet]
  have hsq : A.det ^ 2 = (A.transpose * A).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hsq, heckeLin_gram_matrix]
  have hdet4 : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
    intro M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three]
    have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
    have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
    have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
    have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
    have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
    have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
    have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
    have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
    have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
    have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
    have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
    have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
    norm_num; ring
  rw [hdet4]
  norm_num

lemma abs_det_heckeLin : |LinearMap.det heckeLin| = 5 * Real.sqrt 5 / 4 := by
  have h1 : |LinearMap.det heckeLin| ^ 2 = (5 * Real.sqrt 5 / 4) ^ 2 := by
    rw [sq_abs, heckeLin_det_sq]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp h1

lemma det_heckeLin_ne_zero : LinearMap.det heckeLin ≠ 0 := by
  intro h
  have := heckeLin_det_sq
  rw [h] at this
  norm_num at this

/-- `heckeLin` packaged as a real linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)`. -/
noncomputable def heckeLinEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.equivOfDetNeZero heckeLin det_heckeLin_ne_zero

lemma heckeLinEquiv_apply (v : Fin 4 → ℝ) : heckeLinEquiv v = heckeLin v := rfl

lemma heckeLinEquiv_toLinearMap : (heckeLinEquiv : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = heckeLin := rfl

lemma volume_preimage_heckeLinEquiv (s : Set (Fin 4 → ℝ)) :
    volume (heckeLinEquiv ⁻¹' s) = ENNReal.ofReal (4 / (5 * Real.sqrt 5)) * volume s := by
  rw [Measure.addHaar_preimage_linearEquiv volume heckeLinEquiv s]
  have hdet_symm : LinearMap.det (heckeLinEquiv.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      (LinearMap.det heckeLin)⁻¹ := by
    have hmul : LinearMap.det heckeLin *
        LinearMap.det (heckeLinEquiv.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : heckeLin.comp (heckeLinEquiv.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = LinearMap.id :=
        LinearMap.ext fun v => by
          change heckeLinEquiv (heckeLinEquiv.symm v) = v
          exact heckeLinEquiv.apply_symm_apply v
      rw [hcomp, LinearMap.det_id]
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hdet_symm, abs_inv, abs_det_heckeLin, inv_div]

lemma volume_image_heckeLinEquiv (s : Set (Fin 4 → ℝ)) :
    volume (heckeLinEquiv '' s) = ENNReal.ofReal (5 * Real.sqrt 5 / 4) * volume s := by
  have h := Measure.addHaar_image_linearMap volume heckeLin s
  rw [abs_det_heckeLin] at h
  exact h

/-! ### Section 2: Continuous Grössencharakter Weight `heckePsiC` and Lipschitz Bounds -/

/-- Fundamental-domain log-ratio coordinate `v(x) = log(‖emb1 x‖ / ‖emb2 x‖)`. -/
noncomputable def heckeV (x : Cyc5) : ℝ :=
  Real.log (‖emb1 x‖ / ‖emb2 x‖)

/-- First angular coordinate `θ₁(x) = arg2Pi (emb1 x) ∈ [0, 2π)`. -/
noncomputable def heckeTh1 (x : Cyc5) : ℝ := arg2Pi (emb1 x)

/-- Second angular coordinate `θ₂(x) = arg2Pi (emb2 x) ∈ [0, 2π)`. -/
noncomputable def heckeTh2 (x : Cyc5) : ℝ := arg2Pi (emb2 x)

lemma heckeV_bounds_of_isPrimary {x : Cyc5} (hx : IsPrimary x) :
    0 ≤ heckeV x ∧ heckeV x < 2 * Real.log phi := by
  have h1 : 0 < ‖emb1 x‖ := norm_pos_iff.mpr (emb1_ne_zero hx.1)
  have h2 : 0 < ‖emb2 x‖ := norm_pos_iff.mpr (emb2_ne_zero hx.1)
  unfold heckeV
  constructor
  · exact Real.log_nonneg ((one_le_div h2).mpr hx.2.1)
  · have hlt : ‖emb1 x‖ / ‖emb2 x‖ < phi ^ 2 := (div_lt_iff₀ h2).mpr hx.2.2.1
    calc Real.log (‖emb1 x‖ / ‖emb2 x‖)
        < Real.log (phi ^ 2) := Real.log_lt_log (div_pos h1 h2) hlt
      _ = 2 * Real.log phi := by rw [Real.log_pow]; norm_num

/-- Branch-free continuous 3-parameter Grössencharakter on `ℂ × ℂ`:
`ψ_{λ, k1, k2}(w1, w2) = exp(i λ log(‖w1‖/‖w2‖)) * (w1/‖w1‖)^k1 * (w2/‖w2‖)^k2`. -/
noncomputable def heckePsiC (lam : ℝ) (k1 k2 : ℤ) (w1 w2 : ℂ) : ℂ :=
  if w1 = 0 ∨ w2 = 0 then 0
  else Complex.exp (↑(lam * Real.log (‖w1‖ / ‖w2‖)) * Complex.I) *
       (w1 / (‖w1‖ : ℂ)) ^ k1 * (w2 / (‖w2‖ : ℂ)) ^ k2

/-- Grössencharakter evaluated on `Cyc5`. -/
noncomputable def heckePsi (lam : ℝ) (k1 k2 : ℤ) (x : Cyc5) : ℂ :=
  heckePsiC lam k1 k2 (emb1 x) (emb2 x)

lemma heckePsiC_norm_of_ne_zero (lam : ℝ) (k1 k2 : ℤ) {w1 w2 : ℂ} (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) :
    ‖heckePsiC lam k1 k2 w1 w2‖ = 1 := by
  unfold heckePsiC
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
  have hn1 : ‖w1 / (‖w1‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w1),
      div_self (norm_pos_iff.mpr h1).ne']
  have hn2 : ‖w2 / (‖w2‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w2),
      div_self (norm_pos_iff.mpr h2).ne']
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_zpow, norm_zpow, hn1, hn2,
    one_zpow, one_zpow, mul_one, mul_one]

lemma heckePsiC_norm_le_one (lam : ℝ) (k1 k2 : ℤ) (w1 w2 : ℂ) :
    ‖heckePsiC lam k1 k2 w1 w2‖ ≤ 1 := by
  by_cases h : w1 = 0 ∨ w2 = 0
  · simp [heckePsiC, h]
  · rw [not_or] at h
    exact (heckePsiC_norm_of_ne_zero lam k1 k2 h.1 h.2).le

lemma heckePsi_norm_of_ne_zero (lam : ℝ) (k1 k2 : ℤ) {x : Cyc5} (hx : x ≠ 0) :
    ‖heckePsi lam k1 k2 x‖ = 1 :=
  heckePsiC_norm_of_ne_zero lam k1 k2 (emb1_ne_zero hx) (emb2_ne_zero hx)

lemma heckePsi_norm_le_one (lam : ℝ) (k1 k2 : ℤ) (x : Cyc5) :
    ‖heckePsi lam k1 k2 x‖ ≤ 1 :=
  heckePsiC_norm_le_one lam k1 k2 (emb1 x) (emb2 x)

lemma heckePsiC_zero_params {w1 w2 : ℂ} (h1 : w1 ≠ 0) (h2 : w2 ≠ 0) :
    heckePsiC 0 0 0 w1 w2 = 1 := by
  simp [heckePsiC, h1, h2]

lemma heckePsi_zero_params {x : Cyc5} (hx : x ≠ 0) :
    heckePsi 0 0 0 x = 1 :=
  heckePsiC_zero_params (emb1_ne_zero hx) (emb2_ne_zero hx)

lemma heckePsiC_mul (lam : ℝ) (k1 k2 : ℤ) {u1 u2 v1 v2 : ℂ}
    (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) :
    heckePsiC lam k1 k2 (u1 * v1) (u2 * v2) =
      heckePsiC lam k1 k2 u1 u2 * heckePsiC lam k1 k2 v1 v2 := by
  unfold heckePsiC
  have h1 : u1 * v1 ≠ 0 := mul_ne_zero hu1 hv1
  have h2 : u2 * v2 ≠ 0 := mul_ne_zero hu2 hv2
  rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg (not_or.mpr ⟨hu1, hu2⟩), if_neg (not_or.mpr ⟨hv1, hv2⟩)]
  have hlog : Real.log (‖u1 * v1‖ / ‖u2 * v2‖) =
      Real.log (‖u1‖ / ‖u2‖) + Real.log (‖v1‖ / ‖v2‖) := by
    rw [norm_mul, norm_mul, mul_div_mul_comm,
      Real.log_mul (div_pos (norm_pos_iff.mpr hu1) (norm_pos_iff.mpr hu2)).ne'
        (div_pos (norm_pos_iff.mpr hv1) (norm_pos_iff.mpr hv2)).ne']
  have hexp : Complex.exp (↑(lam * Real.log (‖u1 * v1‖ / ‖u2 * v2‖)) * Complex.I) =
      Complex.exp (↑(lam * Real.log (‖u1‖ / ‖u2‖)) * Complex.I) *
      Complex.exp (↑(lam * Real.log (‖v1‖ / ‖v2‖)) * Complex.I) := by
    rw [← Complex.exp_add, hlog]; congr 1; push_cast; ring
  have hd1 : u1 * v1 / (‖u1 * v1‖ : ℂ) = (u1 / (‖u1‖ : ℂ)) * (v1 / (‖v1‖ : ℂ)) := by
    rw [norm_mul, Complex.ofReal_mul]; ring
  have hd2 : u2 * v2 / (‖u2 * v2‖ : ℂ) = (u2 / (‖u2‖ : ℂ)) * (v2 / (‖v2‖ : ℂ)) := by
    rw [norm_mul, Complex.ofReal_mul]; ring
  rw [hexp, hd1, hd2, mul_zpow, mul_zpow]
  ring

lemma heckePsi_mul (lam : ℝ) (k1 k2 : ℤ) (x y : Cyc5) :
    heckePsi lam k1 k2 (x * y) = heckePsi lam k1 k2 x * heckePsi lam k1 k2 y := by
  by_cases hx : x = 0
  · subst hx; simp [heckePsi, heckePsiC]
  · by_cases hy : y = 0
    · subst hy; simp [heckePsi, heckePsiC]
    · unfold heckePsi
      rw [map_mul, map_mul]
      exact heckePsiC_mul lam k1 k2 (emb1_ne_zero hx) (emb2_ne_zero hx)
        (emb1_ne_zero hy) (emb2_ne_zero hy)

lemma heckePsiC_polar (lam : ℝ) (k1 k2 : ℤ) {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (t1 t2 : ℝ) :
    heckePsiC lam k1 k2
        ((r1 : ℂ) * Complex.exp ((t1 : ℂ) * Complex.I))
        ((r2 : ℂ) * Complex.exp ((t2 : ℂ) * Complex.I)) =
      Complex.exp (↑(lam * Real.log (r1 / r2) + (k1 : ℝ) * t1 + (k2 : ℝ) * t2) * Complex.I) := by
  have h1 : (r1 : ℂ) * Complex.exp ((t1 : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr1.ne') (Complex.exp_ne_zero _)
  have h2 : (r2 : ℂ) * Complex.exp ((t2 : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr2.ne') (Complex.exp_ne_zero _)
  unfold heckePsiC
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]
  have hn1 : ‖(r1 : ℂ) * Complex.exp ((t1 : ℂ) * Complex.I)‖ = r1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hn2 : ‖(r2 : ℂ) * Complex.exp ((t2 : ℂ) * Complex.I)‖ = r2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hn1, hn2]
  have hd1 : (r1 : ℂ) * Complex.exp ((t1 : ℂ) * Complex.I) / (r1 : ℂ) =
      Complex.exp ((t1 : ℂ) * Complex.I) :=
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr1.ne')
  have hd2 : (r2 : ℂ) * Complex.exp ((t2 : ℂ) * Complex.I) / (r2 : ℂ) =
      Complex.exp ((t2 : ℂ) * Complex.I) :=
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr2.ne')
  rw [hd1, hd2, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma heckePsi_eq_exp_coords (lam : ℝ) (k1 k2 : ℤ) {x : Cyc5} (hx : x ≠ 0) :
    heckePsi lam k1 k2 x =
      Complex.exp (↑(lam * heckeV x + (k1 : ℝ) * heckeTh1 x + (k2 : ℝ) * heckeTh2 x) * Complex.I) := by
  have h1 := exp_arg2Pi_mul_I (emb1 x) (emb1_ne_zero hx)
  have h2 := exp_arg2Pi_mul_I (emb2 x) (emb2_ne_zero hx)
  unfold heckePsi heckeV heckeTh1 heckeTh2
  conv_lhs => rw [← h1, ← h2]
  exact heckePsiC_polar lam k1 k2 (norm_pos_iff.mpr (emb1_ne_zero hx))
    (norm_pos_iff.mpr (emb2_ne_zero hx)) (arg2Pi (emb1 x)) (arg2Pi (emb2 x))

/-- Helper: `‖u^k - v^k‖ ≤ |k| * ‖u - v‖` for unit complex numbers `u, v`. -/
lemma norm_zpow_sub_le_of_norm_eq_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : ℤ) :
    ‖u ^ k - v ^ k‖ ≤ |(k : ℝ)| * ‖u - v‖ := by
  have hnat : ∀ n : ℕ, ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * ‖u - v‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : u ^ (n + 1) - v ^ (n + 1) = u ^ n * (u - v) + (u ^ n - v ^ n) * v := by ring
      rw [hsplit]
      calc ‖u ^ n * (u - v) + (u ^ n - v ^ n) * v‖
          ≤ ‖u ^ n * (u - v)‖ + ‖(u ^ n - v ^ n) * v‖ := norm_add_le _ _
        _ = ‖u - v‖ + ‖u ^ n - v ^ n‖ := by rw [norm_mul, norm_mul, norm_pow, hu, hv, one_pow, one_mul, mul_one]
        _ ≤ ‖u - v‖ + (n : ℝ) * ‖u - v‖ := by linarith
        _ = ((n + 1 : ℕ) : ℝ) * ‖u - v‖ := by push_cast; ring
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact hnat n
  | negSucc n =>
    have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
    have hui : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
    have hvi : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv, inv_one]
    have hinv_diff : ‖u⁻¹ - v⁻¹‖ = ‖u - v‖ := by
      have h : u⁻¹ - v⁻¹ = -(u - v) * u⁻¹ * v⁻¹ := by field_simp; ring
      rw [h, norm_mul, norm_mul, norm_neg, hui, hvi, mul_one, mul_one]
    have hsub : ‖u⁻¹ ^ (n + 1) - v⁻¹ ^ (n + 1)‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖u⁻¹ - v⁻¹‖ := by
      have hnat_inv : ∀ m : ℕ, ‖u⁻¹ ^ m - v⁻¹ ^ m‖ ≤ (m : ℝ) * ‖u⁻¹ - v⁻¹‖ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hsplit : u⁻¹ ^ (m + 1) - v⁻¹ ^ (m + 1) =
              u⁻¹ ^ m * (u⁻¹ - v⁻¹) + (u⁻¹ ^ m - v⁻¹ ^ m) * v⁻¹ := by ring
          rw [hsplit]
          calc ‖u⁻¹ ^ m * (u⁻¹ - v⁻¹) + (u⁻¹ ^ m - v⁻¹ ^ m) * v⁻¹‖
              ≤ ‖u⁻¹ ^ m * (u⁻¹ - v⁻¹)‖ + ‖(u⁻¹ ^ m - v⁻¹ ^ m) * v⁻¹‖ := norm_add_le _ _
            _ = ‖u⁻¹ - v⁻¹‖ + ‖u⁻¹ ^ m - v⁻¹ ^ m‖ := by
                rw [norm_mul, norm_mul, norm_pow, hui, hvi, one_pow, one_mul, mul_one]
            _ ≤ ‖u⁻¹ - v⁻¹‖ + (m : ℝ) * ‖u⁻¹ - v⁻¹‖ := by linarith
            _ = ((m + 1 : ℕ) : ℝ) * ‖u⁻¹ - v⁻¹‖ := by push_cast; ring
      exact hnat_inv (n + 1)
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    have habs : |((Int.negSucc n : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs, ← hinv_diff]
    exact hsub

/-- Lipschitz bound for `heckePsiC` away from `w1 = 0` and `w2 = 0`. -/
lemma heckePsiC_lipschitz (lam : ℝ) (k1 k2 : ℤ) {R : ℝ} (hR : 0 < R)
    {w1 w2 w1' w2' : ℂ} (h1 : R ≤ ‖w1‖) (h1' : R ≤ ‖w1'‖) (h2 : R ≤ ‖w2‖) (h2' : R ≤ ‖w2'‖) :
    ‖heckePsiC lam k1 k2 w1 w2 - heckePsiC lam k1 k2 w1' w2'‖ ≤
      2 * (|lam| + |(k1 : ℝ)| + |(k2 : ℝ)|) * (‖w1 - w1'‖ + ‖w2 - w2'‖) / R := by
  have hw1 : w1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR h1)
  have hw2 : w2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR h2)
  have hw1' : w1' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR h1')
  have hw2' : w2' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR h2')
  unfold heckePsiC
  rw [if_neg (not_or.mpr ⟨hw1, hw2⟩), if_neg (not_or.mpr ⟨hw1', hw2'⟩)]
  set a := Complex.exp (↑(lam * Real.log (‖w1‖ / ‖w2‖)) * Complex.I)
  set a' := Complex.exp (↑(lam * Real.log (‖w1'‖ / ‖w2'‖)) * Complex.I)
  set u1 := w1 / (‖w1‖ : ℂ)
  set u1' := w1' / (‖w1'‖ : ℂ)
  set u2 := w2 / (‖w2‖ : ℂ)
  set u2' := w2' / (‖w2'‖ : ℂ)
  have hna : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hna' : ‖a'‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnu1 : ‖u1‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (lt_of_lt_of_le hR h1).ne']
  have hnu1' : ‖u1'‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (lt_of_lt_of_le hR h1').ne']
  have hnu2 : ‖u2‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (lt_of_lt_of_le hR h2).ne']
  have hnu2' : ‖u2'‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (lt_of_lt_of_le hR h2').ne']
  have hlog_lip : ∀ {x y : ℝ}, R ≤ x → R ≤ y → |Real.log x - Real.log y| ≤ |x - y| / R := by
    intro x y hx hy
    have hx0 : 0 < x := lt_of_lt_of_le hR hx
    have hy0 : 0 < y := lt_of_lt_of_le hR hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx0 hxy)),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, neg_sub, ← Real.log_div hy0.ne' hx0.ne']
      calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
        _ = (y - x) / x := by field_simp
        _ ≤ (y - x) / R := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hR hx
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy0 hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx), ← Real.log_div hx0.ne' hy0.ne']
      calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
        _ = (x - y) / y := by field_simp
        _ ≤ (x - y) / R := div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hR hy
  have hda : ‖a - a'‖ ≤ |lam| * (‖w1 - w1'‖ + ‖w2 - w2'‖) / R := by
    have hexp_lip : ∀ s t : ℝ, ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |s - t| := by
      intro s t
      have hfactor : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) * (Complex.exp (((s - t : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm _ Complex.I]
      simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)
    calc ‖a - a'‖ ≤ |lam * Real.log (‖w1‖ / ‖w2‖) - lam * Real.log (‖w1'‖ / ‖w2'‖)| := hexp_lip _ _
      _ = |lam| * |Real.log (‖w1‖ / ‖w2‖) - Real.log (‖w1'‖ / ‖w2'‖)| := by rw [← mul_sub, abs_mul]
      _ = |lam| * |(Real.log ‖w1‖ - Real.log ‖w1'‖) - (Real.log ‖w2‖ - Real.log ‖w2'‖)| := by
          rw [Real.log_div (lt_of_lt_of_le hR h1).ne' (lt_of_lt_of_le hR h2).ne',
              Real.log_div (lt_of_lt_of_le hR h1').ne' (lt_of_lt_of_le hR h2').ne']
          congr 2; ring
      _ ≤ |lam| * (|Real.log ‖w1‖ - Real.log ‖w1'‖| + |Real.log ‖w2‖ - Real.log ‖w2'‖|) := by
          gcongr; exact abs_sub _ _
      _ ≤ |lam| * (|‖w1‖ - ‖w1'‖| / R + |‖w2‖ - ‖w2'‖| / R) := by
          gcongr
          · exact hlog_lip h1 h1'
          · exact hlog_lip h2 h2'
      _ ≤ |lam| * (‖w1 - w1'‖ / R + ‖w2 - w2'‖ / R) := by
          gcongr
          · exact abs_norm_sub_norm_le w1 w1'
          · exact abs_norm_sub_norm_le w2 w2'
      _ = |lam| * (‖w1 - w1'‖ + ‖w2 - w2'‖) / R := by ring
  have hunit_lip : ∀ {z z' : ℂ}, R ≤ ‖z‖ → R ≤ ‖z'‖ →
      ‖z / (‖z‖ : ℂ) - z' / (‖z'‖ : ℂ)‖ ≤ 2 * ‖z - z'‖ / R := by
    intro z z' hz hz'
    have hsplit : z / (‖z‖ : ℂ) - z' / (‖z'‖ : ℂ) =
        (z - z') / (‖z‖ : ℂ) + (z' / (‖z'‖ : ℂ)) * (((‖z'‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ)) := by
      have hz0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hz).ne'
      have hz0' : (‖z'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hz').ne'
      field_simp; push_cast; ring
    rw [hsplit]
    have hn' : ‖z' / (‖z'‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (lt_of_lt_of_le hR hz').ne']
    calc ‖(z - z') / (‖z‖ : ℂ) + (z' / (‖z'‖ : ℂ)) * (((‖z'‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖
        ≤ ‖(z - z') / (‖z‖ : ℂ)‖ + ‖(z' / (‖z'‖ : ℂ)) * (((‖z'‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖z - z'‖ / ‖z‖ + |‖z'‖ - ‖z‖| / ‖z‖ := by
          rw [norm_mul, hn', one_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg z), Real.norm_eq_abs]
      _ ≤ ‖z - z'‖ / ‖z‖ + ‖z - z'‖ / ‖z‖ := by
          gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le z z'
      _ = 2 * ‖z - z'‖ / ‖z‖ := by ring
      _ ≤ 2 * ‖z - z'‖ / R := div_le_div_of_nonneg_left (by positivity) hR hz
  have hdu1 : ‖u1 ^ k1 - u1' ^ k1‖ ≤ |(k1 : ℝ)| * (2 * ‖w1 - w1'‖ / R) :=
    (norm_zpow_sub_le_of_norm_eq_one hnu1 hnu1' k1).trans
      (mul_le_mul_of_nonneg_left (hunit_lip h1 h1') (abs_nonneg _))
  have hdu2 : ‖u2 ^ k2 - u2' ^ k2‖ ≤ |(k2 : ℝ)| * (2 * ‖w2 - w2'‖ / R) :=
    (norm_zpow_sub_le_of_norm_eq_one hnu2 hnu2' k2).trans
      (mul_le_mul_of_nonneg_left (hunit_lip h2 h2') (abs_nonneg _))
  have htele : a * u1 ^ k1 * u2 ^ k2 - a' * u1' ^ k1 * u2' ^ k2 =
      (a - a') * (u1 ^ k1 * u2 ^ k2) + a' * ((u1 ^ k1 - u1' ^ k1) * u2 ^ k2) +
      a' * u1' ^ k1 * (u2 ^ k2 - u2' ^ k2) := by ring
  rw [htele]
  have h1p : ‖(a - a') * (u1 ^ k1 * u2 ^ k2)‖ = ‖a - a'‖ := by
    rw [norm_mul, norm_mul, norm_zpow, norm_zpow, hnu1, hnu2, one_zpow, one_zpow, mul_one, mul_one]
  have h2p : ‖a' * ((u1 ^ k1 - u1' ^ k1) * u2 ^ k2)‖ = ‖u1 ^ k1 - u1' ^ k1‖ := by
    rw [norm_mul, norm_mul, hna', one_mul, norm_zpow, hnu2, one_zpow, mul_one]
  have h3p : ‖a' * u1' ^ k1 * (u2 ^ k2 - u2' ^ k2)‖ = ‖u2 ^ k2 - u2' ^ k2‖ := by
    rw [norm_mul, norm_mul, hna', one_mul, norm_zpow, hnu1', one_zpow, one_mul]
  calc ‖(a - a') * (u1 ^ k1 * u2 ^ k2) + a' * ((u1 ^ k1 - u1' ^ k1) * u2 ^ k2) +
          a' * u1' ^ k1 * (u2 ^ k2 - u2' ^ k2)‖
      ≤ ‖(a - a') * (u1 ^ k1 * u2 ^ k2) + a' * ((u1 ^ k1 - u1' ^ k1) * u2 ^ k2)‖ +
          ‖a' * u1' ^ k1 * (u2 ^ k2 - u2' ^ k2)‖ := norm_add_le _ _
    _ ≤ ‖(a - a') * (u1 ^ k1 * u2 ^ k2)‖ + ‖a' * ((u1 ^ k1 - u1' ^ k1) * u2 ^ k2)‖ +
          ‖a' * u1' ^ k1 * (u2 ^ k2 - u2' ^ k2)‖ := by gcongr; exact norm_add_le _ _
    _ = ‖a - a'‖ + ‖u1 ^ k1 - u1' ^ k1‖ + ‖u2 ^ k2 - u2' ^ k2‖ := by rw [h1p, h2p, h3p]
    _ ≤ |lam| * (‖w1 - w1'‖ + ‖w2 - w2'‖) / R +
          |(k1 : ℝ)| * (2 * ‖w1 - w1'‖ / R) +
          |(k2 : ℝ)| * (2 * ‖w2 - w2'‖ / R) := by linarith
    _ ≤ 2 * (|lam| + |(k1 : ℝ)| + |(k2 : ℝ)|) * (‖w1 - w1'‖ + ‖w2 - w2'‖) / R := by
        have hnn1 : 0 ≤ ‖w1 - w1'‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w2 - w2'‖ := norm_nonneg _
        have hnnl : 0 ≤ |lam| := abs_nonneg _
        have hnnk1 : 0 ≤ |(k1 : ℝ)| := abs_nonneg _
        have hnnk2 : 0 ≤ |(k2 : ℝ)| := abs_nonneg _
        have hcomb : |lam| * (‖w1 - w1'‖ + ‖w2 - w2'‖) / R +
            |(k1 : ℝ)| * (2 * ‖w1 - w1'‖ / R) +
            |(k2 : ℝ)| * (2 * ‖w2 - w2'‖ / R) =
            (|lam| * (‖w1 - w1'‖ + ‖w2 - w2'‖) + 2 * |(k1 : ℝ)| * ‖w1 - w1'‖ +
              2 * |(k2 : ℝ)| * ‖w2 - w2'‖) / R := by ring
        rw [hcomb]
        exact div_le_div_of_nonneg_right (by nlinarith) hR.le

/-! ### Section 3: Polar-Hyperbolic Coordinates, Constant Jacobian `1/4`, and Exact Volumes -/

/-- Polar-hyperbolic map `(u, v, θ₁, θ₂) ↦ (r₁ cos θ₁, r₁ sin θ₁, r₂ cos θ₂, r₂ sin θ₂)`
where `r₁ = u^(1/4) e^(v/2)` and `r₂ = u^(1/4) e^(-v/2)`. -/
noncomputable def heckePolar (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let r1 := (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)
  let r2 := (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2)
  ![r1 * Real.cos (p 2), r1 * Real.sin (p 2), r2 * Real.cos (p 3), r2 * Real.sin (p 3)]

/-- Explicit Jacobian matrix of `heckePolar` at `p` (for `p 0 > 0`). -/
noncomputable def heckePolarMat (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r1 := (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)
  let r2 := (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2)
  let du := (1 / 4 : ℝ) * (p 0) ^ (-(3 / 4 : ℝ))
  let dr1u := du * Real.exp (p 1 / 2)
  let dr2u := du * Real.exp (-(p 1) / 2)
  Matrix.of fun i j : Fin 4 =>
    match i, j with
    | 0, 0 => dr1u * Real.cos (p 2)
    | 0, 1 => (1 / 2) * r1 * Real.cos (p 2)
    | 0, 2 => -r1 * Real.sin (p 2)
    | 0, 3 => 0
    | 1, 0 => dr1u * Real.sin (p 2)
    | 1, 1 => (1 / 2) * r1 * Real.sin (p 2)
    | 1, 2 => r1 * Real.cos (p 2)
    | 1, 3 => 0
    | 2, 0 => dr2u * Real.cos (p 3)
    | 2, 1 => -(1 / 2) * r2 * Real.cos (p 3)
    | 2, 2 => 0
    | 2, 3 => -r2 * Real.sin (p 3)
    | 3, 0 => dr2u * Real.sin (p 3)
    | 3, 1 => -(1 / 2) * r2 * Real.sin (p 3)
    | 3, 2 => 0
    | 3, 3 => r2 * Real.cos (p 3)

/-- Continuous linear map corresponding to `heckePolarMat p`. -/
noncomputable def heckePolarDeriv (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (Matrix.toLin' (heckePolarMat p)).toContinuousLinearMap

lemma heckePolarMat_det {p : Fin 4 → ℝ} (hu : 0 < p 0) :
    (heckePolarMat p).det = 1 / 4 := by
  have hdet4 : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
    intro M
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three]
    have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
    have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
    have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
    have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
    have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
    have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
    have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
    have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
    have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
    have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
    have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
    have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
    norm_num; ring
  rw [hdet4]
  have he : Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2) = 1 := by
    rw [← Real.exp_add, show p 1 / 2 + -(p 1) / 2 = 0 by ring, Real.exp_zero]
  have hu1 : (p 0) ^ (-(3 / 4 : ℝ)) * ((p 0) ^ (1 / 4 : ℝ)) ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    norm_num
  have hc2 : Real.cos (p 2) ^ 2 + Real.sin (p 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p 2)
  have hc3 : Real.cos (p 3) ^ 2 + Real.sin (p 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq (p 3)
  have hgoal : (1 / 4 : ℝ) * ((p 0) ^ (-(3 / 4 : ℝ)) * ((p 0) ^ (1 / 4 : ℝ)) ^ 3) *
      (Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2)) ^ 2 *
      (Real.cos (p 2) ^ 2 + Real.sin (p 2) ^ 2) *
      (Real.cos (p 3) ^ 2 + Real.sin (p 3) ^ 2) = 1 / 4 := by
    rw [hu1, he, hc2, hc3]; norm_num
  rw [← hgoal]
  dsimp only [heckePolarMat, Matrix.of_apply]
  ring

lemma abs_det_heckePolarDeriv {p : Fin 4 → ℝ} (hu : 0 < p 0) :
    |(heckePolarDeriv p).det| = 1 / 4 := by
  have h : (heckePolarDeriv p).det = (heckePolarMat p).det := by
    change LinearMap.det (Matrix.toLin' (heckePolarMat p)) = (heckePolarMat p).det
    exact LinearMap.det_toLin' (heckePolarMat p)
  rw [h, heckePolarMat_det hu]
  norm_num

lemma hasFDerivAt_heckePolar {p : Fin 4 → ℝ} (hu : 0 < p 0) :
    HasFDerivAt heckePolar (heckePolarDeriv p) p := by
  rw [hasFDerivAt_pi']
  intro i
  let π0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  let π1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
  let π2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2
  let π3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  have hrpow : HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ))
      (((1 / 4 : ℝ) * (p 0) ^ (-(3 / 4 : ℝ))) • π0) p := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (1 / 4 : ℝ)) ((1 / 4 : ℝ) * (p 0) ^ ((1 / 4 : ℝ) - 1)) (p 0) :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num] at h1
    exact h1.comp_hasFDerivAt p π0.hasFDerivAt
  have hexp1 : HasFDerivAt (fun q : Fin 4 → ℝ => Real.exp (q 1 / 2))
      ((Real.exp (p 1 / 2) * (1 / 2)) • π1) p := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (p 1 / 2) * (1 / 2)) (p 1) := by
      have := ((hasDerivAt_id (p 1)).div_const (2 : ℝ)).exp
      simpa [one_div] using this
    exact h1.comp_hasFDerivAt p π1.hasFDerivAt
  have hexp2 : HasFDerivAt (fun q : Fin 4 → ℝ => Real.exp (-(q 1) / 2))
      ((Real.exp (-(p 1) / 2) * (-(1 / 2))) • π1) p := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (Real.exp (-(p 1) / 2) * (-(1 / 2))) (p 1) := by
      have := (((hasDerivAt_id (p 1)).neg).div_const (2 : ℝ)).exp
      simpa [neg_div, one_div] using this
    exact h1.comp_hasFDerivAt p π1.hasFDerivAt
  have hcos2 : HasFDerivAt (fun q : Fin 4 → ℝ => Real.cos (q 2))
      ((-Real.sin (p 2)) • π2) p := by
    exact (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p π2.hasFDerivAt
  have hsin2 : HasFDerivAt (fun q : Fin 4 → ℝ => Real.sin (q 2))
      ((Real.cos (p 2)) • π2) p := by
    exact (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p π2.hasFDerivAt
  have hcos3 : HasFDerivAt (fun q : Fin 4 → ℝ => Real.cos (q 3))
      ((-Real.sin (p 3)) • π3) p := by
    exact (Real.hasDerivAt_cos (p 3)).comp_hasFDerivAt p π3.hasFDerivAt
  have hsin3 : HasFDerivAt (fun q : Fin 4 → ℝ => Real.sin (q 3))
      ((Real.cos (p 3)) • π3) p := by
    exact (Real.hasDerivAt_sin (p 3)).comp_hasFDerivAt p π3.hasFDerivAt
  have hr1 : HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ) * Real.exp (q 1 / 2))
      (((p 0) ^ (1 / 4 : ℝ) • ((Real.exp (p 1 / 2) * (1 / 2)) • π1)) +
       (Real.exp (p 1 / 2) • (((1 / 4 : ℝ) * (p 0) ^ (-(3 / 4 : ℝ))) • π0))) p :=
    hrpow.mul hexp1
  have hr2 : HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ) * Real.exp (-(q 1) / 2))
      (((p 0) ^ (1 / 4 : ℝ) • ((Real.exp (-(p 1) / 2) * (-(1 / 2))) • π1)) +
       (Real.exp (-(p 1) / 2) • (((1 / 4 : ℝ) * (p 0) ^ (-(3 / 4 : ℝ))) • π0))) p :=
    hrpow.mul hexp2
  fin_cases i
  · change HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ) * Real.exp (q 1 / 2) * Real.cos (q 2)) _ p
    refine (hr1.mul hcos2).congr_fderiv ?_
    ext v
    simp only [π0, π1, π2, heckePolarDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, heckePolarMat, Matrix.of_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · change HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ) * Real.exp (q 1 / 2) * Real.sin (q 2)) _ p
    refine (hr1.mul hsin2).congr_fderiv ?_
    ext v
    simp only [π0, π1, π2, heckePolarDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, heckePolarMat, Matrix.of_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · change HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ) * Real.exp (-(q 1) / 2) * Real.cos (q 3)) _ p
    refine (hr2.mul hcos3).congr_fderiv ?_
    ext v
    simp only [π0, π1, π3, heckePolarDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, heckePolarMat, Matrix.of_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · change HasFDerivAt (fun q : Fin 4 → ℝ => (q 0) ^ (1 / 4 : ℝ) * Real.exp (-(q 1) / 2) * Real.sin (q 3)) _ p
    refine (hr2.mul hsin3).congr_fderiv ?_
    ext v
    simp only [π0, π1, π3, heckePolarDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, heckePolarMat, Matrix.of_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

lemma injOn_heckePolar :
    Set.InjOn heckePolar
      {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} := by
  intro p hp q hq hpq
  have hp0 : 0 < p 0 := hp.1
  have hq0 : 0 < q 0 := hq.1
  have h0 : heckePolar p 0 = heckePolar q 0 := congrFun hpq 0
  have h1 : heckePolar p 1 = heckePolar q 1 := congrFun hpq 1
  have h2 : heckePolar p 2 = heckePolar q 2 := congrFun hpq 2
  have h3 : heckePolar p 3 = heckePolar q 3 := congrFun hpq 3
  simp only [heckePolar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  set r1p := (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)
  set r2p := (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2)
  set r1q := (q 0) ^ (1 / 4 : ℝ) * Real.exp (q 1 / 2)
  set r2q := (q 0) ^ (1 / 4 : ℝ) * Real.exp (-(q 1) / 2)
  have hr1p : 0 < r1p := mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
  have hr2p : 0 < r2p := mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
  have hr1q : 0 < r1q := mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.exp_pos _)
  have hr2q : 0 < r2q := mul_pos (Real.rpow_pos_of_pos hq0 _) (Real.exp_pos _)
  have hr1sq : r1p ^ 2 = r1q ^ 2 := by
    calc r1p ^ 2 = (r1p * Real.cos (p 2)) ^ 2 + (r1p * Real.sin (p 2)) ^ 2 := by
          have := Real.cos_sq_add_sin_sq (p 2); nlinarith
      _ = (r1q * Real.cos (q 2)) ^ 2 + (r1q * Real.sin (q 2)) ^ 2 := by rw [h0, h1]
      _ = r1q ^ 2 := by have := Real.cos_sq_add_sin_sq (q 2); nlinarith
  have hr2sq : r2p ^ 2 = r2q ^ 2 := by
    calc r2p ^ 2 = (r2p * Real.cos (p 3)) ^ 2 + (r2p * Real.sin (p 3)) ^ 2 := by
          have := Real.cos_sq_add_sin_sq (p 3); nlinarith
      _ = (r2q * Real.cos (q 3)) ^ 2 + (r2q * Real.sin (q 3)) ^ 2 := by rw [h2, h3]
      _ = r2q ^ 2 := by have := Real.cos_sq_add_sin_sq (q 3); nlinarith
  have hr1eq : r1p = r1q := (sq_eq_sq₀ hr1p.le hr1q.le).mp hr1sq
  have hr2eq : r2p = r2q := (sq_eq_sq₀ hr2p.le hr2q.le).mp hr2sq
  have hu_eq : p 0 = q 0 := by
    have hprod : r1p ^ 2 * r2p ^ 2 = p 0 := by
      have he : Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2) = 1 := by
        rw [← Real.exp_add, show p 1 / 2 + -(p 1) / 2 = 0 by ring, Real.exp_zero]
      have h4 : ((p 0) ^ (1 / 4 : ℝ)) ^ 4 = p 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      calc r1p ^ 2 * r2p ^ 2 = ((p 0) ^ (1 / 4 : ℝ)) ^ 4 * (Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2)) ^ 2 := by ring
        _ = p 0 := by rw [he, h4]; ring
    have hprodq : r1q ^ 2 * r2q ^ 2 = q 0 := by
      have he : Real.exp (q 1 / 2) * Real.exp (-(q 1) / 2) = 1 := by
        rw [← Real.exp_add, show q 1 / 2 + -(q 1) / 2 = 0 by ring, Real.exp_zero]
      have h4 : ((q 0) ^ (1 / 4 : ℝ)) ^ 4 = q 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
      calc r1q ^ 2 * r2q ^ 2 = ((q 0) ^ (1 / 4 : ℝ)) ^ 4 * (Real.exp (q 1 / 2) * Real.exp (-(q 1) / 2)) ^ 2 := by ring
        _ = q 0 := by rw [he, h4]; ring
    rw [← hprod, ← hprodq, hr1eq, hr2eq]
  have hv_eq : p 1 = q 1 := by
    have hrat : Real.exp (p 1) = Real.exp (q 1) := by
      have hp_div : r1p / r2p = Real.exp (p 1) := by
        dsimp only [r1p, r2p]
        rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hp0 _).ne', ← Real.exp_sub]
        congr 1; ring
      have hq_div : r1q / r2q = Real.exp (q 1) := by
        dsimp only [r1q, r2q]
        rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hq0 _).ne', ← Real.exp_sub]
        congr 1; ring
      rw [← hp_div, ← hq_div, hr1eq, hr2eq]
    exact Real.exp_injective hrat
  have hangle : ∀ {a b : ℝ}, 0 ≤ a → a < 2 * Real.pi → 0 ≤ b → b < 2 * Real.pi →
      Real.cos a = Real.cos b → Real.sin a = Real.sin b → a = b := by
    intro a b ha0 ha2 hb0 hb2 hc hs
    have hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    have hpi : 0 < 2 * Real.pi := by positivity
    have hm_lt : (m : ℝ) < 1 := by nlinarith
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
    have hm0 : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast hm_lt
      have h2 : -1 < m := by exact_mod_cast hm_gt
      omega
    subst hm0; simp at him; exact him
  have ht2_eq : p 2 = q 2 := by
    have hc : Real.cos (p 2) = Real.cos (q 2) := mul_left_cancel₀ hr1p.ne' (by rw [h0, hr1eq])
    have hs : Real.sin (p 2) = Real.sin (q 2) := mul_left_cancel₀ hr1p.ne' (by rw [h1, hr1eq])
    exact hangle hp.2.1 hp.2.2.1 hq.2.1 hq.2.2.1 hc hs
  have ht3_eq : p 3 = q 3 := by
    have hc : Real.cos (p 3) = Real.cos (q 3) := mul_left_cancel₀ hr2p.ne' (by rw [h2, hr2eq])
    have hs : Real.sin (p 3) = Real.sin (q 3) := mul_left_cancel₀ hr2p.ne' (by rw [h3, hr2eq])
    exact hangle hp.2.2.2.1 hp.2.2.2.2 hq.2.2.2.1 hq.2.2.2.2 hc hs
  ext i; fin_cases i <;> assumption

/-- 4D parameter box in `(u, v, θ₁, θ₂)` coordinates. -/
def heckeParamBox (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) : Set (Fin 4 → ℝ) :=
  Set.univ.pi ![Set.Ioc N1 N2, Set.Ico v1 v2, Set.Ico th1a th1b, Set.Ico th2a th2b]

/-- Target 4D sector in `Fin 4 → ℝ` coordinates `(c0, c1, c2, c3)`. -/
noncomputable def heckeSectorSet (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) : Set (Fin 4 → ℝ) :=
  heckeLinEquiv ⁻¹' (heckePolar '' heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b)

/-- Exact Lebesgue volume of a 4D sector in `Fin 4 → ℝ`, expressed with `cyc5Rho`. -/
noncomputable def heckeSectorVol (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) : ℝ :=
  cyc5Rho * (N2 - N1) * ((v2 - v1) / (2 * Real.log phi)) *
    ((th1b - th1a) / (2 * Real.pi / 10)) * ((th2b - th2a) / (2 * Real.pi))

lemma heckeSectorVol_eq_formula (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) :
    heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b =
      (1 / (5 * Real.sqrt 5)) * (N2 - N1) * (v2 - v1) * (th1b - th1a) * (th2b - th2a) := by
  unfold heckeSectorVol cyc5Rho
  have hlog : Real.log phi ≠ 0 := (Real.log_pos phi_gt_one).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  ring

lemma heckeSectorVol_nonneg {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN : N1 ≤ N2) (hv : v1 ≤ v2) (h1 : th1a ≤ th1b) (h2 : th2a ≤ th2b) :
    0 ≤ heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b := by
  rw [heckeSectorVol_eq_formula]
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hN' : 0 ≤ N2 - N1 := sub_nonneg.mpr hN
  have hv' : 0 ≤ v2 - v1 := sub_nonneg.mpr hv
  have h1' : 0 ≤ th1b - th1a := sub_nonneg.mpr h1
  have h2' : 0 ≤ th2b - th2a := sub_nonneg.mpr h2
  positivity

lemma measurableSet_heckeParamBox (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) :
    MeasurableSet (heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b) := by
  unfold heckeParamBox
  refine MeasurableSet.univ_pi fun i => ?_
  fin_cases i
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Ico
  · exact measurableSet_Ico

lemma volume_heckeParamBox {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN : N1 ≤ N2) (hv : v1 ≤ v2) (h1 : th1a ≤ th1b) (h2 : th2a ≤ th2b) :
    volume (heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b) =
      ENNReal.ofReal ((N2 - N1) * (v2 - v1) * (th1b - th1a) * (th2b - th2a)) := by
  unfold heckeParamBox
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    Real.volume_Ioc, Real.volume_Ico]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hN),
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hv)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hv)) (sub_nonneg.mpr h1))]

/-- Exact Lebesgue measure of any 4D polar-hyperbolic sector in `Fin 4 → ℝ` coordinates. -/
theorem volume_heckeSectorSet {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN0 : 0 ≤ N1) (hN : N1 ≤ N2) (hv : v1 ≤ v2)
    (h1a : 0 ≤ th1a) (h1 : th1a ≤ th1b) (h1b : th1b ≤ 2 * Real.pi)
    (h2a : 0 ≤ th2a) (h2 : th2a ≤ th2b) (h2b : th2b ≤ 2 * Real.pi) :
    volume (heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b) =
      ENNReal.ofReal (heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b) := by
  unfold heckeSectorSet
  rw [volume_preimage_heckeLinEquiv]
  set S := heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b
  have hS_sub : S ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} := by
    intro p hp
    have h0 := hp 0 (Set.mem_univ 0)
    have h2' := hp 2 (Set.mem_univ 2)
    have h3' := hp 3 (Set.mem_univ 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioc, Set.mem_Ico] at h0 h2' h3'
    exact ⟨lt_of_le_of_lt hN0 h0.1, le_trans h1a h2'.1, lt_of_lt_of_le h2'.2 h1b,
      le_trans h2a h3'.1, lt_of_lt_of_le h3'.2 h2b⟩
  have hvol_img : volume (heckePolar '' S) =
      ENNReal.ofReal (1 / 4) * volume S := by
    rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume
      (measurableSet_heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b)
      (fun p hp => (hasFDerivAt_heckePolar (hS_sub hp).1).hasFDerivWithinAt)
      (injOn_heckePolar.mono hS_sub)]
    have hcongr : ∀ p ∈ S, ENNReal.ofReal |(heckePolarDeriv p).det| = ENNReal.ofReal (1 / 4) :=
      fun p hp => by rw [abs_det_heckePolarDeriv (hS_sub hp).1]
    rw [setLIntegral_congr_fun (measurableSet_heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b) hcongr,
      setLIntegral_const]
  rw [hvol_img, volume_heckeParamBox hN hv h1 h2, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / (5 * Real.sqrt 5)),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 / (5 * Real.sqrt 5) * (1 / 4)),
      heckeSectorVol_eq_formula]
  congr 1
  ring

/-- Fundamental domain in `Fin 4 → ℝ` for norm `≤ X`. -/
noncomputable def heckePrimarySet (X : ℝ) : Set (Fin 4 → ℝ) :=
  heckeSectorSet 0 X 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi)

lemma volume_heckePrimarySet {X : ℝ} (hX : 0 ≤ X) :
    volume (heckePrimarySet X) = ENNReal.ofReal (cyc5Rho * X) := by
  unfold heckePrimarySet
  rw [volume_heckeSectorSet le_rfl hX (by linarith [Real.log_pos phi_gt_one])
    le_rfl (by positivity) (by linarith [Real.pi_pos]) le_rfl (by positivity) le_rfl]
  congr 1
  unfold heckeSectorVol
  have hlog : 2 * Real.log phi ≠ 0 := by linarith [Real.log_pos phi_gt_one]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hpi10 : 2 * Real.pi / 10 ≠ 0 := by positivity
  simp only [sub_zero, div_self hlog, div_self hpi10, div_self hpi, mul_one]

/-- Exact value of `∫_{PrimaryDomain(X)} ψ_{λ, k1, k2}(x) dx` in `Fin 4 → ℝ`. -/
noncomputable def heckePrimaryIntegral (X lam : ℝ) (k1 k2 : ℤ) : ℂ :=
  ((1 / (5 * Real.sqrt 5) * X : ℝ) : ℂ) *
    (∫ v in (0 : ℝ)..(2 * Real.log phi), Complex.exp (↑(lam * v) * Complex.I)) *
    (∫ t1 in (0 : ℝ)..(2 * Real.pi / 10), Complex.exp (↑((k1 : ℝ) * t1) * Complex.I)) *
    (∫ t2 in (0 : ℝ)..(2 * Real.pi), Complex.exp (↑((k2 : ℝ) * t2) * Complex.I))

lemma heckePrimaryIntegral_zero_params (X : ℝ) :
    heckePrimaryIntegral X 0 0 0 = ((cyc5Rho * X : ℝ) : ℂ) := by
  unfold heckePrimaryIntegral cyc5Rho
  simp only [zero_mul, Int.cast_zero, Complex.ofReal_zero, Complex.exp_zero,
    intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one]
  push_cast
  have h5 : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  ring

lemma heckeEmb1_heckeLinEquiv_symm_polar {p : Fin 4 → ℝ} :
    heckeEmb1 (heckeLinEquiv.symm (heckePolar p)) =
      (((p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2) : ℝ) : ℂ) *
        Complex.exp ((p 2 : ℂ) * Complex.I) := by
  have hlin : heckeLin (heckeLinEquiv.symm (heckePolar p)) = heckePolar p := by
    rw [← heckeLinEquiv_apply]; exact heckeLinEquiv.apply_symm_apply (heckePolar p)
  have h0 : (heckeEmb1 (heckeLinEquiv.symm (heckePolar p))).re = heckePolar p 0 := by
    rw [← heckeLin_apply_0, hlin]
  have h1 : (heckeEmb1 (heckeLinEquiv.symm (heckePolar p))).im = heckePolar p 1 := by
    rw [← heckeLin_apply_1, hlin]
  apply Complex.ext
  · rw [h0, heckePolar]
    simp only [Matrix.cons_val_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  · rw [h1, heckePolar]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

lemma heckeEmb2_heckeLinEquiv_symm_polar {p : Fin 4 → ℝ} :
    heckeEmb2 (heckeLinEquiv.symm (heckePolar p)) =
      (((p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2) : ℝ) : ℂ) *
        Complex.exp ((p 3 : ℂ) * Complex.I) := by
  have hlin : heckeLin (heckeLinEquiv.symm (heckePolar p)) = heckePolar p := by
    rw [← heckeLinEquiv_apply]; exact heckeLinEquiv.apply_symm_apply (heckePolar p)
  have h2 : (heckeEmb2 (heckeLinEquiv.symm (heckePolar p))).re = heckePolar p 2 := by
    rw [← heckeLin_apply_2, hlin]
  have h3 : (heckeEmb2 (heckeLinEquiv.symm (heckePolar p))).im = heckePolar p 3 := by
    rw [← heckeLin_apply_3, hlin]
  apply Complex.ext
  · rw [h2, heckePolar]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Matrix.tail_cons, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  · rw [h3, heckePolar]
    simp only [Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

lemma heckePsiC_heckePolar {p : Fin 4 → ℝ} (hu : 0 < p 0) (lam : ℝ) (k1 k2 : ℤ) :
    heckePsiC lam k1 k2
        (heckeEmb1 (heckeLinEquiv.symm (heckePolar p)))
        (heckeEmb2 (heckeLinEquiv.symm (heckePolar p))) =
      Complex.exp (↑(lam * p 1 + (k1 : ℝ) * p 2 + (k2 : ℝ) * p 3) * Complex.I) := by
  rw [heckeEmb1_heckeLinEquiv_symm_polar, heckeEmb2_heckeLinEquiv_symm_polar]
  have hr1 : 0 < (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2) :=
    mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
  have hr2 : 0 < (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2) :=
    mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)
  rw [heckePsiC_polar lam k1 k2 hr1 hr2 (p 2) (p 3)]
  have hrat : Real.log (((p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)) /
      ((p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2))) = p 1 := by
    rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos hu _).ne', ← Real.exp_sub, Real.log_exp]
    ring
  rw [hrat]

set_option maxHeartbeats 400000 in
/-- Exact formula for the 4D integral of `heckePsiC` over `heckePrimarySet X`. -/
theorem integral_heckePsiC_primarySet {X : ℝ} (hX : 0 ≤ X) (lam : ℝ) (k1 k2 : ℤ) :
    (∫ x in heckePrimarySet X, heckePsiC lam k1 k2 (heckeEmb1 x) (heckeEmb2 x)) =
      heckePrimaryIntegral X lam k1 k2 := by
  let g : (Fin 4 → ℝ) → ℂ := fun w =>
    heckePsiC lam k1 k2 (heckeEmb1 (heckeLinEquiv.symm w)) (heckeEmb2 (heckeLinEquiv.symm w))
  set S := heckeParamBox 0 X 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi)
  have hS_sub : S ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} := by
    intro p hp
    have h0 := hp 0 (Set.mem_univ 0)
    have h2 := hp 2 (Set.mem_univ 2)
    have h3 := hp 3 (Set.mem_univ 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioc, Set.mem_Ico] at h0 h2 h3
    exact ⟨h0.1, h2.1, lt_of_lt_of_le h2.2 (by linarith [Real.pi_pos]), h3.1, h3.2⟩
  have hchg_lin :
      (∫ x in heckeLinEquiv ⁻¹' (heckePolar '' S),
        heckePsiC lam k1 k2 (heckeEmb1 x) (heckeEmb2 x)) =
      (4 / (5 * Real.sqrt 5)) • ∫ w in heckePolar '' S, g w := by
    have hlin := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := heckeLinEquiv ⁻¹' (heckePolar '' S))
      (f := (heckeLinEquiv : (Fin 4 → ℝ) → (Fin 4 → ℝ)))
      (f' := fun _ => heckeLinEquiv.toContinuousLinearMap)
      (g := g)
    have hmeas_img : MeasurableSet (heckePolar '' S) :=
      MeasureTheory.measurable_image_of_fderivWithin
        (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
        (fun p hp => (hasFDerivAt_heckePolar (hS_sub hp).1).hasFDerivWithinAt)
        (injOn_heckePolar.mono hS_sub)
    have hmeas_pre : MeasurableSet (heckeLinEquiv ⁻¹' (heckePolar '' S)) :=
      heckeLinEquiv.toContinuousLinearMap.continuous.measurable hmeas_img
    have himg_eq : heckeLinEquiv '' (heckeLinEquiv ⁻¹' (heckePolar '' S)) = heckePolar '' S :=
      Set.image_preimage_eq _ heckeLinEquiv.surjective
    have hdet : |(heckeLinEquiv.toContinuousLinearMap).det| = 5 * Real.sqrt 5 / 4 := by
      change |LinearMap.det heckeLin| = _
      exact abs_det_heckeLin
    have h1 := hlin hmeas_pre (fun _ _ => heckeLinEquiv.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
      heckeLinEquiv.injective.injOn
    rw [himg_eq] at h1
    simp only [hdet, g, LinearEquiv.symm_apply_apply] at h1
    rw [MeasureTheory.integral_smul] at h1
    rw [h1, smul_smul]
    have hinv : (4 / (5 * Real.sqrt 5)) * (5 * Real.sqrt 5 / 4) = 1 := by
      have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [hinv, one_smul]
  have hchg_pol :
      (∫ w in heckePolar '' S, g w) =
      (1 / 4 : ℝ) • ∫ p in S,
        Complex.exp (↑(lam * p 1 + (k1 : ℝ) * p 2 + (k2 : ℝ) * p 3) * Complex.I) := by
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
      (fun p hp => (hasFDerivAt_heckePolar (hS_sub hp).1).hasFDerivWithinAt)
      (injOn_heckePolar.mono hS_sub)]
    rw [← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
      fun p hp => ?_
    rw [abs_det_heckePolarDeriv (hS_sub hp).1]
    congr 1
    exact heckePsiC_heckePolar (hS_sub hp).1 lam k1 k2
  change (∫ x in heckeLinEquiv ⁻¹' (heckePolar '' S),
    heckePsiC lam k1 k2 (heckeEmb1 x) (heckeEmb2 x)) = _
  rw [hchg_lin, hchg_pol, smul_smul]
  have hbox_int :
      (∫ p in S, Complex.exp (↑(lam * p 1 + (k1 : ℝ) * p 2 + (k2 : ℝ) * p 3) * Complex.I)) =
      (X : ℂ) *
      (∫ v in (0 : ℝ)..(2 * Real.log phi), Complex.exp (↑(lam * v) * Complex.I)) *
      (∫ t1 in (0 : ℝ)..(2 * Real.pi / 10), Complex.exp (↑((k1 : ℝ) * t1) * Complex.I)) *
      (∫ t2 in (0 : ℝ)..(2 * Real.pi), Complex.exp (↑((k2 : ℝ) * t2) * Complex.I)) := by
    let e4 : (Fin 4 → ℝ) ≃ᵐ (ℝ × (ℝ × (ℝ × ℝ))) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
                (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
                  (MeasurableEquiv.funUnique (Fin 1) ℝ))))))
    have he4_apply : ∀ p : Fin 4 → ℝ, e4 p = (p 0, (p 1, (p 2, p 3))) := fun p => rfl
    have hmp : MeasurePreserving e4 volume (volume.prod (volume.prod (volume.prod volume))) := by
      refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans ?_
      refine (MeasurePreserving.id volume).prod ?_
      refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
      refine (MeasurePreserving.id volume).prod ?_
      refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
      exact (MeasurePreserving.id volume).prod
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
    set R := Set.Ioc (0 : ℝ) X ×ˢ (Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
      (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)))
    have hpre : e4 ⁻¹' R = S := by
      ext p
      rw [Set.mem_preimage, he4_apply]
      constructor
      · intro hp i _
        rcases hp with ⟨h0, h1, h2, h3⟩
        fin_cases i <;> assumption
      · intro hp
        exact ⟨hp 0 (Set.mem_univ 0), hp 1 (Set.mem_univ 1),
          hp 2 (Set.mem_univ 2), hp 3 (Set.mem_univ 3)⟩
    let F : ℝ × ℝ × ℝ × ℝ → ℂ := fun q =>
      Complex.exp (↑(lam * q.2.1 + (k1 : ℝ) * q.2.2.1 + (k2 : ℝ) * q.2.2.2) * Complex.I)
    have hcomp : ∀ p : Fin 4 → ℝ,
        Complex.exp (↑(lam * p 1 + (k1 : ℝ) * p 2 + (k2 : ℝ) * p 3) * Complex.I) = F (e4 p) := by
      intro p; simp [F, he4_apply]
    simp_rw [hcomp]
    rw [← hpre, hmp.setIntegral_preimage_emb e4.measurableEmbedding F R]
    have hfac : ∀ q : ℝ × ℝ × ℝ × ℝ,
        F q = (1 : ℂ) * (Complex.exp (↑(lam * q.2.1) * Complex.I) *
            (Complex.exp (↑((k1 : ℝ) * q.2.2.1) * Complex.I) *
              Complex.exp (↑((k2 : ℝ) * q.2.2.2) * Complex.I))) := by
      intro q
      dsimp only [F]
      rw [one_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hfac, R]
    have hmul1 :
        (∫ y in Set.Ioc (0 : ℝ) X ×ˢ (Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
            (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi))),
          (1 : ℂ) * (Complex.exp (↑(lam * y.2.1) * Complex.I) *
            (Complex.exp (↑((k1 : ℝ) * y.2.2.1) * Complex.I) *
              Complex.exp (↑((k2 : ℝ) * y.2.2.2) * Complex.I)))
          ∂volume.prod (volume.prod (volume.prod volume))) =
        (∫ _u in Set.Ioc (0 : ℝ) X, (1 : ℂ)) *
        (∫ z in Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
            (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)),
          Complex.exp (↑(lam * z.1) * Complex.I) *
            (Complex.exp (↑((k1 : ℝ) * z.2.1) * Complex.I) *
              Complex.exp (↑((k2 : ℝ) * z.2.2) * Complex.I))
          ∂volume.prod (volume.prod volume)) :=
      MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume.prod (volume.prod volume) : Measure (ℝ × ℝ × ℝ)))
        (f := fun _ : ℝ => (1 : ℂ))
        (g := fun z : ℝ × ℝ × ℝ => Complex.exp (↑(lam * z.1) * Complex.I) *
          (Complex.exp (↑((k1 : ℝ) * z.2.1) * Complex.I) *
            Complex.exp (↑((k2 : ℝ) * z.2.2) * Complex.I)))
        (Set.Ioc (0 : ℝ) X)
        (Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)))
    have hmul2 :
        (∫ z in Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
            (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)),
          Complex.exp (↑(lam * z.1) * Complex.I) *
            (Complex.exp (↑((k1 : ℝ) * z.2.1) * Complex.I) *
              Complex.exp (↑((k2 : ℝ) * z.2.2) * Complex.I))
          ∂volume.prod (volume.prod volume)) =
        (∫ v in Set.Ico (0 : ℝ) (2 * Real.log phi), Complex.exp (↑(lam * v) * Complex.I)) *
        (∫ w in Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi),
          Complex.exp (↑((k1 : ℝ) * w.1) * Complex.I) *
            Complex.exp (↑((k2 : ℝ) * w.2) * Complex.I)
          ∂volume.prod volume) :=
      MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume.prod volume : Measure (ℝ × ℝ)))
        (f := fun v : ℝ => Complex.exp (↑(lam * v) * Complex.I))
        (g := fun w : ℝ × ℝ => Complex.exp (↑((k1 : ℝ) * w.1) * Complex.I) *
          Complex.exp (↑((k2 : ℝ) * w.2) * Complex.I))
        (Set.Ico (0 : ℝ) (2 * Real.log phi))
        (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi))
    have hmul3 :
        (∫ w in Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi),
          Complex.exp (↑((k1 : ℝ) * w.1) * Complex.I) *
            Complex.exp (↑((k2 : ℝ) * w.2) * Complex.I)
          ∂volume.prod volume) =
        (∫ t1 in Set.Ico (0 : ℝ) (2 * Real.pi / 10), Complex.exp (↑((k1 : ℝ) * t1) * Complex.I)) *
        (∫ t2 in Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (↑((k2 : ℝ) * t2) * Complex.I)) :=
      MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (f := fun t1 : ℝ => Complex.exp (↑((k1 : ℝ) * t1) * Complex.I))
        (g := fun t2 : ℝ => Complex.exp (↑((k2 : ℝ) * t2) * Complex.I))
        (Set.Ico (0 : ℝ) (2 * Real.pi / 10)) (Set.Ico (0 : ℝ) (2 * Real.pi))
    rw [hmul1, hmul2, hmul3]
    rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hX), sub_zero]
    have hico : ∀ (a b : ℝ) (f : ℝ → ℂ), a ≤ b →
        (∫ t in Set.Ico a b, f t) = ∫ t in a..b, f t := by
      intro a b f hab
      rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ico_eq_integral_Ioc]
    rw [hico 0 (2 * Real.log phi) _ (by linarith [Real.log_pos phi_gt_one]),
        hico 0 (2 * Real.pi / 10) _ (by positivity),
        hico 0 (2 * Real.pi) _ (by positivity)]
    ring
  rw [hbox_int]
  unfold heckePrimaryIntegral
  simp only [Complex.real_smul]
  push_cast
  ring

end Cyc5Mitsui

