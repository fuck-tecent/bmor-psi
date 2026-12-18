import Mathlib.Analysis.Complex.Basic
import Conjectures.QuantumProblems.SicAllDimensions.P002
import Conjectures.QuantumProblems.SicAllDimensions.P003

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open ModularGroup
open scoped MatrixGroups
namespace SIC
section DivisionRing
variable {K L : Type*} [DivisionRing K] [DivisionRing L]
def flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : K) : K :=
  ((M 0 0 : K) * τ + (M 0 1 : K)) / ((M 1 0 : K) * τ + (M 1 1 : K))
def fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : K) : K :=
  (M 1 0 : K) * τ + (M 1 1 : K)
theorem map_fltDenominator (f : K →+* L) (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : K) :
    f (fltDenominator M τ) = fltDenominator M (f τ) := by
  simp [fltDenominator]
theorem map_flt (f : K →+* L) (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : K) :
    f (flt M τ) = flt M (f τ) := by
  simp [flt]
theorem flt_upperTriangular (a b d : ℤ) (x : K) :
    flt !![a, b; 0, d] x = ((a : K) * x + b) / d := by
  simp [flt]
theorem fltDenominator_upperTriangular (a b d : ℤ) (x : K) :
    fltDenominator !![a, b; 0, d] x = d := by
  simp [fltDenominator]
end DivisionRing
@[simp]
lemma ofReal_fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℝ) :
    ((fltDenominator M τ : ℝ) : ℂ) = fltDenominator M (τ : ℂ) :=
  map_fltDenominator Complex.ofRealHom M τ
@[simp]
lemma ofReal_flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℝ) :
    ((flt M τ : ℝ) : ℂ) = flt M (τ : ℂ) :=
  map_flt Complex.ofRealHom M τ
theorem fltDenominator_tendsto {ι : Type*} {l : Filter ι} (M : (Matrix (Fin 2) (Fin 2) ℤ))
    {f : ι → ℂ} {τ : ℂ} (h : Filter.Tendsto f l (nhds τ)) :
    Filter.Tendsto (fun n => fltDenominator M (f n)) l (nhds (fltDenominator M τ)) := by
  unfold fltDenominator
  exact (tendsto_const_nhds.mul h).add tendsto_const_nhds
theorem flt_tendsto {ι : Type*} {l : Filter ι} (M : (Matrix (Fin 2) (Fin 2) ℤ))
    {f : ι → ℂ} {τ : ℂ} (h : Filter.Tendsto f l (nhds τ)) (hden : fltDenominator M τ ≠ 0) :
    Filter.Tendsto (fun n => flt M (f n)) l (nhds (flt M τ)) := by
  unfold flt
  exact ((tendsto_const_nhds.mul h).add tendsto_const_nhds).div
    (fltDenominator_tendsto M h) hden
theorem fltDenominator_ne_zero_of_irrational_of_det {τ : ℝ} (hτ : Irrational τ)
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : M.det ≠ 0) : fltDenominator M τ ≠ 0 := by
  intro h
  obtain ⟨hc, hd⟩ := ratCast_eq_zero_of_irrational_mul (a := (M 1 0 : ℚ))
    (b := -(M 1 1 : ℚ)) hτ
    (by unfold fltDenominator at h; push_cast; linarith)
  have hc' : M 1 0 = 0 := by exact_mod_cast hc
  have hd' : M 1 1 = 0 := by
    have : ((M 1 1 : ℤ) : ℚ) = 0 := by linarith [hd]
    exact_mod_cast this
  apply hM
  rw [Matrix.det_fin_two, hc', hd']
  ring
theorem Irrational.flt_of_det_ne_zero {τ : ℝ} (hτ : Irrational τ)
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : M.det ≠ 0) : Irrational (SIC.flt M τ) := by
  have hden := fltDenominator_ne_zero_of_irrational_of_det hτ hM
  unfold SIC.flt
  rintro ⟨q, hq⟩
  have hden' : (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) ≠ 0 := hden
  rw [eq_div_iff hden'] at hq
  obtain ⟨ha, hb⟩ := ratCast_eq_zero_of_irrational_mul
    (a := (M 0 0 : ℚ) - q * (M 1 0 : ℚ))
    (b := q * (M 1 1 : ℚ) - (M 0 1 : ℚ)) hτ (by push_cast; linear_combination -hq)
  apply hM
  have hzero : ((M.det : ℤ) : ℚ) = 0 := by
    rw [Matrix.det_fin_two]
    push_cast
    linear_combination (M 1 1 : ℚ) * ha + (M 1 0 : ℚ) * hb
  exact_mod_cast hzero
theorem fltDenominator_ne_zero_of_irrational {τ : ℝ} (hτ : Irrational τ)
    (M : SL(2, ℤ)) : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
  fltDenominator_ne_zero_of_irrational_of_det hτ (by simp [M.2])
theorem Irrational.flt {τ : ℝ} (hτ : Irrational τ) (M : SL(2, ℤ)) :
    Irrational (SIC.flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :=
  Irrational.flt_of_det_ne_zero hτ (by simp [M.2])
section Field
variable {K : Type*} [Field K]
lemma flt_inv_flt (M : SL(2, ℤ)) (τ : K)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    flt ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = τ := by
  have hdet' : (M.1 0 0 : K) * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 :=
    det_fin_two_cast_eq_one M
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl M]
  simp only [flt, fltDenominator] at hτ ⊢
  change ((M.1 1 1 : K) * (((M.1 0 0 : K) * τ + M.1 0 1) /
      ((M.1 1 0 : K) * τ + M.1 1 1)) + ((-M.1 0 1 : ℤ) : K)) /
    (((-M.1 1 0 : ℤ) : K) * (((M.1 0 0 : K) * τ + M.1 0 1) /
      ((M.1 1 0 : K) * τ + M.1 1 1)) + (M.1 0 0 : K)) = τ
  have hτ2 : τ * (M.1 1 0 : K) + (M.1 1 1 : K) ≠ 0 := by rw [mul_comm]; exact hτ
  field_simp [hτ2]
  refine (div_eq_iff ?_).mpr ?_
  · push_cast
    have hone : (M.1 0 0 : K) * τ * (-M.1 1 0) + M.1 0 1 * (-M.1 1 0) +
        M.1 0 0 * (τ * M.1 1 0 + M.1 1 1) = 1 := by linear_combination hdet'
    rw [show (M.1 0 0 : K) * τ * (-M.1 1 0) + M.1 0 1 * (-M.1 1 0) +
        M.1 0 0 * (τ * M.1 1 0 + M.1 1 1) = (M.1 0 0 * τ + M.1 0 1) * (-M.1 1 0) +
        M.1 0 0 * (τ * M.1 1 0 + M.1 1 1) from by ring] at hone
    rw [hone]
    norm_num
  · push_cast
    ring
lemma flt_inv_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    flt ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := by
  have h := flt_inv_flt M τ hτ
  rwa [hfix] at h
theorem fltDenominator_mul (A B : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : K)
    (hB : fltDenominator B τ ≠ 0) :
    fltDenominator (A * B) τ = fltDenominator A (flt B τ) * fltDenominator B τ := by
  unfold fltDenominator flt at *
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring
theorem flt_mul (A B : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : K) (hB : fltDenominator B τ ≠ 0) :
    flt (A * B) τ = flt A (flt B τ) := by
  unfold flt fltDenominator at *
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at *
  push_cast at *
  field_simp
  ring
theorem fltDenominator_of_mul_eq_of_flt_eq_self {A A' R : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hconj : A' * R = R * A) {β : ℝ} (hjR : fltDenominator R β ≠ 0)
    (hjA : fltDenominator A β ≠ 0) (hfix : flt A β = β) :
    fltDenominator A' (flt R β) = fltDenominator A β := by
  have h1 := fltDenominator_mul A' R β hjR
  have h2 := fltDenominator_mul R A β hjA
  rw [hfix] at h2
  rw [hconj, h2, mul_comm] at h1
  exact mul_right_cancel₀ hjR h1.symm
theorem flt_of_mul_eq_of_flt_eq_self {A A' R : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hconj : A' * R = R * A) {β : ℝ} (hjR : fltDenominator R β ≠ 0)
    (hjA : fltDenominator A β ≠ 0) (hfix : flt A β = β) :
    flt A' (flt R β) = flt R β := by
  rw [← flt_mul A' R β hjR, hconj,
    flt_mul R A β hjA, hfix]
lemma fltDenominator_inv_flt (M : SL(2, ℤ)) (τ : K)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
        (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 1 := by
  have h := fltDenominator_mul
    ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ hτ
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one] at h
  simpa [fltDenominator] using h.symm
theorem inv_fltDenominator_eq (M : SL(2, ℤ)) (τ : K)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ =
      (M 0 0 : K) - (M 1 0 : K) * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have h := fltDenominator_inv_flt M τ hτ
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl M] at h
  change ((((-M.1 1 0 : ℤ) : K) * flt (M : Matrix (Fin 2) (Fin 2) ℤ) τ +
    (M.1 0 0 : K)) * ((M.1 1 0 : K) * τ + M.1 1 1)) = 1 at h
  push_cast at h
  have h' : ((M 0 0 : K) - (M 1 0 : K) * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 1 := by
    convert h using 1
    simp only [fltDenominator]
    ring
  exact (eq_inv_of_mul_eq_one_left h').symm
theorem div_fltDenominator_eq (M : SL(2, ℤ)) (τ : K)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    τ / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (M 1 1 : K) * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ - (M 0 1 : K) := by
  have hdet : (M.1 0 0 : K) * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 :=
    det_fin_two_cast_eq_one M
  simp only [flt, fltDenominator] at hτ ⊢
  apply (div_eq_iff hτ).2
  have hτ' : τ * (M.1 1 0 : K) + (M.1 1 1 : K) ≠ 0 := by
    rw [mul_comm]
    exact hτ
  field_simp [hτ']
  linear_combination -τ * hdet
theorem intCast_add_intCast_mul_div_fltDenominator (M : SL(2, ℤ)) (τ : K)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (m n : ℤ) :
    ((m : K) + n * τ) / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      ((m * M 0 0 - n * M 0 1 : ℤ) : K) +
        ((n * M 1 1 - m * M 1 0 : ℤ) : K) * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  calc
    _ = (m : K) * (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ +
          n * (τ / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by ring
    _ = _ := by
      rw [inv_fltDenominator_eq M τ hτ, div_fltDenominator_eq M τ hτ]
      push_cast
      ring
theorem fltDenominator_mul_intCast_add_intCast_mul (M : SL(2, ℤ)) (τ : K)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (m n : ℤ) :
    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ * ((m : K) + n * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      ((m * M 1 1 + n * M 0 1 : ℤ) : K) + ((m * M 1 0 + n * M 0 0 : ℤ) : K) * τ := by
  have hnum : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ * flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (M 0 0 : K) * τ + (M 0 1 : K) := by
    simp only [flt, fltDenominator] at hτ ⊢
    field_simp [hτ]
  calc
    _ = (m : K) * fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          n * (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
            flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by ring
    _ = _ := by
      rw [hnum]
      simp only [fltDenominator]
      push_cast
      ring
theorem fltDenominator_im (M : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) :
    (fltDenominator M τ).im = (M 1 0 : ℝ) * τ.im := by
  simp [fltDenominator, Complex.mul_im]
theorem flt_im (M : SL(2, ℤ)) (τ : ℂ) :
    (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im =
      τ.im / Complex.normSq (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  have hdet : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  simp only [flt, fltDenominator] at *
  rw [Complex.div_im, div_sub_div_same]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  linear_combination τ.im * hdet
theorem fltDenominator_ne_zero_of_im_ne_zero (M : SL(2, ℤ)) {τ : ℂ} (hτ : τ.im ≠ 0) :
    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
  intro h
  have him : (M 1 0 : ℝ) * τ.im = 0 := by
    have := congrArg Complex.im h
    simpa [fltDenominator] using this
  have hc : M 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h' | h'
    · exact_mod_cast h'
    · exact absurd h' hτ
  have hd : M 1 1 = 0 := by
    rw [fltDenominator, hc] at h
    exact_mod_cast (by simpa using h : ((M 1 1 : ℤ) : ℂ) = 0)
  have : (0 : ℤ) = 1 := by rw [← M.2, Matrix.det_fin_two, hc, hd]; ring
  exact absurd this (by decide)
theorem flt_im_pos (M : SL(2, ℤ)) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := by
  have hne := fltDenominator_ne_zero_of_im_ne_zero M hτ.ne'
  rw [flt_im M]
  exact div_pos hτ (Complex.normSq_pos.mpr hne)
@[simp]
theorem fltDenominator_one (τ : K) :
    fltDenominator (1 : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 1 := by
  simp [fltDenominator]
@[simp]
theorem flt_one (τ : K) : flt (1 : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := by
  simp [flt]
theorem fltDenominator_pow_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (k : ℕ) :
    fltDenominator ((M ^ k : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, fltDenominator_mul _ _ τ hden, hfix,
        ih, pow_succ]
theorem flt_pow_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (k : ℕ) :
    flt ((M ^ k : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := by
  induction k with
  | zero => simp [flt]
  | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, flt_mul _ _ τ hden, hfix, ih]
theorem flt_mul_of_flt_eq_self {M N : (Matrix (Fin 2) (Fin 2) ℤ)} {τ : K}
    (hM : flt M τ = τ) (hN : flt N τ = τ) (hNden : fltDenominator N τ ≠ 0) : flt (M * N) τ = τ := by
  rw [flt_mul _ _ τ hNden, hN, hM]
theorem fltDenominator_mul_of_flt_eq_self {M N : (Matrix (Fin 2) (Fin 2) ℤ)} {τ : K}
    (hN : flt N τ = τ) (hNden : fltDenominator N τ ≠ 0) :
    fltDenominator (M * N) τ = fltDenominator M τ * fltDenominator N τ := by
  rw [fltDenominator_mul _ _ τ hNden, hN]
theorem fltDenominator_inv_mul_self_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 1 := by
  simpa only [hfix] using fltDenominator_inv_flt M τ hden
theorem fltDenominator_zpow_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (k : ℤ) :
    fltDenominator ((M ^ k : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ^ k := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast]
    exact fltDenominator_pow_of_flt_eq_self hden hfix n
  · have hpowfix := flt_pow_of_flt_eq_self hden hfix n
    have hpowden := fltDenominator_pow_of_flt_eq_self hden hfix n
    have hpowden_ne :
        fltDenominator ((M ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
      rw [hpowden]
      exact pow_ne_zero n hden
    have hinv := fltDenominator_inv_mul_self_of_flt_eq_self hpowden_ne hpowfix
    rw [zpow_neg, zpow_natCast]
    change fltDenominator
        (((M ^ n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ^ (-(n : ℤ))
    rw [zpow_neg, zpow_natCast]
    rw [hpowden] at hinv
    exact eq_inv_of_mul_eq_one_left hinv
theorem flt_zpow_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (k : ℤ) :
    flt ((M ^ k : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast]
    exact flt_pow_of_flt_eq_self hden hfix n
  · have hpowfix := flt_pow_of_flt_eq_self hden hfix n
    have hpowden := fltDenominator_pow_of_flt_eq_self hden hfix n
    have hpowden_ne :
        fltDenominator ((M ^ n : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
      rw [hpowden]
      exact pow_ne_zero n hden
    rw [zpow_neg, zpow_natCast]
    exact flt_inv_of_flt_eq_self hpowden_ne hpowfix
theorem flt_ne_zero_of_irrational {τ : ℝ} (hτ : Irrational τ)
    (M : SL(2, ℤ)) : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
  (Irrational.flt hτ M).ne_zero
theorem flt_T_zpow (r : ℤ) (x : K) :
    flt ((T ^ r : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x = x + r := by
  unfold flt
  rw [coe_T_zpow]
  norm_num
@[simp]
theorem fltDenominator_T_zpow (r : ℤ) (x : K) :
    fltDenominator ((T ^ r : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x = 1 := by
  unfold fltDenominator
  rw [coe_T_zpow]
  norm_num
theorem flt_S (y : K) : flt ((S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y = -1 / y := by
  unfold flt
  rw [coe_S]
  norm_num
theorem fltDenominator_S (y : K) :
    fltDenominator ((S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) y = y := by
  unfold fltDenominator
  rw [coe_S]
  norm_num
theorem flt_sub_flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (x τ : K)
    (hx : fltDenominator M x ≠ 0) (hτ : fltDenominator M τ ≠ 0) :
    flt M x - flt M τ =
      (M.det : K) * (x - τ) / (fltDenominator M x * fltDenominator M τ) := by
  unfold flt fltDenominator at *
  rw [div_sub_div _ _ hx hτ, Matrix.det_fin_two]
  push_cast
  congr 1
  ring
theorem topLeft_div_lowerLeft_sub_flt (M : SL(2, ℤ)) (τ : K)
    (hc : (M 1 0 : K) ≠ 0)
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    (M 0 0 : K) / (M 1 0 : K) - flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      1 / ((M 1 0 : K) * fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  have hdet' : (M 0 0 : K) * (M 1 1 : K) - (M 0 1 : K) * (M 1 0 : K) = 1 :=
    det_fin_two_cast_eq_one M
  unfold flt fltDenominator at *
  field_simp
  linear_combination hdet'
lemma fltDenominator_add_inv_of_flt_eq_self {M : SL(2, ℤ)} {τ : K}
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hj0 : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
        (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ = ((M 0 0 + M 1 1 : ℤ) : K) := by
  have hjval : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (M 1 0 : K) * τ + (M 1 1 : K) := rfl
  have hnum : (M 0 0 : K) * τ + (M 0 1 : K) =
      τ * fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    have h : ((M 0 0 : K) * τ + (M 0 1 : K)) /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := hfix
    rw [div_eq_iff hj0] at h
    exact h
  have hdet : (M 0 0 : K) * (M 1 1 : K) - (M 0 1 : K) * (M 1 0 : K) = 1 :=
    det_fin_two_cast_eq_one M
  have hquad : ((M 0 0 : K) + (M 1 1 : K)) *
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ^ 2 + 1 := by
    rw [hjval] at hnum ⊢
    linear_combination hdet + (M 1 0 : K) * hnum
  push_cast
  field_simp
  linear_combination -hquad
lemma trace_pos_of_flt_eq_self {M : SL(2, ℤ)} {τ : ℝ}
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    0 < M 0 0 + M 1 1 := by
  have h := fltDenominator_add_inv_of_flt_eq_self hfix hjac.ne'
  have hpos : (0 : ℝ) < ((M 0 0 + M 1 1 : ℤ) : ℝ) := by
    rw [← h]
    positivity
  exact_mod_cast hpos
theorem diag_eq_one_of_lowerLeft_eq_zero {M : SL(2, ℤ)} {τ : ℝ} (hz : M 1 0 = 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : M 0 0 = 1 ∧ M 1 1 = 1 := by
  have hdet : M 0 0 * M 1 1 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at h
    exact h
  have h11 : 0 < M 1 1 := by
    have h : (0 : ℝ) < (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) := hjac
    rw [hz, Int.cast_zero, zero_mul, zero_add] at h
    exact_mod_cast h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with h | h <;> omega
theorem topLeft_pos_of_lowerLeft_eq_zero {M : SL(2, ℤ)} {τ : ℝ}
    (hdenM : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (hz : M 1 0 = 0) :
    0 < M 0 0 := by
  rw [(diag_eq_one_of_lowerLeft_eq_zero hz hdenM).1]
  exact one_pos
theorem fltDenominator_eq_one_of_lowerLeft_eq_zero {M : SL(2, ℤ)} {τ : ℝ} (hz : M 1 0 = 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = 1 := by
  change (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) = 1
  rw [hz, (diag_eq_one_of_lowerLeft_eq_zero hz hjac).2]
  norm_num
theorem flt_eq_add_of_lowerLeft_eq_zero {M : SL(2, ℤ)} {τ : ℝ} (hz : M 1 0 = 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ + (M 0 1 : ℝ) := by
  obtain ⟨h00, h11⟩ := diag_eq_one_of_lowerLeft_eq_zero hz hjac
  change ((M 0 0 : ℝ) * τ + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) = τ + (M 0 1 : ℝ)
  rw [hz, h00, h11]
  push_cast
  ring
end Field
end SIC
end

section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
def hjStep (M : SL(2, ℤ)) : ℤ × SL(2, ℤ) :=
  (-((-(M 0 0)) / (M 1 0)), S⁻¹ * T ^ (-(-((-(M 0 0)) / (M 1 0)))) * M)
theorem hjStep_reconstruct (M : SL(2, ℤ)) :
    M = T ^ (hjStep M).1 * S * (hjStep M).2 := by
  simp only [hjStep]
  group
theorem hjStep_reconstruct_coe (M : SL(2, ℤ)) :
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      ((T ^ (hjStep M).1 : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) *
        ((S : (Matrix (Fin 2) (Fin 2) ℤ)) * ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ))) := by
  have h := congrArg (fun N : SL(2, ℤ) => (N : (Matrix (Fin 2) (Fin 2) ℤ))) (hjStep_reconstruct M)
  simpa only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc] using h
theorem hjStep_snd_entries (M : SL(2, ℤ)) :
    (hjStep M).2 0 0 = M 1 0 ∧
      (hjStep M).2 1 0 = (hjStep M).1 * M 1 0 - M 0 0 := by
  simp only [hjStep]
  rw [S_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    coe_T_zpow, coe_S]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
  norm_num [zpow_neg]
  ring
theorem hjStep_snd_topRight (M : SL(2, ℤ)) : (hjStep M).2 0 1 = M 1 1 := by
  simp only [hjStep]
  rw [S_inv]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    coe_T_zpow, coe_S]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
  norm_num [zpow_neg]
theorem hjStep_snd_lowerLeft (M : SL(2, ℤ)) :
    (hjStep M).2 1 0 = (-(M 0 0)) % (M 1 0) := by
  rw [(hjStep_snd_entries M).2]
  have h := Int.ediv_mul_add_emod (-(M 0 0)) (M 1 0)
  have hcomm : (-(M 0 0)) / (M 1 0) * (M 1 0) = (M 1 0) * ((-(M 0 0)) / (M 1 0)) := mul_comm _ _
  simp only [hjStep]
  linarith
def wordToMatrix : List ℤ → SL(2, ℤ)
  | [] => 1
  | [r] => T ^ r
  | r :: rs => T ^ r * S * wordToMatrix rs
theorem wordToMatrix_cons_of_ne_nil (r : ℤ) (rs : List ℤ) (h : rs ≠ []) :
    wordToMatrix (r :: rs) = T ^ r * S * wordToMatrix rs := by
  match rs, h with
  | _ :: _, _ => rfl
def letterWord (bs : List ℤ) : SL(2, ℤ) :=
  (bs.map fun b => T ^ b * S).prod
@[simp]
theorem letterWord_nil : letterWord [] = 1 := rfl
@[simp]
theorem letterWord_cons (b : ℤ) (bs : List ℤ) :
    letterWord (b :: bs) = T ^ b * S * letterWord bs := by
  simp [letterWord]
@[simp]
theorem letterWord_singleton (a : ℤ) : letterWord [a] = T ^ a * S := by
  rw [letterWord_cons, letterWord_nil, mul_one]
structure IsHJWord (l : List ℤ) : Prop where
  two_le_length : 2 ≤ l.length
  interior_ge_two : ∀ x ∈ (l.drop 1).dropLast, 2 ≤ x
structure IsHJTail (l : List ℤ) : Prop where
  ne_nil : l ≠ []
  dropLast_ge_two : ∀ x ∈ l.dropLast, 2 ≤ x
theorem T_zpow_mul_S_mul_firstCol (r : ℤ) (N : SL(2, ℤ)) :
    (T ^ r * S * N : SL(2, ℤ)) 0 0 = r * N 0 0 - N 1 0 ∧
      (T ^ r * S * N : SL(2, ℤ)) 1 0 = N 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S, Matrix.mul_apply,
    Fin.sum_univ_two]
  norm_num
  ring
theorem T_zpow_firstCol (r : ℤ) :
    (T ^ r : SL(2, ℤ)) 0 0 = 1 ∧ (T ^ r : SL(2, ℤ)) 1 0 = 0 := by
  simp [coe_T_zpow]
theorem wordToMatrix_lowerLeft_lt_topLeft :
    ∀ {l : List ℤ}, IsHJTail l →
      0 ≤ (wordToMatrix l) 1 0 ∧ (wordToMatrix l) 1 0 < (wordToMatrix l) 0 0 := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl.ne_nil
  | cons r rest ih =>
    intro hl
    rcases eq_or_ne rest [] with hrest | hrest
    · subst hrest
      obtain ⟨ha, hc⟩ := T_zpow_firstCol r
      refine ⟨?_, ?_⟩ <;> rw [show wordToMatrix [r] = T ^ r from rfl] <;> omega
    · have hrec : IsHJTail rest :=
        ⟨hrest, fun x hx => hl.dropLast_ge_two x (by
          rw [List.dropLast_cons_of_ne_nil hrest]; exact List.mem_cons_of_mem _ hx)⟩
      have hr : 2 ≤ r := hl.dropLast_ge_two r (by
        rw [List.dropLast_cons_of_ne_nil hrest]; exact List.mem_cons_self)
      obtain ⟨hc0, hlt⟩ := ih hrec
      obtain ⟨ha, hc⟩ := T_zpow_mul_S_mul_firstCol r (wordToMatrix rest)
      rw [wordToMatrix_cons_of_ne_nil r rest hrest, ha, hc]
      constructor
      · omega
      · nlinarith
theorem hjStep_wordToMatrix_cons {r : ℤ} {rest : List ℤ} (h : IsHJTail rest) :
    hjStep (wordToMatrix (r :: rest)) = (r, wordToMatrix rest) := by
  obtain ⟨hc0, hlt⟩ := wordToMatrix_lowerLeft_lt_topLeft h
  set N := wordToMatrix rest with hN
  have hcons : wordToMatrix (r :: rest) = T ^ r * S * N :=
    wordToMatrix_cons_of_ne_nil r rest h.ne_nil
  obtain ⟨ha, hc⟩ := T_zpow_mul_S_mul_firstCol r N
  have hpos : 0 < N 0 0 := lt_of_le_of_lt hc0 hlt
  have hexp : -((-((wordToMatrix (r :: rest)) 0 0)) / ((wordToMatrix (r :: rest)) 1 0)) = r := by
    rw [hcons, ha, hc]
    have hrw : -(r * N 0 0 - N 1 0) = N 1 0 + (-r) * (N 0 0) := by ring
    rw [hrw, Int.add_mul_ediv_right _ _ hpos.ne', Int.ediv_eq_zero_of_lt hc0 hlt]
    ring
  refine Prod.ext ?_ ?_
  · exact hexp
  · change S⁻¹ * T ^ (-(-((-((wordToMatrix (r :: rest)) 0 0)) /
      ((wordToMatrix (r :: rest)) 1 0)))) * wordToMatrix (r :: rest) = N
    rw [hexp, hcons]
    group
theorem IsHJWord.isHJTail_tail {r : ℤ} {rest : List ℤ} (h : IsHJWord (r :: rest)) :
    IsHJTail rest :=
  ⟨fun hnil => by
      rw [hnil] at h
      simpa using h.two_le_length,
    fun x hx => h.interior_ge_two x (by simpa using hx)⟩
theorem wordToMatrix_lowerLeft_pos {l : List ℤ} (hl : IsHJWord l) :
    0 < (wordToMatrix l) 1 0 := by
  match l, hl with
  | r :: rest, hl =>
    have htail := hl.isHJTail_tail
    obtain ⟨hc0, hlt⟩ := wordToMatrix_lowerLeft_lt_topLeft htail
    rw [wordToMatrix_cons_of_ne_nil r rest htail.ne_nil,
      (T_zpow_mul_S_mul_firstCol r (wordToMatrix rest)).2]
    omega
end SIC
end

section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
private theorem hjStep_setup (M : SL(2, ℤ)) (τ : ℝ) (hτ : Irrational τ) :
    fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
      flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
      fltDenominator
        ((S : (Matrix (Fin 2) (Fin 2) ℤ)) * ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ))) τ ≠ 0 := by
  have hden' : fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_irrational hτ (hjStep M).2
  have hnum' : flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    flt_ne_zero_of_irrational hτ (hjStep M).2
  have hSM' : fltDenominator
      ((S : (Matrix (Fin 2) (Fin 2) ℤ)) * ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ))) τ ≠ 0 := by
    rw [fltDenominator_mul _ _ τ hden', fltDenominator_S]
    exact mul_ne_zero hnum' hden'
  exact ⟨hden', hnum', hSM'⟩
theorem flt_hjStep (M : SL(2, ℤ)) (τ : ℝ) (hτ : Irrational τ) :
    flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      ((hjStep M).1 : ℝ) - 1 / flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  obtain ⟨hden', _, hSM'⟩ := hjStep_setup M τ hτ
  have step1 : flt
      ((S : (Matrix (Fin 2) (Fin 2) ℤ)) * ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ))) τ =
      -1 / flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [flt_mul _ _ τ hden', flt_S]
  rw [hjStep_reconstruct_coe M,
    flt_mul _ _ τ hSM',
    step1, flt_T_zpow]
  ring
theorem fltDenominator_hjStep (M : SL(2, ℤ)) (τ : ℝ) (hτ : Irrational τ) :
    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  obtain ⟨hden', _, hSM'⟩ := hjStep_setup M τ hτ
  rw [hjStep_reconstruct_coe M, fltDenominator_mul _ _ τ hSM', fltDenominator_T_zpow,
    one_mul, fltDenominator_mul _ _ τ hden', fltDenominator_S]
theorem hjStep_topLeft_le (M : SL(2, ℤ)) (hc : 0 < M 1 0) :
    (M 0 0 : ℝ) ≤ (hjStep M).1 * (M 1 0 : ℝ) := by
  have hnn : 0 ≤ (hjStep M).2 1 0 := by
    rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hc.ne'
  rw [(hjStep_snd_entries M).2] at hnn
  have : (M 0 0 : ℤ) ≤ (hjStep M).1 * M 1 0 := by linarith
  exact_mod_cast this
theorem flt_and_fltDenominator_pos_of_hjStep (M : SL(2, ℤ)) (τ : ℝ) (hτ : Irrational τ)
    (hc : 0 < M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    0 < flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∧
      0 < fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have hcR : (0 : ℝ) < (M 1 0 : ℝ) := by exact_mod_cast hc
  have hbound := topLeft_div_lowerLeft_sub_flt M τ hcR.ne' hjac.ne'
  have hratio_pos :
      0 < (M 0 0 : ℝ) / (M 1 0 : ℝ) - flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [hbound]; positivity
  have hler : (M 0 0 : ℝ) / (M 1 0 : ℝ) ≤ ((hjStep M).1 : ℝ) :=
    (div_le_iff₀ hcR).mpr (hjStep_topLeft_le M hc)
  have hlt : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ < (hjStep M).1 := by linarith
  have hrec := flt_hjStep M τ hτ
  have hinv_pos : 0 < 1 / flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    have hkey : 1 / flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        (hjStep M).1 - flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by linarith
    rw [hkey]; linarith
  have hMpos : 0 < flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := one_div_pos.mp hinv_pos
  have hjac' := fltDenominator_hjStep M τ hτ
  have hjacpos : 0 < flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
      fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := hjac' ▸ hjac
  have heq : fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [hjac']; field_simp
  exact ⟨hMpos, heq ▸ div_pos hjac hMpos⟩
theorem coe_T_zpow_mul_S (b : ℤ) :
    ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) = !![b, -1; 1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S]
  norm_num [Matrix.mul_fin_two]
theorem flt_T_zpow_mul_S {K : Type*} [Field K] (b : ℤ) {x : K} (hx : x ≠ 0) :
    flt ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x = b - 1 / x := by
  rw [flt, coe_T_zpow_mul_S]
  norm_num
  field_simp
  ring
theorem fltDenominator_T_zpow_mul_S {K : Type*} [Field K] (b : ℤ) (x : K) :
    fltDenominator ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) x = x := by
  rw [fltDenominator, coe_T_zpow_mul_S]
  norm_num
theorem letterWord_cons_apply_one (a : ℤ) (w : List ℤ) (j : Fin 2) :
    letterWord (a :: w) 1 j = letterWord w 0 j := by
  rw [letterWord_cons, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow_mul_S]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem letterWord_cons_apply_zero (a : ℤ) (w : List ℤ) (j : Fin 2) :
    letterWord (a :: w) 0 j = a * letterWord w 0 j - letterWord w 1 j := by
  rw [letterWord_cons, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow_mul_S]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring
theorem fltDenominator_letterWord_cons {K : Type*} [Field K] (a : ℤ) (w : List ℤ) {τ : K}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    fltDenominator (letterWord (a :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  rw [letterWord_cons, Matrix.SpecialLinearGroup.coe_mul,
    fltDenominator_mul _ _ τ hden, fltDenominator_T_zpow_mul_S]
theorem flt_letterWord_cons {K : Type*} [Field K] (a : ℤ) (w : List ℤ) {τ : K}
    (hden : fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hσ : flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    flt (letterWord (a :: w) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      a - 1 / flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  rw [letterWord_cons, Matrix.SpecialLinearGroup.coe_mul, flt_mul _ _ τ hden,
    flt_T_zpow_mul_S a hσ]
theorem letterWord_eq_wordToMatrix (bs : List ℤ) :
    letterWord bs = wordToMatrix (bs ++ [0]) := by
  induction bs with
  | nil => simp [wordToMatrix]
  | cons a bs ih =>
      rw [letterWord_cons, List.cons_append,
        wordToMatrix_cons_of_ne_nil a (bs ++ [0]) (by simp), ← ih]
theorem hjStep_letterWord_cons (a : ℤ) {bs : List ℤ} (hbs : ∀ b ∈ bs, 2 ≤ b) :
    hjStep (letterWord (a :: bs)) = (a, letterWord bs) := by
  have htail : IsHJTail (bs ++ [0]) := by
    refine ⟨by simp, ?_⟩
    simpa using hbs
  simpa only [letterWord_eq_wordToMatrix, List.cons_append] using
    (hjStep_wordToMatrix_cons (r := a) htail)
theorem forall_tail_tails_of_cons {P : List ℤ → Prop} (a : ℤ) (l : List ℤ)
    (h : ∀ w ∈ (a :: l).tail.tails, P w) :
    ∀ w ∈ l.tail.tails, P w := by
  cases l with
  | nil => simpa using h
  | cons b l =>
      intro w hw
      exact h w (by
        simp only [List.tail_cons, List.tails_cons, List.mem_cons]
        exact Or.inr hw)
theorem letterWord_lowerLeft_pos (a : ℤ) {bs : List ℤ}
    (hbs : ∀ b ∈ bs, 2 ≤ b) : 0 < letterWord (a :: bs) 1 0 := by
  rw [letterWord_cons_apply_one, letterWord_eq_wordToMatrix]
  have htail : IsHJTail (bs ++ [0]) := by
    refine ⟨by simp, ?_⟩
    simpa using hbs
  obtain ⟨hnn, hlt⟩ := wordToMatrix_lowerLeft_lt_topLeft htail
  omega
theorem letterWord_lowerLeft_nonneg {bs : List ℤ} (hbs : ∀ b ∈ bs.tail, 2 ≤ b) :
    0 ≤ letterWord bs 1 0 := by
  cases bs with
  | nil => simp [letterWord_nil]
  | cons a bs => exact (letterWord_lowerLeft_pos a hbs).le
end SIC
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def gammaSubgroup (r : Fin 2 → ℚ) : Subgroup SL(2, ℤ) where
  carrier := {M | ∀ i, ∃ n : ℤ,
    ∑ j, (((M : (Matrix (Fin 2) (Fin 2) ℤ)) i j : ℚ) - if i = j then 1 else 0) * r j =
      (n : ℚ)}
  one_mem' := by
    intro i
    exact ⟨0, by simp [Matrix.one_apply]⟩
  mul_mem' := by
    intro M N hM hN i
    obtain ⟨n₀, hn₀⟩ := hN 0
    obtain ⟨n₁, hn₁⟩ := hN 1
    obtain ⟨m, hm⟩ := hM i
    refine ⟨M i 0 * n₀ + M i 1 * n₁ + m, ?_⟩
    fin_cases i <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two] at hn₀ hn₁ hm ⊢ <;>
      linear_combination (M _ 0 : ℚ) * hn₀ + (M _ 1 : ℚ) * hn₁ + hm
  inv_mem' := by
    intro M hM
    obtain ⟨n₀, hn₀⟩ := hM 0
    obtain ⟨n₁, hn₁⟩ := hM 1
    intro i
    refine ⟨-(M⁻¹ i 0 * n₀ + M⁻¹ i 1 * n₁), ?_⟩
    have h := congrArg (fun A : SL(2, ℤ) => ∑ j, (A i j : ℚ) * r j)
      (inv_mul_cancel M)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
    generalize M⁻¹ = N at *
    fin_cases i <;> norm_num [Fin.sum_univ_two, Matrix.one_apply] at h hn₀ hn₁ ⊢ <;>
      linear_combination h - (N _ 0 : ℚ) * hn₀ - (N _ 1 : ℚ) * hn₁
lemma neg_mem_gammaSubgroup {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) : M ∈ gammaSubgroup (-r) := by
  intro i
  obtain ⟨n, hn⟩ := hM i
  refine ⟨-n, ?_⟩
  rw [Fin.sum_univ_two] at hn ⊢
  simp only [Pi.neg_apply]
  push_cast
  linear_combination -hn
lemma inv_mem_gammaSubgroup {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) : M⁻¹ ∈ gammaSubgroup r :=
  (gammaSubgroup r).inv_mem hM
lemma add_intVec_mem_gammaSubgroup {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (s : Fin 2 → ℤ) :
    M ∈ gammaSubgroup (r + fun i => (s i : ℚ)) := by
  intro i
  obtain ⟨n, hn⟩ := hM i
  rw [Fin.sum_univ_two] at hn
  fin_cases i
  · refine ⟨n + (M 0 0 - 1) * s 0 + M 0 1 * s 1, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Pi.add_apply] at hn ⊢
    norm_num at hn ⊢
    linarith
  · refine ⟨n + M 1 0 * s 0 + (M 1 1 - 1) * s 1, ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Pi.add_apply] at hn ⊢
    norm_num at hn ⊢
    linarith
section DivisionRing
variable {K L : Type*} [DivisionRing K] [DivisionRing L]
def fracSymplecticFormRat (r : Fin 2 → ℚ) (τ : K) : K :=
  (r 1 : K) * τ - (r 0 : K)
theorem map_fracSymplecticFormRat (f : K →+* L) (r : Fin 2 → ℚ) (τ : K) :
    f (fracSymplecticFormRat r τ) = fracSymplecticFormRat r (f τ) := by
  simp [fracSymplecticFormRat]
lemma fracSymplecticFormRat_neg (r : Fin 2 → ℚ) (τ : K) :
    fracSymplecticFormRat (-r) τ = -fracSymplecticFormRat r τ := by
  simp only [fracSymplecticFormRat, Pi.neg_apply, Rat.cast_neg, neg_mul]
  abel
theorem fracSymplecticFormRat_add [CharZero K] (u v : Fin 2 → ℚ) (τ : K) :
    fracSymplecticFormRat (u + v) τ =
      fracSymplecticFormRat u τ + fracSymplecticFormRat v τ := by
  simp only [fracSymplecticFormRat, Pi.add_apply, Rat.cast_add, add_mul]
  abel
theorem fracSymplecticFormRat_sub [CharZero K] (u v : Fin 2 → ℚ) (τ : K) :
    fracSymplecticFormRat (u - v) τ =
      fracSymplecticFormRat u τ - fracSymplecticFormRat v τ := by
  simp only [fracSymplecticFormRat, Pi.sub_apply, Rat.cast_sub, sub_mul]
  abel
theorem fracSymplecticFormRat_smul [CharZero K] (q : ℚ) (r : Fin 2 → ℚ) (τ : K) :
    fracSymplecticFormRat (q • r) τ = (q : K) * fracSymplecticFormRat r τ := by
  simp only [fracSymplecticFormRat, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, mul_sub]
end DivisionRing
@[simp]
lemma ofReal_fracSymplecticFormRat (r : Fin 2 → ℚ) (τ : ℝ) :
    ((fracSymplecticFormRat r τ : ℝ) : ℂ) = fracSymplecticFormRat r (τ : ℂ) :=
  map_fracSymplecticFormRat Complex.ofRealHom r τ
theorem fracSymplecticFormRat_tendsto {ι : Type*} {l : Filter ι} (r : Fin 2 → ℚ) {f : ι → ℂ}
    {τ : ℝ} (h : Filter.Tendsto f l (nhds (τ : ℂ))) :
    Filter.Tendsto (fun k => fracSymplecticFormRat r (f k)) l
      (nhds ((fracSymplecticFormRat r τ : ℝ) : ℂ)) := by
  rw [ofReal_fracSymplecticFormRat]
  unfold fracSymplecticFormRat
  exact (tendsto_const_nhds.mul h).sub tendsto_const_nhds
def nQP (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℚ :=
  -(M 1 0 : ℚ) * r 0 + (1 - (M 1 1 : ℚ)) * r 1
lemma nQP_neg (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    nQP (-r) M = -nQP r M := by
  simp only [nQP, Pi.neg_apply]
  ring
def ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) (r : Fin 2 → ℚ) : Fin 2 → ℚ :=
  (M.map (Int.cast : ℤ → ℚ)).mulVec r
theorem ratVecAction_sub_intVec_of_mem_gammaSubgroup {M : SL(2, ℤ)}
    {r : Fin 2 → ℚ} (hM : M ∈ gammaSubgroup r) :
    ∀ i, ∃ m : ℤ,
      ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r i - r i = (m : ℚ) := by
  intro i
  obtain ⟨m, hm⟩ := hM i
  refine ⟨m, ?_⟩
  fin_cases i <;>
    simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply] at hm ⊢ <;>
    norm_num at hm ⊢ <;>
    linarith
theorem fracSymplecticFormRat_ratVecAction {K : Type*} [Field K] [CharZero K]
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) (r : Fin 2 → ℚ) (τ : K) (hτ : fltDenominator M τ ≠ 0) :
    fracSymplecticFormRat (ratVecAction M r) (flt M τ) =
      (M.det : K) * fracSymplecticFormRat r τ / fltDenominator M τ := by
  unfold fracSymplecticFormRat ratVecAction flt fltDenominator at *
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  rw [Matrix.det_fin_two]
  push_cast
  field_simp
  ring
def nQPInt (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ :=
  (nQP r M).num
theorem nQPInt_cast_of_mem {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) :
    ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ) : ℚ) =
      nQP r (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨n, hn⟩ := hM 1
  rw [Fin.sum_univ_two] at hn
  have : nQP r M = ((-n : ℤ) : ℚ) := by
    rw [nQP]
    push_cast
    norm_num at hn
    linarith
  rw [nQPInt, this, Rat.num_intCast]
lemma nQPInt_neg (r : Fin 2 → ℚ) (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    nQPInt (-r) M = -nQPInt r M := by
  rw [nQPInt, nQPInt, nQP_neg, Rat.neg_num]
def IsIntegralIndex (r : Fin 2 → ℚ) : Prop := ∀ i, ∃ m : ℤ, r i = (m : ℚ)
theorem fracSymplecticFormRat_of_isIntegralIndex {K : Type*} [DivisionRing K]
    {r : Fin 2 → ℚ} (hr : IsIntegralIndex r) (τ : K) :
    fracSymplecticFormRat r τ = ((r 1).num : K) * τ - ((r 0).num : K) := by
  obtain ⟨a, ha⟩ := hr 0
  obtain ⟨b, hb⟩ := hr 1
  simp [fracSymplecticFormRat, ha, hb]
theorem nQPInt_of_isIntegralIndex {r : Fin 2 → ℚ} (hr : IsIntegralIndex r)
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) :
    nQPInt r M = -(M 1 0) * (r 0).num + (1 - M 1 1) * (r 1).num := by
  obtain ⟨a, ha⟩ := hr 0
  obtain ⟨b, hb⟩ := hr 1
  have haNum : (r 0).num = a := by rw [ha]; simp
  have hbNum : (r 1).num = b := by rw [hb]; simp
  have hq : nQP r M = (((-(M 1 0) * a + (1 - M 1 1) * b : ℤ)) : ℚ) := by
    simp only [nQP, ha, hb]
    push_cast
    ring
  change (nQP r M).num = _
  rw [hq, Rat.num_intCast, haNum, hbNum]
theorem exists_natCast_mul_eq_intCast (r : Fin 2 → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ t : ℤ, (N : ℚ) * r i = (t : ℚ) := by
  have key : ∀ (q : ℚ) (m : ℕ), ∃ t : ℤ, ((q.den * m : ℕ) : ℚ) * q = (t : ℚ) :=
    fun q m => ⟨m * q.num, by
      push_cast
      rw [mul_comm (q.den : ℚ) (m : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(r 0).den * (r 1).den, by positivity, fun i => ?_⟩
  fin_cases i
  · exact key (r 0) (r 1).den
  · rw [Nat.mul_comm]
    exact key (r 1) (r 0).den
theorem isIntegralIndex_of_coords {r : Fin 2 → ℚ} (h0 : ∃ m : ℤ, r 0 = (m : ℚ))
    (h1 : ∃ m : ℤ, r 1 = (m : ℚ)) : IsIntegralIndex r := by
  intro i
  fin_cases i
  exacts [h0, h1]
theorem not_isIntegralIndex_div (d : ℕ) (hd : 0 < d) (p q : ℤ)
    (hne : ¬((d : ℤ) ∣ p ∧ (d : ℤ) ∣ q)) : ¬ IsIntegralIndex ![(p : ℚ) / d, (q : ℚ) / d] := by
  have hdQ : ((d : ℚ)) ≠ 0 := by positivity
  intro h
  obtain ⟨m₀, hm₀⟩ := h 0
  obtain ⟨m₁, hm₁⟩ := h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm₀ hm₁
  rw [div_eq_iff hdQ] at hm₀ hm₁
  exact hne ⟨⟨m₀, by exact_mod_cast hm₀.trans (mul_comm _ _)⟩,
    ⟨m₁, by exact_mod_cast hm₁.trans (mul_comm _ _)⟩⟩
theorem exists_fracSymplecticFormRat_div_fltDenominator {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) {τ : ℝ}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    ∃ c : ℤ, fracSymplecticFormRat r τ /
          fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        fracSymplecticFormRat r τ -
          (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℝ) * τ + (c : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := hM 0
  rw [Fin.sum_univ_two] at hn₀
  norm_num at hn₀
  refine ⟨-n₀, ?_⟩
  have hn₀R : ((M 0 0 : ℝ) - 1) * (r 0 : ℝ) + (M 0 1 : ℝ) * (r 1 : ℝ) = (n₀ : ℝ) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) hn₀
  have hnR : (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℝ) =
      -(M 1 0 : ℝ) * (r 0 : ℝ) + (1 - (M 1 1 : ℝ)) * (r 1 : ℝ) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (nQPInt_cast_of_mem hM)
    simpa [nQP] using h
  have hdetR : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = 1 := by
    have h : (M : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := M.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hden' : ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) ≠ 0 := hden
  have hfixeq : (M 0 0 : ℝ) * τ + (M 0 1 : ℝ) = τ * ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) := by
    have h : ((M 0 0 : ℝ) * τ + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) = τ := hfix
    rwa [div_eq_iff hden'] at h
  have hJval : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) := rfl
  rw [div_eq_iff hden, hnR, hJval, fracSymplecticFormRat]
  push_cast
  linear_combination
    ((M 1 0 : ℝ) * (r 0 : ℝ) + (M 1 1 : ℝ) * (r 1 : ℝ)) * hfixeq -
      ((r 1 : ℝ) * τ - (r 0 : ℝ)) * hdetR - ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) * hn₀R
theorem nQPInt_add_intVec {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (s : Fin 2 → ℤ) :
    nQPInt (r + fun i => (s i : ℚ)) (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) +
        (-(M 1 0) * s 0 + (1 - M 1 1) * s 1) := by
  have hnq : nQP (r + fun i => (s i : ℚ)) (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      nQP r (M : (Matrix (Fin 2) (Fin 2) ℤ)) +
        ((-(M 1 0) * s 0 + (1 - M 1 1) * s 1 : ℤ) : ℚ) := by
    simp only [nQP, Pi.add_apply]
    push_cast
    ring
  have hcast : ((nQPInt (r + fun i => (s i : ℚ)) M : ℤ) : ℚ) =
      ((nQPInt r M + (-(M 1 0) * s 0 + (1 - M 1 1) * s 1) : ℤ) : ℚ) := by
    rw [nQPInt_cast_of_mem (add_intVec_mem_gammaSubgroup hM s), hnq, ← nQPInt_cast_of_mem hM]
    push_cast
    ring
  exact_mod_cast hcast
lemma div_fltDenominator_add_nQPInt_mul {r : Fin 2 → ℚ} {M : SL(2, ℤ)} {τ : ℝ}
    (hM : M ∈ gammaSubgroup r)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hJ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    ∃ m : ℤ,
      fracSymplecticFormRat r τ /
            fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℝ) * τ =
        fracSymplecticFormRat r τ + (m : ℝ) := by
  obtain ⟨m, hm⟩ := exists_fracSymplecticFormRat_div_fltDenominator hM hJ hfix
  exact ⟨m, by linarith⟩
@[simp] lemma ratVecAction_one (r : Fin 2 → ℚ) :
    ratVecAction (1 : (Matrix (Fin 2) (Fin 2) ℤ)) r = r := by
  ext i
  simp only [ratVecAction, Matrix.map_one, Int.cast_zero, Int.cast_one, Matrix.one_mulVec]
lemma ratVecAction_mul (M N : (Matrix (Fin 2) (Fin 2) ℤ)) (r : Fin 2 → ℚ) :
    ratVecAction (M * N) r = ratVecAction M (ratVecAction N r) := by
  have hmap : (M * N).map (Int.cast : ℤ → ℚ) =
      M.map (Int.cast : ℤ → ℚ) * N.map (Int.cast : ℤ → ℚ) := by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom ℚ)
  simp only [ratVecAction, hmap, Matrix.mulVec_mulVec]
@[simp] lemma ratVecAction_ratVecAction_inv (M : SL(2, ℤ)) (r : Fin 2 → ℚ) :
    ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r) = r := by
  rw [← ratVecAction_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, ratVecAction_one]
@[simp] lemma ratVecAction_inv_ratVecAction (M : SL(2, ℤ)) (r : Fin 2 → ℚ) :
    ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r) = r := by
  rw [← ratVecAction_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, ratVecAction_one]
lemma ratVecAction_sub (M : (Matrix (Fin 2) (Fin 2) ℤ)) (v w : Fin 2 → ℚ) :
    ratVecAction M (v - w) = ratVecAction M v - ratVecAction M w := by
  simp only [ratVecAction, Matrix.mulVec_sub]
lemma ratVecAction_neg (M : (Matrix (Fin 2) (Fin 2) ℤ)) (r : Fin 2 → ℚ) :
    ratVecAction M (-r) = -ratVecAction M r := by
  simp only [ratVecAction, Matrix.mulVec_neg]
lemma isIntegralIndex_neg_iff (r : Fin 2 → ℚ) : IsIntegralIndex (-r) ↔ IsIntegralIndex r := by
  have key : ∀ s : Fin 2 → ℚ, IsIntegralIndex s → IsIntegralIndex (-s) := by
    intro s hs i
    obtain ⟨m, hm⟩ := hs i
    exact ⟨-m, by simp [hm]⟩
  exact ⟨fun h => by simpa using key _ h, key r⟩
lemma isIntegralIndex_add {r s : Fin 2 → ℚ} (hr : IsIntegralIndex r) (hs : IsIntegralIndex s) :
    IsIntegralIndex (r + s) := by
  intro i
  obtain ⟨m, hm⟩ := hr i
  obtain ⟨n, hn⟩ := hs i
  exact ⟨m + n, by simp [hm, hn]⟩
lemma isIntegralIndex_sub {r s : Fin 2 → ℚ} (hr : IsIntegralIndex r) (hs : IsIntegralIndex s) :
    IsIntegralIndex (r - s) := by
  rw [sub_eq_add_neg]
  exact isIntegralIndex_add hr ((isIntegralIndex_neg_iff s).mpr hs)
theorem isIntegralIndex_iff_of_isIntegralIndex_sub {r r' : Fin 2 → ℚ}
    (h : IsIntegralIndex (r' - r)) : IsIntegralIndex r' ↔ IsIntegralIndex r := by
  constructor
  · intro hr'
    have heq : r = r' - (r' - r) := by abel
    rw [heq]
    exact isIntegralIndex_sub hr' h
  · intro hr
    have heq : r' = (r' - r) + r := by abel
    rw [heq]
    exact isIntegralIndex_add h hr
lemma mem_gammaSubgroup_of_isIntegralIndex_sub {r r' : Fin 2 → ℚ} (h : IsIntegralIndex (r' - r))
    {M : SL(2, ℤ)} (hM : M ∈ gammaSubgroup r) : M ∈ gammaSubgroup r' := by
  let s : Fin 2 → ℤ := fun i => Classical.choose (h i)
  have hs (i : Fin 2) : (r' - r) i = (s i : ℚ) := Classical.choose_spec (h i)
  have hr' : r' = r + fun i => (s i : ℚ) := by
    funext i
    have hi := hs i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  rw [hr']
  exact add_intVec_mem_gammaSubgroup hM s
lemma gammaSubgroup_eq_of_isIntegralIndex_sub {r r' : Fin 2 → ℚ}
    (h : IsIntegralIndex (r' - r)) : gammaSubgroup r' = gammaSubgroup r := by
  have h' : IsIntegralIndex (r - r') := by
    have := (isIntegralIndex_neg_iff (r' - r)).mpr h
    rwa [neg_sub] at this
  ext M
  exact ⟨mem_gammaSubgroup_of_isIntegralIndex_sub h',
    mem_gammaSubgroup_of_isIntegralIndex_sub h⟩
lemma mem_gammaSubgroup_of_integral {r : Fin 2 → ℚ} (hr : IsIntegralIndex r)
    (M : SL(2, ℤ)) : M ∈ gammaSubgroup r := by
  rw [gammaSubgroup_eq_of_isIntegralIndex_sub (r := 0) (by simpa using hr)]
  exact fun _ => ⟨0, by simp⟩
lemma isIntegralIndex_ratVecAction {r : Fin 2 → ℚ} (M : (Matrix (Fin 2) (Fin 2) ℤ))
    (h : IsIntegralIndex r) : IsIntegralIndex (ratVecAction M r) := by
  obtain ⟨m₀, hm₀⟩ := h 0
  obtain ⟨m₁, hm₁⟩ := h 1
  refine isIntegralIndex_of_coords ⟨M 0 0 * m₀ + M 0 1 * m₁, ?_⟩ ⟨M 1 0 * m₀ + M 1 1 * m₁, ?_⟩ <;>
    simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      hm₀, hm₁] <;>
    push_cast <;> ring
lemma isIntegralIndex_ratVecAction_iff {r : Fin 2 → ℚ} (M : SL(2, ℤ)) :
    IsIntegralIndex (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r) ↔ IsIntegralIndex r := by
  refine ⟨fun h => ?_, isIntegralIndex_ratVecAction _⟩
  have hback := isIntegralIndex_ratVecAction ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) h
  rwa [← ratVecAction_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, ratVecAction_one] at hback
theorem isIntegralIndex_ratVecAction_iff_of_det {M : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hM : M.det = 1 ∨ M.det = -1) (r : Fin 2 → ℚ) :
    IsIntegralIndex (ratVecAction M r) ↔ IsIntegralIndex r := by
  refine ⟨?_, isIntegralIndex_ratVecAction M⟩
  intro h
  have hback := isIntegralIndex_ratVecAction M.adjugate h
  rw [← ratVecAction_mul, Matrix.adjugate_mul] at hback
  rcases hM with hdet | hdet
  · rw [hdet, one_smul, ratVecAction_one] at hback
    exact hback
  · rw [hdet, neg_one_smul] at hback
    change IsIntegralIndex (ratVecAction (-(1 : (Matrix (Fin 2) (Fin 2) ℤ))) r) at hback
    have hneg : ratVecAction (-(1 : (Matrix (Fin 2) (Fin 2) ℤ))) r = -r := by
      ext i
      fin_cases i <;>
        simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hneg] at hback
    exact (isIntegralIndex_neg_iff r).mp hback
lemma mem_gammaSubgroup_of_isIntegralIndex {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : IsIntegralIndex (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) r - r)) :
    M ∈ gammaSubgroup r := by
  intro i
  obtain ⟨n, hn⟩ := hM i
  refine ⟨n, ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases i <;>
    simp only [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Pi.sub_apply] at hn ⊢ <;>
    norm_num at hn ⊢ <;>
    linarith
theorem mem_gammaSubgroup_ratVecAction_of_mul_eq {r : Fin 2 → ℚ} {A A' : SL(2, ℤ)}
    {R : (Matrix (Fin 2) (Fin 2) ℤ)} (hA : A ∈ gammaSubgroup r)
    (hconj : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * R = R * (A : (Matrix (Fin 2) (Fin 2) ℤ))) :
    A' ∈ gammaSubgroup (ratVecAction R r) := by
  apply mem_gammaSubgroup_of_isIntegralIndex
  have hint : IsIntegralIndex
      (ratVecAction (A : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) :=
    ratVecAction_sub_intVec_of_mem_gammaSubgroup hA
  have himage := isIntegralIndex_ratVecAction R hint
  have heq : ratVecAction (A' : (Matrix (Fin 2) (Fin 2) ℤ)) (ratVecAction R r) -
      ratVecAction R r = ratVecAction R
        (ratVecAction (A : (Matrix (Fin 2) (Fin 2) ℤ)) r - r) := by
    rw [ratVecAction_sub, ← ratVecAction_mul, ← ratVecAction_mul, hconj]
  rwa [heq]
lemma isIntegralIndex_ratVecAction_sub_iff {M : (Matrix (Fin 2) (Fin 2) ℤ)} {r s : Fin 2 → ℚ} :
    IsIntegralIndex (ratVecAction M s - r) ↔
      ∀ i, ∃ t : ℤ, (∑ j, (M i j : ℚ) * s j) - r i = (t : ℚ) := by
  simp only [IsIntegralIndex, ratVecAction, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.sub_apply]
lemma exists_eq_one_add_smul_of_mem_Gamma {N : ℕ} {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma N) :
    ∃ A₁ : (Matrix (Fin 2) (Fin 2) ℤ),
      (A : (Matrix (Fin 2) (Fin 2) ℤ)) = 1 + (N : ℤ) • A₁ := by
  have hdvd : ∀ i j, (N : ℤ) ∣ ((A : (Matrix (Fin 2) (Fin 2) ℤ)) i j -
      (1 : (Matrix (Fin 2) (Fin 2) ℤ)) i j) := by
    have h := CongruenceSubgroup.Gamma_mem.mp hA
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases i <;> fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  refine ⟨Matrix.of fun i j =>
    ((A : (Matrix (Fin 2) (Fin 2) ℤ)) i j - (1 : (Matrix (Fin 2) (Fin 2) ℤ)) i j) / (N : ℤ), ?_⟩
  ext i j
  have := Int.mul_ediv_cancel' (hdvd i j)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  omega
theorem exists_pow_mem_Gamma (M : ℕ) [NeZero M] (A : SL(2, ℤ)) :
    ∃ n : ℕ, 0 < n ∧ A ^ n ∈ CongruenceSubgroup.Gamma M := by
  classical
  set φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod M)) with hφ
  refine ⟨orderOf (φ A), orderOf_pos _, ?_⟩
  rw [CongruenceSubgroup.Gamma_mem', ← hφ, map_pow, pow_orderOf_eq_one]
lemma mem_gammaSubgroup_of_mem_Gamma {M : ℕ} {C : SL(2, ℤ)}
    (hC : C ∈ CongruenceSubgroup.Gamma M) {s : Fin 2 → ℚ}
    (hs : ∀ i, ∃ t : ℤ, (M : ℚ) * s i = (t : ℚ)) :
    C ∈ gammaSubgroup s := by
  obtain ⟨C₁, hC₁⟩ := exists_eq_one_add_smul_of_mem_Gamma hC
  obtain ⟨t₀, ht₀⟩ := hs 0
  obtain ⟨t₁, ht₁⟩ := hs 1
  intro i
  refine ⟨C₁ i 0 * t₀ + C₁ i 1 * t₁, ?_⟩
  have hentry : ∀ j, ((C : (Matrix (Fin 2) (Fin 2) ℤ)) i j : ℚ) -
      (if i = j then 1 else 0) = (M : ℚ) * (C₁ i j : ℚ) := by
    intro j
    have := congrArg (fun N : (Matrix (Fin 2) (Fin 2) ℤ) => N i j) hC₁
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at this
    rw [this]
    push_cast
    split <;> ring
  rw [Fin.sum_univ_two, hentry 0, hentry 1]
  push_cast
  rw [show (M : ℚ) * (C₁ i 0 : ℚ) * s 0 = (C₁ i 0 : ℚ) * ((M : ℚ) * s 0) by ring,
    show (M : ℚ) * (C₁ i 1 : ℚ) * s 1 = (C₁ i 1 : ℚ) * ((M : ℚ) * s 1) by ring, ht₀, ht₁]
lemma mul_mem_gammaSubgroup {r : Fin 2 → ℚ} {M N : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (hN : N ∈ gammaSubgroup r) : M * N ∈ gammaSubgroup r :=
  (gammaSubgroup r).mul_mem hM hN
lemma pow_mem_gammaSubgroup {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (k : ℕ) : M ^ k ∈ gammaSubgroup r :=
  (gammaSubgroup r).pow_mem hM k
theorem fracSymplecticFormRat_ratVecAction_of_flt_eq_self {M : SL(2, ℤ)} {τ : ℝ}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (u : Fin 2 → ℚ) :
    fracSymplecticFormRat (ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) u) τ =
      fracSymplecticFormRat u τ / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have h := fracSymplecticFormRat_ratVecAction
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) u τ hden
  simpa only [hfix, M.2, Int.cast_one, one_mul] using h
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def RespectsPhaseSpaceResiduesAwayFromZero {A : Type*} (d : ℕ)
    (f : IntPhaseSpace → A) : Prop :=
  ∀ p p', intPhaseSpaceMod d p' = intPhaseSpaceMod d p →
    intPhaseSpaceMod d p ≠ 0 → f p' = f p
lemma transversalDisplacementSum_sq {d : ℕ} [NeZero d]
    (w : IntPhaseSpace → ℂ)
    (hw : RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p))
    (I : PhaseSpaceTransversal d) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        w (I.repr q) • integerDisplacement d (I.repr q)) ^ 2 =
      ∑ p : PhaseSpaceMod d,
        (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else
          displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
            w (I.repr p - I.repr q) * w (I.repr q)) •
          integerDisplacement d (I.repr p) := by
  classical
  let f : PhaseSpaceMod d → (Matrix (Fin d) (Fin d) ℂ) := fun q =>
    if q = 0 then 0 else w (I.repr q) • integerDisplacement d (I.repr q)
  change (∑ q, f q) ^ 2 = _
  rw [pow_two, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  rw [Finset.sum_comm]
  have hreindex (q : PhaseSpaceMod d) :
      (∑ r : PhaseSpaceMod d, f r * f q) =
        ∑ p : PhaseSpaceMod d, f (p - q) * f q := by
    let e := Equiv.addRight q
    have h := Equiv.sum_comp e (fun p : PhaseSpaceMod d => f (p - q) * f q)
    simpa [e, add_comm, add_left_comm, add_assoc] using h
  simp_rw [hreindex]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = 0
  · simp [f, hq]
  by_cases hpq : q = p
  · simp [f, hpq]
  have hpq0 : p - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  rw [ite_eq_right (not_or_intro hq hpq)]
  dsimp only [f]
  rw [ite_eq_right hq, ite_eq_right hpq0]
  have hmod : intPhaseSpaceMod d (I.repr p - I.repr q) = p - q := by
    funext i
    have hp := congrFun (I.residue_repr p) i
    have hq' := congrFun (I.residue_repr q) i
    simpa [intPhaseSpaceMod] using congrArg₂ (· - ·) hp hq'
  have hrep : w (I.repr (p - q)) • integerDisplacement d (I.repr (p - q)) =
      w (I.repr p - I.repr q) • integerDisplacement d (I.repr p - I.repr q) := by
    apply hw
    · rw [I.residue_repr, hmod]
    · rw [hmod]
      exact hpq0
  rw [hrep, Matrix.smul_mul, Matrix.mul_smul, integerDisplacement_mul, smul_smul]
  have hsymp : intSymplecticForm (I.repr p - I.repr q) (I.repr q) =
      intSymplecticForm (I.repr p) (I.repr q) := by
    simp [intSymplecticForm]
    ring
  rw [hsymp]
  ext i j
  simp [mul_assoc, mul_left_comm, mul_comm]
theorem sum_transversal_eq_of_respectsResidues {A : Type*} [AddCommMonoid A]
    {d : ℕ} [NeZero d] (f : IntPhaseSpace → A)
    (hf : RespectsPhaseSpaceResiduesAwayFromZero d f)
    (I J : PhaseSpaceTransversal d) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else f (I.repr q)) =
      ∑ q : PhaseSpaceMod d, if q = 0 then 0 else f (J.repr q) := by
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q = 0
  · simp [hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    apply hf (J.repr q) (I.repr q)
    · rw [I.residue_repr, J.residue_repr]
    · rwa [J.residue_repr]
theorem respectsResidues_of_sum_transversal_eq {A : Type*} [AddCancelCommMonoid A]
    {d : ℕ} [NeZero d] (f : IntPhaseSpace → A)
    (h : ∀ I J : PhaseSpaceTransversal d,
      (∑ q : PhaseSpaceMod d, if q = 0 then 0 else f (I.repr q)) =
        ∑ q : PhaseSpaceMod d, if q = 0 then 0 else f (J.repr q)) :
    RespectsPhaseSpaceResiduesAwayFromZero d f := by
  classical
  intro p p' hmod hp
  let I (x : IntPhaseSpace) (hx : intPhaseSpaceMod d x = intPhaseSpaceMod d p) :
      PhaseSpaceTransversal d := {
    repr := fun q => if q = intPhaseSpaceMod d p then x else
      (canonicalPhaseSpaceTransversal d).repr q
    residue_repr := by
      intro q
      split_ifs with hq
      · exact hx.trans hq.symm
      · exact (canonicalPhaseSpaceTransversal d).residue_repr q }
  have hh := h (I p' hmod) (I p rfl)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (intPhaseSpaceMod d p)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (intPhaseSpaceMod d p))] at hh
  have he : (∑ q ∈ Finset.univ.erase (intPhaseSpaceMod d p),
      if q = 0 then 0 else f ((I p' hmod).repr q)) =
      ∑ q ∈ Finset.univ.erase (intPhaseSpaceMod d p),
      if q = 0 then 0 else f ((I p rfl).repr q) := by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [I, ite_eq_right (Finset.mem_erase.mp hq).1]
  rw [he] at hh
  simpa [I, hp] using add_left_cancel hh
theorem sum_transversal_mulVec_eq_of_respectsResidues {A : Type*} [AddCommMonoid A]
    {d : ℕ} [NeZero d] (f : IntPhaseSpace → A)
    (hf : RespectsPhaseSpaceResiduesAwayFromZero d f)
    (G : (Matrix (Fin 2) (Fin 2) ℤ)) (hG : IsCoprime G.det (dbar d : ℤ))
    (I : PhaseSpaceTransversal d) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else f (Matrix.mulVec G (I.repr q))) =
      ∑ q : PhaseSpaceMod d, if q = 0 then 0 else f (I.repr q) := by
  classical
  let e := phaseSpaceModMulVecEquiv G (isCoprime_of_isCoprime_dbar hG)
  have key : ∀ q : PhaseSpaceMod d,
      (if q = 0 then 0 else f (Matrix.mulVec G (I.repr q))) =
        (if e q = 0 then 0 else f (I.repr (e q))) := by
    intro q
    by_cases hq : q = 0
    · rw [ite_eq_left hq, ite_eq_left ((phaseSpaceModMulVecEquiv_eq_zero_iff _ _).mpr hq)]
    · have hq' : e q ≠ 0 := fun h => hq ((phaseSpaceModMulVecEquiv_eq_zero_iff _ _).mp h)
      rw [ite_eq_right hq, ite_eq_right hq']
      refine hf (I.repr (e q)) (Matrix.mulVec G (I.repr q)) ?_ ?_
      · rw [intPhaseSpaceMod_mulVec_eq_mulVecEquiv G _, I.residue_repr,
          I.residue_repr]
      · rw [I.residue_repr]; exact hq'
  rw [Finset.sum_congr rfl fun q _ => key q]
  exact Equiv.sum_comp e (fun q => if q = 0 then 0 else f (I.repr q))
theorem isHermitian_transversal_sum_of_conj_symm {d : ℕ} [NeZero d]
    (w : IntPhaseSpace → ℂ)
    (hw : RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p))
    (hconj : ∀ p : IntPhaseSpace, intPhaseSpaceMod d p ≠ 0 →
      w (-p) = starRingEnd ℂ (w p))
    (I : PhaseSpaceTransversal d) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
      w (I.repr q) • integerDisplacement d (I.repr q)).IsHermitian := by
  have hneg : ∀ p : IntPhaseSpace,
      Matrix.mulVec (-1 : (Matrix (Fin 2) (Fin 2) ℤ)) p = -p := by
    intro p
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  have step : ∀ q : PhaseSpaceMod d,
      (if q = 0 then (0 : (Matrix (Fin d) (Fin d) ℂ))
        else w (I.repr q) • integerDisplacement d (I.repr q)).conjTranspose =
      (if q = 0 then (0 : (Matrix (Fin d) (Fin d) ℂ))
        else w (Matrix.mulVec (-1 : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q)) •
          integerDisplacement d (Matrix.mulVec (-1 : (Matrix (Fin 2) (Fin 2) ℤ)) (I.repr q))) := by
    intro q
    by_cases hq : q = 0
    · simp [hq]
    · rw [ite_eq_right hq, ite_eq_right hq, Matrix.conjTranspose_smul,
        conjTranspose_integerDisplacement, hneg,
        hconj (I.repr q) (by rw [I.residue_repr]; exact hq)]
      rfl
  change (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
      w (I.repr q) • integerDisplacement d (I.repr q)).conjTranspose = _
  rw [Matrix.conjTranspose_sum, Finset.sum_congr rfl fun q _ => step q]
  exact sum_transversal_mulVec_eq_of_respectsResidues _ hw
    (-1 : (Matrix (Fin 2) (Fin 2) ℤ))
    (by simpa [Matrix.det_fin_two] using
      (isCoprime_one_left : IsCoprime (1 : ℤ) (dbar d : ℤ))) I
theorem sum_ite_eq_zero_zero_one (d : ℕ) [NeZero d] :
    (∑ q : PhaseSpaceMod d, if q = 0 then (0 : ℂ) else 1) = (d : ℂ) ^ 2 - 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne' Finset.univ 0, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ]
  have hcard : Fintype.card (PhaseSpaceMod d) = d ^ 2 := by simp [PhaseSpaceMod]
  rw [hcard, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne d)))]
  push_cast
  ring
theorem transversalDisplacementSum_sq_eq_of_reciprocal {d : ℕ} [NeZero d]
    (w : IntPhaseSpace → ℂ)
    (hw : RespectsPhaseSpaceResiduesAwayFromZero d (fun p => w p • integerDisplacement d p))
    (I : PhaseSpaceTransversal d) (hI0 : I.repr 0 = 0) (C : ℂ)
    (hrecip : ∀ p, intPhaseSpaceMod d p ≠ 0 → w p * w (-p) = 1)
    (hconv : ∀ p : PhaseSpaceMod d, p ≠ 0 →
      (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else
        displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
          w (I.repr p - I.repr q) * w (I.repr q)) = C * w (I.repr p)) :
    (∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        w (I.repr q) • integerDisplacement d (I.repr q)) ^ 2 =
      ((d : ℂ) ^ 2 - 1) • (1 : (Matrix (Fin d) (Fin d) ℂ)) +
        C • ∑ q : PhaseSpaceMod d, if q = 0 then 0 else
          w (I.repr q) • integerDisplacement d (I.repr q) := by
  have hcoeff (p : PhaseSpaceMod d) :
      (∑ q : PhaseSpaceMod d, if q = 0 ∨ q = p then 0 else
        displacementPhase d ^ intSymplecticForm (I.repr p) (I.repr q) *
          w (I.repr p - I.repr q) * w (I.repr q)) =
        if p = 0 then (d : ℂ) ^ 2 - 1 else C * w (I.repr p) := by
    split_ifs with hp
    · subst p
      rw [← sum_ite_eq_zero_zero_one d]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [or_self]
      split_ifs with hq
      · rfl
      · rw [hI0, zero_sub]
        simp only [intSymplecticForm, Pi.zero_apply, zero_mul, sub_self, zpow_zero, one_mul]
        rw [mul_comm, hrecip _ (by rwa [I.residue_repr])]
    · exact hconv p hp
  have hone : ((d : ℂ) ^ 2 - 1) • (1 : (Matrix (Fin d) (Fin d) ℂ)) =
      ∑ p : PhaseSpaceMod d, if p = 0 then
        ((d : ℂ) ^ 2 - 1) • integerDisplacement d (I.repr p) else 0 := by
    rw [Finset.sum_ite_eq' Finset.univ 0, ite_eq_left (Finset.mem_univ _), hI0,
      integerDisplacement_zero]
  rw [transversalDisplacementSum_sq w hw I, hone, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcoeff]
  split_ifs <;> simp [mul_smul]
theorem smul_one_add_smul_sq_eq_self {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} {a b u v : ℂ} (hS : S ^ 2 = u • (1 : Matrix n n ℂ) + v • S)
    (h₁ : a ^ 2 + b ^ 2 * u = a) (h₂ : 2 * a * b + b ^ 2 * v = b) :
    (a • (1 : Matrix n n ℂ) + b • S) ^ 2 = a • (1 : Matrix n n ℂ) + b • S := by
  rw [pow_two] at hS ⊢
  calc
    (a • (1 : Matrix n n ℂ) + b • S) * (a • 1 + b • S) =
        (a ^ 2 + b ^ 2 * u) • (1 : Matrix n n ℂ) + (2 * a * b + b ^ 2 * v) • S := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, hS, smul_add]
      module
    _ = _ := by rw [h₁, h₂]
theorem trace_transversal_sum_mul_conjTranspose {d : ℕ} [NeZero d]
    (w : IntPhaseSpace → ℂ)
    (hw : RespectsPhaseSpaceResiduesAwayFromZero d
      (fun p => w p • integerDisplacement d p))
    (I : PhaseSpaceTransversal d) (p : Fin d × Fin d) (hp : p ≠ 0) :
    ((∑ q : PhaseSpaceMod d, if q = 0 then 0 else
        w (I.repr q) • integerDisplacement d (I.repr q)) *
      (displacementOperator d p).conjTranspose).trace = (d : ℂ) * w (finPhaseSpaceToInt p) := by
  classical
  set P : IntPhaseSpace := finPhaseSpaceToInt p with hP
  set c : PhaseSpaceMod d := intPhaseSpaceMod d P with hc
  have hPfin : intPhaseSpaceToFin d P = p := intPhaseSpaceToFin_finPhaseSpaceToInt d p
  have hcne : c ≠ 0 := by
    intro h
    exact hp (by rw [← hPfin, intPhaseSpaceToFin_eq_zero_iff]; exact h)
  rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single c]
  · rw [ite_eq_right hcne]
    have hrep : w (I.repr c) • integerDisplacement d (I.repr c)
        = w P • integerDisplacement d P :=
      hw P (I.repr c) (by rw [I.residue_repr]) hcne
    rw [hrep, hP, integerDisplacement_finPhaseSpaceToInt, Matrix.smul_mul, Matrix.trace_smul,
      displacementOperator_mul_conjTranspose, Matrix.trace_one]
    simp [mul_comm]
  · intro q _ hq
    by_cases hq0 : q = 0
    · simp [hq0]
    rw [ite_eq_right hq0]
    have hne : intPhaseSpaceToFin d (I.repr q) ≠ p := by
      intro h
      apply hq
      have := intPhaseSpaceMod_eq_of_intPhaseSpaceToFin_eq h
      rwa [I.residue_repr, ← hP, ← hc] at this
    rw [integerDisplacement, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_mul_comm, displacementOperator_HS_orthogonal,
      ite_eq_right (Ne.symm hne)]
    simp
  · intro h
    exact absurd (Finset.mem_univ c) h
end SIC
end
end
