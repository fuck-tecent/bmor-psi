import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Characters
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5BoxTiling
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Smooth

/-!
# 4D Sector Siegel-Walfisz Reduction — Part 1: Coordinates and Smooth Annulus Evaluation

Defines `GrossenSiegelWalfiszProp` and establishes the smooth-weighted annulus evaluation
`ssw_smooth_annulus_bound`:
1. Normalizes `(heckeV, heckeTh1, heckeTh2)` to `[0, 1)^3` and aligns `hecke_grossen_eq_fourier`
   with twisted 1D Fourier exponentials.
2. Proves the pointwise fixed-character Fourier truncation error `ssw_approxChar_err`.
3. Evaluates any smooth 3D product weight `ssw_weight` over the coprime residue class
   `q | (x - r)` in the annulus `cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊` directly from
   `GrossenSiegelWalfiszProp`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ## Section 1: Grossencharakter Siegel-Walfisz Interface -/

open scoped Classical in
/-- Uniform Siegel-Walfisz bound for associate-invariant Hecke Grossencharaktere
`hecke_grossen q chi m k1 k2` summed over `cPrimaryBall ⌊Y⌋₊`. -/
def GrossenSiegelWalfiszProp : Prop :=
  ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, 10 ^ 6 ≤ X0 ∧
    ∀ (X : ℝ), X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ B →
        ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
          (|(m : ℝ)| ≤ (Real.log X) ^ B) →
          (|(k1 : ℝ)| ≤ (Real.log X) ^ B) →
          (|(k2 : ℝ)| ≤ (Real.log X) ^ B) →
          ∀ (Y : ℝ), 1 ≤ Y → Y ≤ X →
            ‖(∑ x ∈ cPrimaryBall ⌊Y⌋₊,
                (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then (Y : ℂ) else 0)‖ ≤
              C * X / (Real.log X) ^ A

/-! ## Section 2: Normalized Torus Coordinates and Grossencharakter Alignment -/

/-- Normalized logarithmic ratio coordinate `u_v(x) = heckeV x / (2 log phi) ∈ [0, 1)`. -/
noncomputable def ssw_uV (x : Cyc5) : ℝ :=
  heckeV x / (2 * Real.log phi)

/-- Normalized first angular coordinate `u_1(x) = heckeTh1 x / (2 pi / 10) ∈ [0, 1)`. -/
noncomputable def ssw_u1 (x : Cyc5) : ℝ :=
  heckeTh1 x / (2 * Real.pi / 10)

/-- Normalized second angular coordinate `u_2(x) = heckeTh2 x / (2 pi) ∈ [0, 1)`. -/
noncomputable def ssw_u2 (x : Cyc5) : ℝ :=
  heckeTh2 x / (2 * Real.pi)

/-- Real phase twist in the `u_v` coordinate for `(chi, k2)`. -/
noncomputable def ssw_alphaV {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : ℝ :=
  hecke_alpha χ k2

/-- Real phase twist in the `u_1` coordinate for `(chi, k2)`. -/
noncomputable def ssw_alpha1 {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) : ℝ :=
  (hecke_c χ k2 : ℝ) / 10

lemma ssw_two_log_phi_pos : 0 < 2 * Real.log phi := by
  have h := Real.log_pos phi_gt_one
  linarith

lemma ssw_two_pi_div_ten_pos : 0 < 2 * Real.pi / 10 := by
  have h := Real.pi_pos
  linarith

lemma ssw_two_pi_pos : 0 < 2 * Real.pi := by
  have h := Real.pi_pos
  linarith

lemma ssw_uV_bounds {x : Cyc5} (hx : IsPrimary x) : 0 ≤ ssw_uV x ∧ ssw_uV x < 1 := by
  have h := heckeV_bounds_of_isPrimary hx
  unfold ssw_uV
  exact ⟨div_nonneg h.1 ssw_two_log_phi_pos.le, (div_lt_one ssw_two_log_phi_pos).mpr h.2⟩

lemma ssw_u1_bounds {x : Cyc5} (hx : IsPrimary x) : 0 ≤ ssw_u1 x ∧ ssw_u1 x < 1 := by
  unfold ssw_u1 heckeTh1
  exact ⟨div_nonneg (arg2Pi_nonneg _) ssw_two_pi_div_ten_pos.le,
    (div_lt_one ssw_two_pi_div_ten_pos).mpr hx.2.2.2⟩

lemma ssw_u2_bounds {x : Cyc5} : 0 ≤ ssw_u2 x ∧ ssw_u2 x < 1 := by
  unfold ssw_u2 heckeTh2
  exact ⟨div_nonneg (arg2Pi_nonneg _) ssw_two_pi_pos.le,
    (div_lt_one ssw_two_pi_pos).mpr (arg2Pi_lt_two_pi _)⟩

lemma ssw_abs_alphaV_le_one {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) :
    |ssw_alphaV χ k2| ≤ 1 := by
  unfold ssw_alphaV
  rw [abs_of_nonneg (hecke_alpha_nonneg χ k2)]
  exact (hecke_alpha_lt_one χ k2).le

lemma ssw_abs_alpha1_le_one {q : ℕ} (χ : hecke_Char q) (k2 : ℤ) :
    |ssw_alpha1 χ k2| ≤ 1 := by
  unfold ssw_alpha1
  have h0 : (0 : ℝ) ≤ (hecke_c χ k2 : ℝ) := by exact_mod_cast hecke_c_nonneg χ k2
  have h9 : (hecke_c χ k2 : ℝ) ≤ 9 := by exact_mod_cast hecke_c_le_nine χ k2
  rw [abs_of_nonneg (div_nonneg h0 (by norm_num))]
  linarith

lemma ssw_alphaV_principal_zero (q : ℕ) : ssw_alphaV (1 : hecke_Char q) 0 = 0 :=
  hecke_alpha_principal_zero q

lemma ssw_alpha1_principal_zero (q : ℕ) : ssw_alpha1 (1 : hecke_Char q) 0 = 0 := by
  unfold ssw_alpha1
  rw [hecke_c_principal_zero q]
  simp

/-- Express `hecke_grossen q chi m k1 k2 x` in normalized `[0, 1)^3` Fourier coordinates. -/
lemma ssw_grossen_eq_fourier (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ)
    {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen q χ m k1 k2 x =
      hecke_charEval χ x *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + ssw_alphaV χ k2) * (ssw_uV x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + ssw_alpha1 χ k2) * (ssw_u1 x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ)) := by
  rw [hecke_grossen_eq_fourier q χ m k1 k2 hx]
  rw [mul_assoc (hecke_charEval χ x), mul_assoc (hecke_charEval χ x),
    mul_assoc (hecke_charEval χ x), ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  have hlog_ne : (Real.log phi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos phi_gt_one).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hv_eq : heckeV x = hecke_logRatio x := rfl
  have h1_eq : heckeTh1 x = hecke_arg1 x := rfl
  have h2_eq : heckeTh2 x = hecke_arg2 x := rfl
  unfold ssw_uV ssw_u1 ssw_u2 ssw_alphaV ssw_alpha1
  rw [hv_eq, h1_eq, h2_eq]
  push_cast
  field_simp [hlog_ne, hpi_ne]
  ring

/-! ## Section 3: Smooth 3D Product Weight and Fixed-Character Fourier Approximation -/

/-- Smooth 3D product weight on `Cyc5` in normalized coordinates `(u_v, u_1, u_2)`. -/
noncomputable def ssw_weight (cv dv c1 d1 c2 d2 δ : ℝ) (x : Cyc5) : ℝ :=
  sm_bump cv dv δ (ssw_uV x) * sm_bump c1 d1 δ (ssw_u1 x) * sm_bump c2 d2 δ (ssw_u2 x)

/-- Finite twisted Fourier approximation to `hecke_charEval chi x * ssw_weight ... x` as a linear
combination of `hecke_grossen q chi m k1 k2 x` over `(k2, k1, m) ∈ [-K, K]^3`. -/
noncomputable def ssw_approxChar (q : ℕ) (χ : hecke_Char q)
    (cv dv c1 d1 c2 d2 δ : ℝ) (K : ℕ) (x : Cyc5) : ℂ :=
  ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
    sm_fourierCoeff c2 d2 δ 0 k2 *
    ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
      sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
          hecke_grossen q χ m k1 k2 x

lemma ssw_weight_nonneg {cv dv c1 d1 c2 d2 δ : ℝ} (hδ : 0 < δ)
    (hv : cv ≤ dv) (h1 : c1 ≤ d1) (h2 : c2 ≤ d2) (x : Cyc5) :
    0 ≤ ssw_weight cv dv c1 d1 c2 d2 δ x := by
  unfold ssw_weight
  exact mul_nonneg (mul_nonneg (sm_bump_nonneg hv hδ _) (sm_bump_nonneg h1 hδ _))
    (sm_bump_nonneg h2 hδ _)

lemma ssw_weight_le_one {cv dv c1 d1 c2 d2 δ : ℝ} (hδ : 0 < δ)
    (h1 : c1 ≤ d1) (h2 : c2 ≤ d2) (x : Cyc5) :
    ssw_weight cv dv c1 d1 c2 d2 δ x ≤ 1 := by
  unfold ssw_weight
  have h1n : 0 ≤ sm_bump c1 d1 δ (ssw_u1 x) := sm_bump_nonneg h1 hδ _
  have h2n : 0 ≤ sm_bump c2 d2 δ (ssw_u2 x) := sm_bump_nonneg h2 hδ _
  have hv1 : sm_bump cv dv δ (ssw_uV x) ≤ 1 := sm_bump_le_one _ _ _ _
  have h11 : sm_bump c1 d1 δ (ssw_u1 x) ≤ 1 := sm_bump_le_one _ _ _ _
  have h21 : sm_bump c2 d2 δ (ssw_u2 x) ≤ 1 := sm_bump_le_one _ _ _ _
  calc sm_bump cv dv δ (ssw_uV x) * sm_bump c1 d1 δ (ssw_u1 x) * sm_bump c2 d2 δ (ssw_u2 x)
      ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hv1 h11 h1n zero_le_one) h21 h2n (by norm_num)
    _ = 1 := by ring

/-- Factor `ssw_approxChar` into `hecke_charEval chi x` times a sum over `k2` of 1D Fourier sums. -/
lemma ssw_approxChar_eq_factor (q : ℕ) (χ : hecke_Char q)
    (cv dv c1 d1 c2 d2 δ : ℝ) (K : ℕ) {x : Cyc5} (hx : x ≠ 0) :
    ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x =
      hecke_charEval χ x *
        ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          (sm_fourierCoeff c2 d2 δ 0 k2 *
            Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
          ((∑ m ∈ Finset.Icc (-(K : ℤ)) K,
              sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
                Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + ssw_alphaV χ k2) *
                  (ssw_uV x : ℂ))) *
           (∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
              sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
                Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + ssw_alpha1 χ k2) *
                  (ssw_u1 x : ℂ)))) := by
  unfold ssw_approxChar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  set Sv : ℂ := ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
    sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + ssw_alphaV χ k2) * (ssw_uV x : ℂ))
  have hinner : ∀ k1 : ℤ,
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m * hecke_grossen q χ m k1 k2 x =
      (hecke_charEval χ x *
        Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + ssw_alpha1 χ k2) * (ssw_u1 x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) * Sv := by
    intro k1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ssw_grossen_eq_fourier q χ m k1 k2 hx]
    ring
  simp_rw [hinner]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k1 _ => by ring

/-- Pointwise Fourier truncation bound for `hecke_charEval chi x * ssw_weight ... x`. -/
lemma ssw_approxChar_err {q : ℕ} [NeZero q] (χ : hecke_Char q)
    {cv dv c1 d1 c2 d2 δ : ℝ} (hδ : 0 < δ)
    (hv : cv ≤ dv) (hvl : 0 ≤ cv - δ) (hvr : dv + δ ≤ 1)
    (h1 : c1 ≤ d1) (h1l : 0 ≤ c1 - δ) (h1r : d1 + δ ≤ 1)
    (h2 : c2 ≤ d2) (h2l : 0 ≤ c2 - δ) (h2r : d2 + δ ≤ 1)
    (K : ℕ) (hK : 32 ≤ δ ^ 2 * ((K : ℝ) + 1))
    {x : Cyc5} (hx : IsPrimary x) :
    ‖hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) -
      ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x‖ ≤
      1064 / (δ ^ 3 * ((K : ℝ) + 1)) := by
  have huv := ssw_uV_bounds hx
  have hu1 := ssw_u1_bounds hx
  have hu2 := ssw_u2_bounds (x := x)
  have hδ1 : δ ≤ 1 := by linarith
  rw [ssw_approxChar_eq_factor q χ cv dv c1 d1 c2 d2 δ K hx.1]
  set Bv : ℂ := (sm_bump cv dv δ (ssw_uV x) : ℂ)
  set B1 : ℂ := (sm_bump c1 d1 δ (ssw_u1 x) : ℂ)
  set B2 : ℂ := (sm_bump c2 d2 δ (ssw_u2 x) : ℂ)
  set S2 : ℂ := ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
    sm_fourierCoeff c2 d2 δ 0 k2 *
      Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))
  set F : ℤ → ℂ := fun k2 =>
    (∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + ssw_alphaV χ k2) * (ssw_uV x : ℂ))) *
    (∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
      sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
        Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + ssw_alpha1 χ k2) * (ssw_u1 x : ℂ)))
  have hBw : (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) = Bv * B1 * B2 := by
    unfold ssw_weight; push_cast; rfl
  have hsplit : hecke_charEval χ x * (Bv * B1 * B2) -
      hecke_charEval χ x * ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
        (sm_fourierCoeff c2 d2 δ 0 k2 *
          Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) * F k2 =
      hecke_charEval χ x *
        (Bv * B1 * (B2 - S2) +
          ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
            (sm_fourierCoeff c2 d2 δ 0 k2 *
              Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
            (Bv * B1 - F k2)) := by
    have hsum_sub : ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          (sm_fourierCoeff c2 d2 δ 0 k2 *
            Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
          (Bv * B1 - F k2) =
        S2 * (Bv * B1) - ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          (sm_fourierCoeff c2 d2 δ 0 k2 *
            Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) * F k2 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum_sub]; ring
  rw [hBw, hsplit, norm_mul]
  have hchi : ‖hecke_charEval χ x‖ ≤ 1 := hecke_norm_charEval_le_one χ x
  have hBv : ‖Bv‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sm_bump_nonneg hv hδ _)]
    exact sm_bump_le_one _ _ _ _
  have hB1 : ‖B1‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sm_bump_nonneg h1 hδ _)]
    exact sm_bump_le_one _ _ _ _
  have hB2_err : ‖B2 - S2‖ ≤ 8 / (δ ^ 2 * ((K : ℝ) + 1)) := by
    have h := sm_twisted_fourier_trunc_bound h2 hδ h2l h2r 0 K hu2.1 hu2.2.le
    simpa [B2, S2] using h
  have hF_err : ∀ k2 : ℤ, ‖Bv * B1 - F k2‖ ≤ 96 / (δ ^ 2 * ((K : ℝ) + 1)) := by
    intro k2
    set Sv : ℂ := ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + ssw_alphaV χ k2) * (ssw_uV x : ℂ))
    set S1 : ℂ := ∑ k1 ∈ Finset.Icc (-(K : ℤ)) K,
      sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
        Complex.exp (2 * Real.pi * Complex.I * ((k1 : ℂ) + ssw_alpha1 χ k2) * (ssw_u1 x : ℂ))
    have hEv : ‖Bv - Sv‖ ≤ 32 / (δ ^ 2 * ((K : ℝ) + 1)) := by
      have h := sm_twisted_fourier_trunc_bound hv hδ hvl hvr (ssw_alphaV χ k2) K huv.1 huv.2.le
      have ha : (1 + |ssw_alphaV χ k2|) ^ 2 ≤ 4 := by
        have := ssw_abs_alphaV_le_one χ k2
        nlinarith [abs_nonneg (ssw_alphaV χ k2)]
      calc ‖Bv - Sv‖ ≤ 8 * (1 + |ssw_alphaV χ k2|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := h
        _ ≤ 8 * 4 / (δ ^ 2 * ((K : ℝ) + 1)) := by gcongr
        _ = 32 / (δ ^ 2 * ((K : ℝ) + 1)) := by ring
    have hE1 : ‖B1 - S1‖ ≤ 32 / (δ ^ 2 * ((K : ℝ) + 1)) := by
      have h := sm_twisted_fourier_trunc_bound h1 hδ h1l h1r (ssw_alpha1 χ k2) K hu1.1 hu1.2.le
      have ha : (1 + |ssw_alpha1 χ k2|) ^ 2 ≤ 4 := by
        have := ssw_abs_alpha1_le_one χ k2
        nlinarith [abs_nonneg (ssw_alpha1 χ k2)]
      calc ‖B1 - S1‖ ≤ 8 * (1 + |ssw_alpha1 χ k2|) ^ 2 / (δ ^ 2 * ((K : ℝ) + 1)) := h
        _ ≤ 8 * 4 / (δ ^ 2 * ((K : ℝ) + 1)) := by gcongr
        _ = 32 / (δ ^ 2 * ((K : ℝ) + 1)) := by ring
    have h32_le1 : 32 / (δ ^ 2 * ((K : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr hK
    have hSv : ‖Sv‖ ≤ 2 := by
      have h := norm_sub_le Bv (Bv - Sv)
      rw [sub_sub_cancel] at h
      linarith
    have htele : Bv * B1 - Sv * S1 = (Bv - Sv) * B1 + Sv * (B1 - S1) := by ring
    change ‖Bv * B1 - Sv * S1‖ ≤ _
    rw [htele]
    calc ‖(Bv - Sv) * B1 + Sv * (B1 - S1)‖
        ≤ ‖(Bv - Sv) * B1‖ + ‖Sv * (B1 - S1)‖ := norm_add_le _ _
      _ = ‖Bv - Sv‖ * ‖B1‖ + ‖Sv‖ * ‖B1 - S1‖ := by simp only [norm_mul]
      _ ≤ (32 / (δ ^ 2 * ((K : ℝ) + 1))) * 1 + 2 * (32 / (δ ^ 2 * ((K : ℝ) + 1))) := by gcongr
      _ = 96 / (δ ^ 2 * ((K : ℝ) + 1)) := by ring
  have hsum_err : ‖∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
        (sm_fourierCoeff c2 d2 δ 0 k2 *
          Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
        (Bv * B1 - F k2)‖ ≤
      1056 / (δ ^ 3 * ((K : ℝ) + 1)) := by
    calc ‖∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          (sm_fourierCoeff c2 d2 δ 0 k2 *
            Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
          (Bv * B1 - F k2)‖
        ≤ ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          ‖(sm_fourierCoeff c2 d2 δ 0 k2 *
            Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
           (Bv * B1 - F k2)‖ := norm_sum_le _ _
      _ ≤ ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
          ‖sm_fourierCoeff c2 d2 δ 0 k2‖ * (96 / (δ ^ 2 * ((K : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k2 _ => ?_
          rw [norm_mul, norm_mul]
          have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))‖ = 1 := by
            have heq : 2 * (Real.pi : ℂ) * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ) =
                2 * Real.pi * Complex.I * (((k2 : ℝ) * ssw_u2 x : ℝ) : ℂ) := by push_cast; ring
            rw [heq]; exact sm_norm_exp_two_pi_I _
          rw [hexp, mul_one]
          exact mul_le_mul_of_nonneg_left (hF_err k2) (norm_nonneg _)
      _ = (∑ k2 ∈ Finset.Icc (-(K : ℤ)) K, ‖sm_fourierCoeff c2 d2 δ 0 k2‖) *
            (96 / (δ ^ 2 * ((K : ℝ) + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (11 / δ) * (96 / (δ ^ 2 * ((K : ℝ) + 1))) := by
          have hl1 := sm_fourierCoeff_l1_bound h2 hδ h2l h2r 0 K
          simp only [abs_zero, add_zero, one_pow, mul_one] at hl1
          exact mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = 1056 / (δ ^ 3 * ((K : ℝ) + 1)) := by field_simp; ring
  have hfirst : ‖Bv * B1 * (B2 - S2)‖ ≤ 8 / (δ ^ 3 * ((K : ℝ) + 1)) := by
    rw [norm_mul, norm_mul]
    have h12 : ‖Bv‖ * ‖B1‖ ≤ 1 := by nlinarith [norm_nonneg Bv, norm_nonneg B1]
    have hδle : δ ^ 3 * ((K : ℝ) + 1) ≤ δ ^ 2 * ((K : ℝ) + 1) := by
      have : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ‖Bv‖ * ‖B1‖ * ‖B2 - S2‖
        ≤ 1 * (8 / (δ ^ 2 * ((K : ℝ) + 1))) :=
          mul_le_mul h12 hB2_err (norm_nonneg _) zero_le_one
      _ = 8 / (δ ^ 2 * ((K : ℝ) + 1)) := one_mul _
      _ ≤ 8 / (δ ^ 3 * ((K : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hδle
  calc ‖hecke_charEval χ x‖ *
        ‖Bv * B1 * (B2 - S2) +
          ∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
            (sm_fourierCoeff c2 d2 δ 0 k2 *
              Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
            (Bv * B1 - F k2)‖
      ≤ 1 * (‖Bv * B1 * (B2 - S2)‖ +
          ‖∑ k2 ∈ Finset.Icc (-(K : ℤ)) K,
            (sm_fourierCoeff c2 d2 δ 0 k2 *
              Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) * (ssw_u2 x : ℂ))) *
            (Bv * B1 - F k2)‖) :=
        mul_le_mul hchi (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 8 / (δ ^ 3 * ((K : ℝ) + 1)) + 1056 / (δ ^ 3 * ((K : ℝ) + 1)) := by linarith
    _ = 1064 / (δ ^ 3 * ((K : ℝ) + 1)) := by ring

/-! ## Section 4: Smooth Weighted Annulus Sum Bound from `GrossenSiegelWalfiszProp` -/

/-- The primary annulus `cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊` coincides with primary elements
having `N1 < cyc5Norm x ≤ N2`. -/
lemma ssw_mem_annulus {N1 N2 : ℝ} (hN1 : 0 ≤ N1) (hN12 : N1 ≤ N2) {x : Cyc5} :
    x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊ ↔
      IsPrimary x ∧ N1 < (cyc5Norm x : ℝ) ∧ (cyc5Norm x : ℝ) ≤ N2 := by
  have hN2 : 0 ≤ N2 := le_trans hN1 hN12
  simp only [Finset.mem_sdiff, mem_cPrimaryBall, Nat.le_floor_iff hN1, Nat.le_floor_iff hN2]
  constructor
  · rintro ⟨⟨hp, h2⟩, hnot⟩
    refine ⟨hp, ?_, h2⟩
    by_contra hle
    exact hnot ⟨hp, not_lt.mp hle⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨hp, h2⟩, fun h => not_le.mpr h1 h.2⟩

lemma ssw_ball_subset_ball {N1 N2 : ℝ} (hN12 : N1 ≤ N2) :
    cPrimaryBall ⌊N1⌋₊ ⊆ cPrimaryBall ⌊N2⌋₊ := by
  intro x hx
  rw [mem_cPrimaryBall] at hx ⊢
  exact ⟨hx.1, hx.2.trans (Nat.floor_mono hN12)⟩

lemma ssw_cLambda_le_log {X : ℝ} {M : ℕ} (hM : (M : ℝ) ≤ X)
    {x : Cyc5} (hx : x ∈ cPrimaryBall M) :
    cLambda x ≤ Real.log X := by
  have hmem := mem_cPrimaryBall.mp hx
  have hpos : (0 : ℝ) < (cyc5Norm x : ℝ) := by exact_mod_cast cyc5Norm_pos hmem.1.1
  have hle : (cyc5Norm x : ℝ) ≤ X := le_trans (by exact_mod_cast hmem.2) hM
  exact (cLambda_le_log_cyc5Norm x).trans (Real.log_le_log hpos hle)

open scoped Classical in
/-- Step 4a: Truncation error between the filtered smooth annulus sum and its Fourier-truncated
character expansion. -/
lemma ssw_smooth_annulus_trunc {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    {r : Cyc5} (hr : IsCoprime r (q : Cyc5))
    {X N1 N2 cv dv c1 d1 c2 d2 δ C_ball : ℝ}
    (hX : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hδ : 0 < δ)
    (hv : cv ≤ dv) (hvl : 0 ≤ cv - δ) (hvr : dv + δ ≤ 1)
    (h1 : c1 ≤ d1) (h1l : 0 ≤ c1 - δ) (h1r : d1 + δ ≤ 1)
    (h2 : c2 ≤ d2) (h2l : 0 ≤ c2 - δ) (h2r : d2 + δ ≤ 1)
    (K : ℕ) (hK : 32 ≤ δ ^ 2 * ((K : ℝ) + 1))
    (hball : ((cPrimaryBall ⌊N2⌋₊).card : ℝ) ≤ C_ball * X)
    (_hCball : 0 ≤ C_ball) :
    let Ann := cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊
    let S_tr : ℂ := ((cTotientNat q : ℝ) : ℂ)⁻¹ *
      ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
        ∑ x ∈ Ann, (cLambda x : ℂ) * ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x
    ‖((∑ x ∈ Ann.filter (fun x => (q : Cyc5) ∣ (x - r)),
        cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ) - S_tr‖ ≤
      1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) := by
  intro Ann S_tr
  set φq : ℝ := (cTotientNat q : ℝ)
  have hφq_pos : 0 < φq := by dsimp [φq]; exact_mod_cast hecke_cTotientNat_pos hq
  have hφq_ne : (φq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφq_pos.ne'
  have horth : ((∑ x ∈ Ann.filter (fun x => (q : Cyc5) ∣ (x - r)),
      cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ) =
      (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
        ∑ x ∈ Ann, (cLambda x : ℂ) * (hecke_charEval χ x *
          (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    have hpt : ∀ x : Cyc5,
        (if (q : Cyc5) ∣ (x - r) then ((cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ)
          else 0) =
        (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q,
          starRingEnd ℂ (hecke_charEval χ r) *
            ((cLambda x : ℂ) * (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ))) := by
      intro x
      have ho := hecke_char_orthogonality q hr x
      have hfactor : ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
            ((cLambda x : ℂ) * (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ))) =
          (∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) * hecke_charEval χ x) *
            ((cLambda x : ℂ) * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => by ring
      rw [hfactor, ho]
      split_ifs
      · change ((cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ) =
          (φq : ℂ)⁻¹ * ((φq : ℂ) * ((cLambda x : ℂ) * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ)))
        rw [← mul_assoc, inv_mul_cancel₀ hφq_ne, one_mul, Complex.ofReal_mul]
      · simp
    calc ∑ x ∈ Ann, (if (q : Cyc5) ∣ (x - r) then
            ((cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ) else 0)
        = ∑ x ∈ Ann, (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q,
            starRingEnd ℂ (hecke_charEval χ r) *
              ((cLambda x : ℂ) * (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ))) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = (φq : ℂ)⁻¹ * ∑ x ∈ Ann, ∑ χ : hecke_Char q,
            starRingEnd ℂ (hecke_charEval χ r) *
              ((cLambda x : ℂ) * (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ))) :=
          (Finset.mul_sum _ _ _).symm
      _ = (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q, ∑ x ∈ Ann,
            starRingEnd ℂ (hecke_charEval χ r) *
              ((cLambda x : ℂ) * (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ))) := by
          rw [Finset.sum_comm]
      _ = _ := by
          refine congrArg ((φq : ℂ)⁻¹ * ·) ?_
          refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
  rw [horth]
  have hsub : (φq : ℂ)⁻¹ * (∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
        ∑ x ∈ Ann, (cLambda x : ℂ) * (hecke_charEval χ x *
          (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ))) - S_tr =
      (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
        ∑ x ∈ Ann, (cLambda x : ℂ) *
          (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) -
            ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x) := by
    dsimp [S_tr, φq]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (((cTotientNat q : ℝ) : ℂ)⁻¹ * ·) ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (starRingEnd ℂ (hecke_charEval χ r) * ·) ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφq_pos]
  have hMle : ((⌊N2⌋₊ : ℕ) : ℝ) ≤ X := le_trans (Nat.floor_le (by linarith)) hN2
  have hcard : (Ann.card : ℝ) ≤ C_ball * X := by
    have hsub_card : Ann.card ≤ (cPrimaryBall ⌊N2⌋₊).card :=
      Finset.card_le_card Finset.sdiff_subset
    exact le_trans (by exact_mod_cast hsub_card) hball
  have hchi_bd : ∀ χ : hecke_Char q,
      ‖starRingEnd ℂ (hecke_charEval χ r) *
        ∑ x ∈ Ann, (cLambda x : ℂ) *
          (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) -
            ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x)‖ ≤
      1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) := by
    intro χ
    rw [norm_mul, Complex.norm_conj]
    have hcr : ‖hecke_charEval χ r‖ ≤ 1 := hecke_norm_charEval_le_one χ r
    have hsum_x : ‖∑ x ∈ Ann, (cLambda x : ℂ) *
          (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) -
            ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x)‖ ≤
        1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) := by
      calc ‖∑ x ∈ Ann, (cLambda x : ℂ) *
            (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) -
              ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x)‖
          ≤ ∑ x ∈ Ann, ‖(cLambda x : ℂ) *
            (hecke_charEval χ x * (ssw_weight cv dv c1 d1 c2 d2 δ x : ℂ) -
              ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x)‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ Ann, Real.log X * (1064 / (δ ^ 3 * ((K : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx_ball : x ∈ cPrimaryBall ⌊N2⌋₊ := (Finset.mem_sdiff.mp hx).1
            have hx_prim : IsPrimary x := (mem_cPrimaryBall.mp hx_ball).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cLambda_nonneg x)]
            exact mul_le_mul (ssw_cLambda_le_log hMle hx_ball)
              (ssw_approxChar_err χ hδ hv hvl hvr h1 h1l h1r h2 h2l h2r K hK hx_prim)
              (norm_nonneg _) (Real.log_nonneg hX)
        _ = (Ann.card : ℝ) * (Real.log X * (1064 / (δ ^ 3 * ((K : ℝ) + 1)))) := by
            simp [nsmul_eq_mul]
        _ ≤ (C_ball * X) * (Real.log X * (1064 / (δ ^ 3 * ((K : ℝ) + 1)))) := by
            have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) := by ring
    calc ‖hecke_charEval χ r‖ * ‖∑ x ∈ Ann, _‖
        ≤ 1 * (1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1))) :=
          mul_le_mul hcr hsum_x (norm_nonneg _) zero_le_one
      _ = 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) := one_mul _
  calc φq⁻¹ * ‖∑ χ : hecke_Char q, _‖
      ≤ φq⁻¹ * ∑ χ : hecke_Char q, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hφq_pos.le)
    _ ≤ φq⁻¹ * ∑ _χ : hecke_Char q, (1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hchi_bd χ)
          (inv_nonneg.mpr hφq_pos.le)
    _ = φq⁻¹ * (φq * (1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)))) := by
        simp only [Finset.sum_const, Finset.card_univ, hecke_card_char q, nsmul_eq_mul]; rfl
    _ = 1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hφq_pos.ne', one_mul]

open scoped Classical in
/-- Step 4b: Evaluation of the Fourier-truncated character sum `S_tr` against the smooth main term
via a uniform Grossencharakter error bound `E_gsw`. -/
lemma ssw_smooth_annulus_gsw {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    {r : Cyc5} (hr : IsCoprime r (q : Cyc5))
    {N1 N2 cv dv c1 d1 c2 d2 δ E_gsw : ℝ}
    (hδ : 0 < δ)
    (hv : cv ≤ dv) (hvl : 0 ≤ cv - δ) (hvr : dv + δ ≤ 1)
    (h1 : c1 ≤ d1) (h1l : 0 ≤ c1 - δ) (h1r : d1 + δ ≤ 1)
    (h2 : c2 ≤ d2) (h2l : 0 ≤ c2 - δ) (h2r : d2 + δ ≤ 1)
    (K : ℕ) (hE0 : 0 ≤ E_gsw)
    (hgsw : ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
      m ∈ Finset.Icc (-(K : ℤ)) K → k1 ∈ Finset.Icc (-(K : ℤ)) K → k2 ∈ Finset.Icc (-(K : ℤ)) K →
      ‖(∑ x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊,
          (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
        (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)‖ ≤ E_gsw) :
    let Ann := cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊
    let S_tr : ℂ := ((cTotientNat q : ℝ) : ℂ)⁻¹ *
      ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
        ∑ x ∈ Ann, (cLambda x : ℂ) * ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x
    ‖S_tr - (((dv - cv + δ) * (d1 - c1 + δ) * (d2 - c2 + δ) * (N2 - N1) /
        (cTotientNat q : ℝ) : ℝ) : ℂ)‖ ≤
      21296 * E_gsw / δ ^ 3 := by
  intro Ann S_tr
  set φq : ℝ := (cTotientNat q : ℝ)
  have hφq_pos : 0 < φq := by dsimp [φq]; exact_mod_cast hecke_cTotientNat_pos hq
  set S := Finset.Icc (-(K : ℤ)) K
  have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hStr_swap : S_tr = (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
      ∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
        ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
          ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
            ∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x := by
    dsimp [S_tr, φq, ssw_approxChar]
    refine congrArg (((cTotientNat q : ℝ) : ℂ)⁻¹ * ·) ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine congrArg (starRingEnd ℂ (hecke_charEval χ r) * ·) ?_
    have hswap1 : ∀ x : Cyc5, (cLambda x : ℂ) *
          (∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
            ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
              ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
                hecke_grossen q χ m k1 k2 x) =
        ∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              ((cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [mul_left_comm, Finset.mul_sum]
      refine congrArg (sm_fourierCoeff c2 d2 δ 0 k2 * ·) ?_
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [mul_left_comm, Finset.mul_sum]
      refine congrArg (sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 * ·) ?_
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl fun x _ => hswap1 x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (sm_fourierCoeff c2 d2 δ 0 k2 * ·) ?_
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 * ·) ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
  have hM_eq : (((dv - cv + δ) * (d1 - c1 + δ) * (d2 - c2 + δ) * (N2 - N1) / φq : ℝ) : ℂ) =
      (φq : ℂ)⁻¹ * ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
        ∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0) := by
    have hinner_eval : ∀ χ : hecke_Char q,
        (∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)) =
        if χ = 1 then
          sm_fourierCoeff c2 d2 δ 0 0 * sm_fourierCoeff c1 d1 δ 0 0 *
            sm_fourierCoeff cv dv δ 0 0 * ((N2 - N1 : ℝ) : ℂ)
        else 0 := by
      intro χ
      by_cases hχ : χ = 1
      · subst hχ
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (0 : ℤ)]
        · rw [Finset.sum_eq_single (0 : ℤ)]
          · rw [Finset.sum_eq_single (0 : ℤ)]
            · simp only [true_and, ↓reduceIte, ssw_alphaV_principal_zero,
                ssw_alpha1_principal_zero]
              ring
            · intro m _ hm; simp [hm]
            · intro h; exact absurd h0S h
          · intro k1 _ hk1; simp [hk1]
          · intro h; exact absurd h0S h
        · intro k2 _ hk2; simp [hk2]
        · intro h; exact absurd h0S h
      · simp only [hχ, ↓reduceIte]
        refine Finset.sum_eq_zero fun k2 _ => ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun k1 _ => ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun m _ => ?_
        simp
    simp_rw [hinner_eval]
    rw [Finset.sum_eq_single (1 : hecke_Char q)]
    · simp only [↓reduceIte]
      have hcr1 : hecke_charEval (1 : hecke_Char q) r = 1 := by
        rw [hecke_charEval_principal]; simp [hr]
      rw [hcr1, map_one, one_mul,
        sm_fourierCoeff_zero_eq h2 hδ (by linarith),
        sm_fourierCoeff_zero_eq h1 hδ (by linarith),
        sm_fourierCoeff_zero_eq hv hδ (by linarith)]
      push_cast; ring
    · intro χ _ hχ; simp [hχ]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ‖S_tr - (((dv - cv + δ) * (d1 - c1 + δ) * (d2 - c2 + δ) * (N2 - N1) / φq : ℝ) : ℂ)‖ ≤ _
  rw [hStr_swap, hM_eq, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφq_pos]
  have hchi_gsw : ∀ χ : hecke_Char q,
      ‖starRingEnd ℂ (hecke_charEval χ r) *
        (∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              ∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
       starRingEnd ℂ (hecke_charEval χ r) *
        (∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0))‖ ≤
      21296 * E_gsw / δ ^ 3 := by
    intro χ
    rw [← mul_sub, norm_mul, Complex.norm_conj]
    have hcr : ‖hecke_charEval χ r‖ ≤ 1 := hecke_norm_charEval_le_one χ r
    have hdiff_k2 :
        (∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              ∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
        (∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)) =
        ∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
          ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
            ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
              ((∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
                (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg (sm_fourierCoeff c2 d2 δ 0 k2 * ·) ?_
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg (sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 * ·) ?_
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hdiff_k2]
    have hm_bd : ∀ k2 ∈ S, ∀ k1 ∈ S,
        ‖∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
          ((∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
            (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0))‖ ≤
        (44 / δ) * E_gsw := by
      intro k2 hk2 k1 hk1
      have hl1 := sm_fourierCoeff_l1_bound hv hδ hvl hvr (ssw_alphaV χ k2) K
      have ha : (1 + |ssw_alphaV χ k2|) ^ 2 ≤ 4 := by
        nlinarith only [ssw_abs_alphaV_le_one χ k2, abs_nonneg (ssw_alphaV χ k2)]
      have hl1' : ∑ m ∈ S, ‖sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m‖ ≤ 44 / δ := by
        calc ∑ m ∈ S, ‖sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m‖
            ≤ 11 * (1 + |ssw_alphaV χ k2|) ^ 2 / δ := hl1
          _ ≤ 11 * 4 / δ := by gcongr
          _ = 44 / δ := by ring
      calc ‖∑ m ∈ S, _‖
          ≤ ∑ m ∈ S, ‖sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m * _‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ S, ‖sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m‖ * E_gsw := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hgsw χ m k1 k2 hm hk1 hk2) (norm_nonneg _)
        _ = (∑ m ∈ S, ‖sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m‖) * E_gsw :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (44 / δ) * E_gsw := mul_le_mul_of_nonneg_right hl1' hE0
    have hk1_bd : ∀ k2 ∈ S,
        ‖∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
          ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
            ((∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0))‖ ≤
        (44 / δ) * ((44 / δ) * E_gsw) := by
      intro k2 hk2
      have hl1 := sm_fourierCoeff_l1_bound h1 hδ h1l h1r (ssw_alpha1 χ k2) K
      have ha : (1 + |ssw_alpha1 χ k2|) ^ 2 ≤ 4 := by
        nlinarith only [ssw_abs_alpha1_le_one χ k2, abs_nonneg (ssw_alpha1 χ k2)]
      have hl1' : ∑ k1 ∈ S, ‖sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1‖ ≤ 44 / δ := by
        calc ∑ k1 ∈ S, ‖sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1‖
            ≤ 11 * (1 + |ssw_alpha1 χ k2|) ^ 2 / δ := hl1
          _ ≤ 11 * 4 / δ := by gcongr
          _ = 44 / δ := by ring
      calc ‖∑ k1 ∈ S, _‖
          ≤ ∑ k1 ∈ S, ‖sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 * _‖ := norm_sum_le _ _
        _ ≤ ∑ k1 ∈ S, ‖sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1‖ * ((44 / δ) * E_gsw) := by
            refine Finset.sum_le_sum fun k1 hk1 => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hm_bd k2 hk2 k1 hk1) (norm_nonneg _)
        _ = (∑ k1 ∈ S, ‖sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1‖) * ((44 / δ) * E_gsw) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (44 / δ) * ((44 / δ) * E_gsw) := mul_le_mul_of_nonneg_right hl1' (by positivity)
    have hl2 : ∑ k2 ∈ S, ‖sm_fourierCoeff c2 d2 δ 0 k2‖ ≤ 11 / δ := by
      have h := sm_fourierCoeff_l1_bound h2 hδ h2l h2r 0 K
      simpa using h
    have htri : ‖∑ k2 ∈ S, sm_fourierCoeff c2 d2 δ 0 k2 *
        ∑ k1 ∈ S, sm_fourierCoeff c1 d1 δ (ssw_alpha1 χ k2) k1 *
          ∑ m ∈ S, sm_fourierCoeff cv dv δ (ssw_alphaV χ k2) m *
            ((∑ x ∈ Ann, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0))‖ ≤
        21296 * E_gsw / δ ^ 3 := by
      calc ‖∑ k2 ∈ S, _‖
          ≤ ∑ k2 ∈ S, ‖sm_fourierCoeff c2 d2 δ 0 k2 * _‖ := norm_sum_le _ _
        _ ≤ ∑ k2 ∈ S, ‖sm_fourierCoeff c2 d2 δ 0 k2‖ * ((44 / δ) * ((44 / δ) * E_gsw)) := by
            refine Finset.sum_le_sum fun k2 hk2 => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hk1_bd k2 hk2) (norm_nonneg _)
        _ = (∑ k2 ∈ S, ‖sm_fourierCoeff c2 d2 δ 0 k2‖) * ((44 / δ) * ((44 / δ) * E_gsw)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (11 / δ) * ((44 / δ) * ((44 / δ) * E_gsw)) :=
            mul_le_mul_of_nonneg_right hl2 (by positivity)
        _ = 21296 * E_gsw / δ ^ 3 := by ring
    calc ‖hecke_charEval χ r‖ * ‖∑ k2 ∈ S, _‖
        ≤ 1 * (21296 * E_gsw / δ ^ 3) := mul_le_mul hcr htri (norm_nonneg _) zero_le_one
      _ = 21296 * E_gsw / δ ^ 3 := one_mul _
  calc φq⁻¹ * ‖∑ χ : hecke_Char q, _‖
      ≤ φq⁻¹ * ∑ χ : hecke_Char q, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hφq_pos.le)
    _ ≤ φq⁻¹ * ∑ _χ : hecke_Char q, (21296 * E_gsw / δ ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hchi_gsw χ)
          (inv_nonneg.mpr hφq_pos.le)
    _ = φq⁻¹ * (φq * (21296 * E_gsw / δ ^ 3)) := by
        simp only [Finset.sum_const, Finset.card_univ, hecke_card_char q, nsmul_eq_mul]; rfl
    _ = 21296 * E_gsw / δ ^ 3 := by
        rw [← mul_assoc, inv_mul_cancel₀ hφq_pos.ne', one_mul]

open scoped Classical in
/-- Core smooth-weight evaluation on an annulus `N1 < cyc5Norm x ≤ N2` in a coprime residue class
`q | (x - r)`, combining truncation and Grossencharakter Siegel-Walfisz bounds. -/
lemma ssw_smooth_annulus_bound {q : ℕ} [NeZero q] (hq : 1 ≤ q)
    {r : Cyc5} (hr : IsCoprime r (q : Cyc5))
    {X N1 N2 cv dv c1 d1 c2 d2 δ E_gsw C_ball : ℝ}
    (hX : 1 ≤ X) (hN1 : 1 ≤ N1) (hN12 : N1 ≤ N2) (hN2 : N2 ≤ X)
    (hδ : 0 < δ)
    (hv : cv ≤ dv) (hvl : 0 ≤ cv - δ) (hvr : dv + δ ≤ 1)
    (h1 : c1 ≤ d1) (h1l : 0 ≤ c1 - δ) (h1r : d1 + δ ≤ 1)
    (h2 : c2 ≤ d2) (h2l : 0 ≤ c2 - δ) (h2r : d2 + δ ≤ 1)
    (K : ℕ) (hK : 32 ≤ δ ^ 2 * ((K : ℝ) + 1))
    (hE0 : 0 ≤ E_gsw)
    (hball : ((cPrimaryBall ⌊N2⌋₊).card : ℝ) ≤ C_ball * X)
    (hCball : 0 ≤ C_ball)
    (hgsw : ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
      m ∈ Finset.Icc (-(K : ℤ)) K → k1 ∈ Finset.Icc (-(K : ℤ)) K → k2 ∈ Finset.Icc (-(K : ℤ)) K →
      ‖(∑ x ∈ cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊,
          (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
        (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then ((N2 - N1 : ℝ) : ℂ) else 0)‖ ≤ E_gsw) :
    |(∑ x ∈ (cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)),
        cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x) -
      (dv - cv + δ) * (d1 - c1 + δ) * (d2 - c2 + δ) * (N2 - N1) / (cTotientNat q : ℝ)| ≤
      1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) +
        21296 * E_gsw / δ ^ 3 := by
  have htr := ssw_smooth_annulus_trunc hq hr hX hN1 hN12 hN2 hδ
    hv hvl hvr h1 h1l h1r h2 h2l h2r K hK hball hCball
  have hg := ssw_smooth_annulus_gsw hq hr hδ
    hv hvl hvr h1 h1l h1r h2 h2l h2r K hE0 hgsw
  set Ann := cPrimaryBall ⌊N2⌋₊ \ cPrimaryBall ⌊N1⌋₊
  set S_tr : ℂ := ((cTotientNat q : ℝ) : ℂ)⁻¹ *
    ∑ χ : hecke_Char q, starRingEnd ℂ (hecke_charEval χ r) *
      ∑ x ∈ Ann, (cLambda x : ℂ) * ssw_approxChar q χ cv dv c1 d1 c2 d2 δ K x
  set M_val : ℝ := (dv - cv + δ) * (d1 - c1 + δ) * (d2 - c2 + δ) * (N2 - N1) / (cTotientNat q : ℝ)
  have hcomb : ‖((∑ x ∈ Ann.filter (fun x => (q : Cyc5) ∣ (x - r)),
        cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ) - (M_val : ℂ)‖ ≤
      1064 * C_ball * X * Real.log X / (δ ^ 3 * ((K : ℝ) + 1)) +
        21296 * E_gsw / δ ^ 3 := by
    have htri := norm_add_le
      (((∑ x ∈ Ann.filter (fun x => (q : Cyc5) ∣ (x - r)),
        cLambda x * ssw_weight cv dv c1 d1 c2 d2 δ x : ℝ) : ℂ) - S_tr)
      (S_tr - (M_val : ℂ))
    rw [sub_add_sub_cancel] at htri
    linarith
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcomb

end Cyc5Mitsui
