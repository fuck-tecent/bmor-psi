import Mathlib
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDZetaPow
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDHankelGamma
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDIterSmoothing
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff.SDSquareHankel

/-!
# Selberg-Delange Contour Shift and Keyhole Asymptotics

Shifting the vertical Mellin inversion line `Re s = 2` to `Re s = 1 - η` plus the square
Hankel keyhole around `s = 1` of half-side `r = 1 / log X`:
1. `contour_shift_keyhole`: exact contour shift identity for any holomorphic factor `H`
   and holomorphic kernel `K` with sufficient vertical decay `(1 + |t|)^{-(k + 2)}`.
2. `contour_main_asymptotic`: main Selberg-Delange asymptotic for the smoothed sum
   `(1 / (2 π)) • ∫ t, zetaPow ξ (2 + i t) * H (2 + i t) * iterKernel k X (δ X) (2 + i t)`.
3. `contour_diff_bound`: short-interval difference bound for the positive majorant
   `(1 / (2 π)) • ∫ t, zetaPow ‖ξ‖ (2 + i t) * H_pos (2 + i t) * (iterKernel k (X + Δ) h - iterKernel k (X - Δ) h)`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-- Cut integral along `s = 1 - u`, `u ∈ [r, η]` for the smooth prefactor `A(s)`. -/
def keyholeCut (A : ℂ → ℂ) (ξ : ℂ) (η r : ℝ) : ℂ :=
  (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
    ∫ u in r..η, Complex.exp (-ξ * (Real.log u : ℂ)) * A (((1 - u : ℝ) : ℂ))

/-- Counter-clockwise square box integral around `s = 1` of half-side `r`. -/
def keyholeBox (g : ℂ → ℂ) (r : ℝ) : ℂ :=
  (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
  Complex.I * (∫ y in (-r)..r, g (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
  (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + (r : ℂ) * Complex.I)) -
  Complex.I * (∫ y in (0 : ℝ)..r, g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y in (-r)..(0 : ℝ), g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I))

/-! ### Part 1: Vertical Growth Bound on `zetaPow` and General Contour Shift -/

/-- Uniform bound on `‖zetaPow ξ (σ + i t)‖` away from `s = 1` on `3/4 ≤ σ ≤ 2`. -/
lemma norm_zetaPow_away_one_le {C_z M : ℝ} (_hCz : 1 ≤ C_z) (hM : 1 ≤ M)
    (hlogZ : ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → ‖logRegZeta (⟨σ, t⟩ : ℂ)‖ ≤ C_z * Real.log (4 + 2 * |t|))
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ M) {σ t η : ℝ} (hσ1 : 3 / 4 ≤ σ) (hσ2 : σ ≤ 2)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hdist : η ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖) :
    ‖zetaPow ξ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.exp (M * Real.pi) * (1 / η) ^ M * (4 + 2 * |t|) ^ ((C_z + 1) * M) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_eta : (⟨σ, t⟩ : ℂ) = s := by
    apply Complex.ext <;> simp [s]
  have hZ : ‖logRegZeta s‖ ≤ C_z * Real.log (4 + 2 * |t|) := by
    rw [← hs_eta]; exact hlogZ σ t hσ1 hσ2
  have hnorm_le : ‖s - 1‖ ≤ 4 + 2 * |t| := by
    calc ‖s - 1‖ ≤ ‖(σ - 1 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := by
          rw [show s - 1 = (σ - 1 : ℂ) + (t : ℂ) * Complex.I by dsimp only [s]; ring]
          exact norm_add_le _ _
      _ = |σ - 1| + |t| := by
          rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      _ ≤ 4 + 2 * |t| := by
          have : |σ - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith [abs_nonneg t]
  have h4pos : 0 < 4 + 2 * |t| := by linarith [abs_nonneg t]
  have h4ge1 : 1 ≤ 4 + 2 * |t| := by linarith [abs_nonneg t]
  have hlog4_nn : 0 ≤ Real.log (4 + 2 * |t|) := Real.log_nonneg h4ge1
  have h1η_ge1 : 1 ≤ 1 / η := (one_le_div hη0).mpr (by linarith)
  have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg h1η_ge1
  have hlog_sub : ‖Complex.log (s - 1)‖ ≤ Real.log (1 / η) + Real.log (4 + 2 * |t|) + Real.pi := by
    have hre_abs : |Real.log ‖s - 1‖| ≤ Real.log (1 / η) + Real.log (4 + 2 * |t|) := by
      rw [abs_le]
      have hlo : Real.log η ≤ Real.log ‖s - 1‖ := Real.log_le_log hη0 hdist
      have hhi : Real.log ‖s - 1‖ ≤ Real.log (4 + 2 * |t|) := Real.log_le_log (hη0.trans_le hdist) hnorm_le
      have hneg : Real.log η = -Real.log (1 / η) := by rw [one_div, Real.log_inv, neg_neg]
      constructor <;> linarith
    calc ‖Complex.log (s - 1)‖ ≤ |Real.log ‖s - 1‖| + |Complex.arg (s - 1)| := by
          simpa [Complex.log_re, Complex.log_im] using Complex.norm_le_abs_re_add_abs_im (Complex.log (s - 1))
      _ ≤ Real.log (1 / η) + Real.log (4 + 2 * |t|) + Real.pi := by
          linarith [Complex.abs_arg_le_pi (s - 1)]
  unfold zetaPow
  rw [Complex.norm_exp]
  have hre : (ξ * (logRegZeta s - Complex.log (s - 1))).re ≤
      M * Real.pi + M * Real.log (1 / η) + ((C_z + 1) * M) * Real.log (4 + 2 * |t|) := by
    calc (ξ * (logRegZeta s - Complex.log (s - 1))).re
        ≤ ‖ξ * (logRegZeta s - Complex.log (s - 1))‖ := Complex.re_le_norm _
      _ = ‖ξ‖ * ‖logRegZeta s - Complex.log (s - 1)‖ := norm_mul _ _
      _ ≤ M * (‖logRegZeta s‖ + ‖Complex.log (s - 1)‖) :=
          mul_le_mul hξ (norm_sub_le _ _) (norm_nonneg _) (by linarith)
      _ ≤ M * (C_z * Real.log (4 + 2 * |t|) + (Real.log (1 / η) + Real.log (4 + 2 * |t|) + Real.pi)) :=
          mul_le_mul_of_nonneg_left (add_le_add hZ hlog_sub) (by linarith)
      _ = M * Real.pi + M * Real.log (1 / η) + ((C_z + 1) * M) * Real.log (4 + 2 * |t|) := by ring
  calc Real.exp (ξ * (logRegZeta s - Complex.log (s - 1))).re
      ≤ Real.exp (M * Real.pi + M * Real.log (1 / η) + ((C_z + 1) * M) * Real.log (4 + 2 * |t|)) :=
        Real.exp_le_exp.mpr hre
    _ = Real.exp (M * Real.pi) * Real.exp (M * Real.log (1 / η)) *
          Real.exp (((C_z + 1) * M) * Real.log (4 + 2 * |t|)) := by
        rw [Real.exp_add, Real.exp_add]
    _ = Real.exp (M * Real.pi) * (1 / η) ^ M * (4 + 2 * |t|) ^ ((C_z + 1) * M) := by
        rw [Real.rpow_def_of_pos (by positivity : 0 < 1 / η),
          Real.rpow_def_of_pos h4pos, mul_comm M (Real.log (1 / η)), mul_comm ((C_z + 1) * M)]

/-- Elementary rational decay bound: when `(C_z + 1) * M + 2 ≤ k + 2`,
`(4 + 2 * |t|) ^ ((C_z + 1) * M) / (1 + |t|) ^ (k + 2) ≤ 4 ^ ((C_z + 1) * M) * (1 + t ^ 2)⁻¹`. -/
lemma rpow_div_one_add_abs_le {A : ℝ} (hA : 0 ≤ A) {k : ℕ} (hk : A + 2 ≤ (k + 2 : ℝ)) (t : ℝ) :
    (4 + 2 * |t|) ^ A / (1 + |t|) ^ (k + 2) ≤ 4 ^ A * (1 + t ^ 2)⁻¹ := by
  have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h1t_pos : 0 < 1 + |t| := by linarith
  have h4le : 4 + 2 * |t| ≤ 4 * (1 + |t|) := by linarith [abs_nonneg t]
  have hnum : (4 + 2 * |t|) ^ A ≤ 4 ^ A * (1 + |t|) ^ A := by
    calc (4 + 2 * |t|) ^ A ≤ (4 * (1 + |t|)) ^ A := Real.rpow_le_rpow (by linarith [abs_nonneg t]) h4le hA
      _ = 4 ^ A * (1 + |t|) ^ A := Real.mul_rpow (by norm_num) h1t_pos.le
  have hden : (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ (k + 2) := by
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith [abs_nonneg t, sq_abs t]
    have hpow : (1 + |t|) ^ (A + 2) ≤ (1 + |t|) ^ ((k + 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1t (by push_cast; linarith)
    rw [Real.rpow_add h1t_pos] at hpow
    rw [Real.rpow_natCast] at hpow
    calc (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ A * (1 + |t|) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg h1t_pos.le _)
      _ ≤ (1 + |t|) ^ (k + 2) := hpow
  rw [← div_eq_mul_inv]
  calc (4 + 2 * |t|) ^ A / (1 + |t|) ^ (k + 2)
      ≤ (4 ^ A * (1 + |t|) ^ A) / (1 + |t|) ^ (k + 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (4 ^ A * (1 + |t|) ^ A) / ((1 + |t|) ^ A * (1 + t ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 4 ^ A / (1 + t ^ 2) := by
        have hp : (1 + |t|) ^ A ≠ 0 := (Real.rpow_pos_of_pos h1t_pos A).ne'
        field_simp [hp, show 1 + t ^ 2 ≠ 0 by positivity]

/-- General contour shift from `Re s = 2` to `Re s = 1 - η` plus the square Hankel keyhole
around `s = 1` of half-side `r`, together with the vertical-line error bound! -/
theorem contour_shift_keyhole
    {C_z M : ℝ} (hCz : 1 ≤ C_z) (hM : 1 ≤ M)
    (hlogZ : ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → ‖logRegZeta (⟨σ, t⟩ : ℂ)‖ ≤ C_z * Real.log (4 + 2 * |t|))
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ M)
    {σ₀ η r : ℝ} (hσ₀_lt : σ₀ < 1 - η) (hη0 : 0 < η) (hη14 : η ≤ 1 / 4)
    (hr0 : 0 < r) (hrη : r < η / 2)
    {H K : ℂ → ℂ} {B_H C_K : ℝ} {k : ℕ} (hBH : 0 ≤ B_H) (hCK : 0 ≤ C_K)
    (hk : (C_z + 1) * M + 2 ≤ (k + 2 : ℝ))
    (hH_diff : DifferentiableOn ℂ H {s : ℂ | σ₀ < s.re})
    (hH_bd : ∀ s : ℂ, 1 - η ≤ s.re → ‖H s‖ ≤ B_H)
    (hK_diff : DifferentiableOn ℂ K {s : ℂ | 0 < s.re})
    (hK_bd : ∀ σ t : ℝ, 1 - η ≤ σ → σ ≤ 2 →
      ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_K / (1 + |t|) ^ (k + 2)) :
    let g : ℂ → ℂ := fun s => zetaPow ξ s * H s * K s
    let A : ℂ → ℂ := fun s => Complex.exp (ξ * logRegZeta s) * H s * K s
    Integrable (fun t : ℝ => g (2 + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ => g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ∧
    (1 / (2 * Real.pi)) • (∫ t : ℝ, g (2 + (t : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (keyholeCut A ξ η r + keyholeBox g r) / (2 * (Real.pi : ℂ) * Complex.I) ∧
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.exp (M * Real.pi) * (1 / η) ^ M * 4 ^ ((C_z + 1) * M) * B_H * C_K := by
  intro g A
  set σ₁ : ℝ := max (1 / 2) σ₀
  have hσ₁_lt : σ₁ < 1 - η := max_lt (by linarith) hσ₀_lt
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  -- Holomorphy of `g` on `U = {σ₁ < s.re} ∩ {s - 1 ∈ slitPlane}` and `A` on `{σ₁ < s.re}`
  have hA_diff : DifferentiableOn ℂ A {s : ℂ | σ₁ < s.re} := by
    intro s hs
    have hs_half : 1 / 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs_σ₀ : σ₀ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hs_pos : 0 < s.re := by linarith
    have h1 : DifferentiableAt ℂ (fun z => Complex.exp (ξ * logRegZeta z)) s :=
      ((hasDerivAt_logRegZeta hs_half).differentiableAt.const_mul ξ).cexp
    have h2 : DifferentiableAt ℂ H s :=
      (hH_diff s hs_σ₀).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_σ₀)
    have h3 : DifferentiableAt ℂ K s :=
      (hK_diff s hs_pos).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_pos)
    exact ((h1.mul h2).mul h3).differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) := by
    intro s hs
    have h1 := (differentiableOn_zetaPow ξ) s ⟨lt_of_le_of_lt (le_max_left (1 / 2) σ₀) hs.1, hs.2⟩
    have h2 := hH_diff s (lt_of_le_of_lt (le_max_right (1 / 2) σ₀) hs.1)
    have h3 := hK_diff s (lt_trans hσ₁_pos hs.1)
    have h1' : DifferentiableWithinAt ℂ (zetaPow ξ) ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) s :=
      h1.mono fun z hz => ⟨lt_of_le_of_lt (le_max_left (1 / 2) σ₀) hz.1, hz.2⟩
    have h2' : DifferentiableWithinAt ℂ H ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) s :=
      h2.mono fun z hz => lt_of_le_of_lt (le_max_right (1 / 2) σ₀) hz.1
    have h3' : DifferentiableWithinAt ℂ K ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) s :=
      h3.mono fun z hz => lt_trans hσ₁_pos hz.1
    exact (h1'.mul h2').mul h3'
  -- Uniform vertical/cap pointwise bound for `‖g (σ + i t)‖` whenever `η ≤ ‖σ + i t - 1‖`
  let C_vert : ℝ := Real.exp (M * Real.pi) * (1 / η) ^ M * 4 ^ ((C_z + 1) * M) * B_H * C_K
  have hCvert_nn : 0 ≤ C_vert := by dsimp only [C_vert]; positivity
  have hg_bd : ∀ σ t : ℝ, 1 - η ≤ σ → σ ≤ 2 → η ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) - 1‖ →
      ‖g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_vert * (1 + t ^ 2)⁻¹ := by
    intro σ t hσ1 hσ2 hdist
    dsimp only [g, C_vert]
    rw [norm_mul, norm_mul]
    have hZ := norm_zetaPow_away_one_le hCz hM hlogZ hξ (by linarith) hσ2 hη0 hη14 hdist
    have hH := hH_bd ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
    have hK := hK_bd σ t hσ1 hσ2
    have hrat := rpow_div_one_add_abs_le (A := (C_z + 1) * M) (by positivity) hk t
    calc ‖zetaPow ξ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (Real.exp (M * Real.pi) * (1 / η) ^ M * (4 + 2 * |t|) ^ ((C_z + 1) * M)) *
            B_H * (C_K / (1 + |t|) ^ (k + 2)) := by
          refine mul_le_mul (mul_le_mul hZ hH (norm_nonneg _) (by positivity)) hK (norm_nonneg _) (by positivity)
      _ = Real.exp (M * Real.pi) * (1 / η) ^ M * B_H * C_K *
            ((4 + 2 * |t|) ^ ((C_z + 1) * M) / (1 + |t|) ^ (k + 2)) := by ring
      _ ≤ Real.exp (M * Real.pi) * (1 / η) ^ M * B_H * C_K *
            (4 ^ ((C_z + 1) * M) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = _ := by ring
  -- Integrability on `Re s = 2` and `Re s = 1 - η`
  have hint_2 : Integrable (fun t : ℝ => g (2 + (t : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun t : ℝ => g (2 + (t : ℂ) * Complex.I)) := by
      have hopen : IsOpen ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hmem : (2 : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
        ⟨by simp; linarith, Or.inl (by simp)⟩
      exact (hg_diff.continuousOn.continuousAt (hopen.mem_nhds hmem)).comp
        (f := fun y : ℝ => (2 : ℂ) + (y : ℂ) * Complex.I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    refine (integrable_inv_one_add_sq.const_mul C_vert).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    have hdist : η ≤ ‖((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
      have h1 := Complex.abs_re_le_norm (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
      have hre : (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1).re = 1 := by simp; norm_num
      rw [hre, abs_one] at h1; linarith
    simpa using hg_bd 2 t (by linarith) le_rfl hdist
  have hint_L : Integrable (fun t : ℝ => g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume := by
      have hopen : IsOpen ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))
      have hcont_ne : ContinuousOn (fun t : ℝ => g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ({(0 : ℝ)}ᶜ) := by
        intro t ht
        have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
        have hmem : ((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I ∈
            {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
          ⟨by simp; linarith, Or.inr (by simp [ht0])⟩
        exact ((hg_diff.continuousOn.continuousAt (hopen.mem_nhds hmem)).comp
          (f := fun y : ℝ => ((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
      have h1 : AEStronglyMeasurable (fun t : ℝ => g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))
          (volume.restrict ({(0 : ℝ)}ᶜ)) :=
        hcont_ne.aestronglyMeasurable (measurableSet_singleton (0 : ℝ)).compl
      have hae : (volume.restrict ({(0 : ℝ)}ᶜ) : Measure ℝ) = volume :=
        Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
      rwa [hae] at h1
    refine (integrable_inv_one_add_sq.const_mul C_vert).mono' hmeas ?_
    filter_upwards with t
    have hdist : η ≤ ‖((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
      have h1 := Complex.abs_re_le_norm (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
      have hre : (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1).re = -η := by simp
      rw [hre, abs_neg, abs_of_pos hη0] at h1; exact h1
    exact hg_bd (1 - η) t le_rfl (by linarith) hdist
  -- Vertical-line bound on `Re s = 1 - η`
  have hL_bd : ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C_vert := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t : ℝ, C_vert * (1 + t ^ 2)⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono hint_L.norm (integrable_inv_one_add_sq.const_mul C_vert) fun t => ?_
      have hdist : η ≤ ‖((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
        have h' := Complex.abs_re_le_norm (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1)
        have hre : (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I - 1).re = -η := by simp
        rw [hre, abs_neg, abs_of_pos hη0] at h'; exact h'
      exact hg_bd (1 - η) t le_rfl (by linarith) hdist
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at h1
    have hpi : 0 < Real.pi := Real.pi_pos
    calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (1 / (2 * Real.pi)) * (C_vert * Real.pi) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_vert / 2 := by field_simp [hpi.ne']
      _ ≤ C_vert := by linarith
  refine ⟨hint_2, hint_L, ?_, hL_bd⟩
  -- Step A: For any fixed `T ≥ 2`, let `δ_n = r / (n + 2) → 0⁺` in `five_rect_identity`!
  have hfixed_T : ∀ T : ℝ, 2 ≤ T →
      Complex.I * (∫ y in (-T)..T, g (2 + (y : ℂ) * Complex.I)) =
        Complex.I * (∫ y in (-T)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in (1 - η)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (1 - η)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
        keyholeCut A ξ η r + keyholeBox g r := by
    intro T hT2
    let δSeq : ℕ → ℝ := fun n => r / ((n : ℝ) + 2)
    have hδ_pos : ∀ n : ℕ, 0 < δSeq n := fun n => by dsimp only [δSeq]; positivity
    have hδ_lt : ∀ n : ℕ, δSeq n < r := fun n => by
      dsimp only [δSeq]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hδ_lim0 : Filter.Tendsto δSeq Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      simpa [δSeq] using (tendsto_const_nhds (x := r)).div_atTop h1
    have hδ_lim : Filter.Tendsto δSeq Filter.atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim0 (Filter.Eventually.of_forall hδ_pos)
    have hopenU : IsOpen ({s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))
    -- 1. Vertical limits at `x = 1 - η`
    have hL_pos : Filter.Tendsto (fun n : ℕ => ∫ y in (δSeq n)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        Filter.atTop (nhds (∫ y in (0 : ℝ)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine tendsto_integral_Ioc_left_zero (by linarith) hCvert_nn ?_ ?_ hδ_pos hδ_lim0
      · intro y hy
        have hmem : ((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
          ⟨by simp; linarith, Or.inr (by simp; linarith [hy.1])⟩
        exact ((hg_diff.continuousOn.continuousAt (hopenU.mem_nhds hmem)).comp
          (f := fun t : ℝ => ((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
      · intro y _
        have hdist : η ≤ ‖((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1‖ := by
          have h' := Complex.abs_re_le_norm (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)
          have hre : (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1).re = -η := by simp
          rw [hre, abs_neg, abs_of_pos hη0] at h'; exact h'
        have hinv : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        exact (hg_bd (1 - η) y le_rfl (by linarith) hdist).trans (by nlinarith)
    have hL_neg : Filter.Tendsto (fun n : ℕ => ∫ y in (-T)..(-δSeq n), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        Filter.atTop (nhds (∫ y in (-T)..(0 : ℝ), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine tendsto_integral_Ico_right_zero (by linarith) hCvert_nn ?_ ?_ hδ_pos hδ_lim0
      · intro y hy
        have hmem : ((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
          ⟨by simp; linarith, Or.inr (by simp; linarith [hy.2])⟩
        exact ((hg_diff.continuousOn.continuousAt (hopenU.mem_nhds hmem)).comp
          (f := fun t : ℝ => ((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
      · intro y _
        have hdist : η ≤ ‖((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1‖ := by
          have h' := Complex.abs_re_le_norm (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1)
          have hre : (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1).re = -η := by simp
          rw [hre, abs_neg, abs_of_pos hη0] at h'; exact h'
        have hinv : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        exact (hg_bd (1 - η) y le_rfl (by linarith) hdist).trans (by nlinarith)
    -- 2. Vertical limits at `x = 1 - r` (bounded via compact `A` on `[1 - η, 1 - r] × [-r, r]`)
    have hA_compact : IsCompact (Set.Icc (1 - η) (1 - r) ×ℂ Set.Icc (-r) r) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hA_sub : Set.Icc (1 - η) (1 - r) ×ℂ Set.Icc (-r) r ⊆ {s : ℂ | σ₁ < s.re} := fun z hz => by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
      change σ₁ < z.re; linarith [hre.1]
    obtain ⟨B_A, hBA⟩ := hA_compact.exists_bound_of_continuousOn (hA_diff.continuousOn.mono hA_sub)
    let M_A : ℝ := max B_A 0
    let M_box : ℝ := max (r ^ (-ξ.re)) ((2 * η) ^ (-ξ.re)) * Real.exp (M * Real.pi) * M_A
    have hMA_nn : 0 ≤ M_A := le_max_right _ _
    have hMbox_nn : 0 ≤ M_box := by dsimp only [M_box]; positivity
    have hg_near_bd : ∀ z ∈ Set.Icc (1 - η) (1 - r) ×ℂ Set.Icc (-r) r, ‖g z‖ ≤ M_box := by
      intro z hz
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, him⟩
      have hA_le : ‖A z‖ ≤ M_A := (hBA z hz).trans (le_max_left _ _)
      have hge : r ≤ ‖z - 1‖ := by
        have h1 := Complex.abs_re_le_norm (z - 1)
        rw [sub_re, one_re, abs_of_nonpos (by linarith [hre.2])] at h1; linarith [hre.2]
      have hle : ‖z - 1‖ ≤ 2 * η := by
        calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im (z - 1)
          _ = (1 - z.re) + |z.im| := by rw [sub_re, one_re, sub_im, one_im, sub_zero, abs_of_nonpos (by linarith [hre.2])]; ring
          _ ≤ η + r := add_le_add (by linarith [hre.1]) (abs_le.mpr ⟨him.1, him.2⟩)
          _ ≤ 2 * η := by linarith
      have hg_fac : g z = Complex.exp (-ξ * Complex.log (z - 1)) * A z := by
        dsimp only [g, A]; unfold zetaPow
        rw [mul_sub, Complex.exp_sub, show Complex.exp (ξ * logRegZeta z) / Complex.exp (ξ * Complex.log (z - 1)) =
            Complex.exp (-ξ * Complex.log (z - 1)) * Complex.exp (ξ * logRegZeta z) by
          rw [neg_mul, Complex.exp_neg, div_eq_mul_inv, mul_comm] ]
        ring
      have hpow : ‖z - 1‖ ^ (-ξ.re) ≤ max (r ^ (-ξ.re)) ((2 * η) ^ (-ξ.re)) := by
        rcases le_total (-ξ.re) 0 with hle0 | hle0
        · exact (Real.rpow_le_rpow_of_nonpos hr0 hge hle0).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow (hr0.trans_le hge).le hle hle0).trans (le_max_right _ _)
      have hexp_bd : ‖Complex.exp (-ξ * Complex.log (z - 1))‖ ≤
          max (r ^ (-ξ.re)) ((2 * η) ^ (-ξ.re)) * Real.exp (M * Real.pi) := by
        rw [Complex.norm_exp]
        have hre_e : (-ξ * Complex.log (z - 1)).re = -ξ.re * Real.log ‖z - 1‖ + ξ.im * Complex.arg (z - 1) := by
          rw [mul_re, neg_re, neg_im, Complex.log_re, Complex.log_im]; ring
        rw [hre_e, Real.exp_add, show Real.exp (-ξ.re * Real.log ‖z - 1‖) = ‖z - 1‖ ^ (-ξ.re) by
          rw [Real.rpow_def_of_pos (hr0.trans_le hge), mul_comm] ]
        have him_e : ξ.im * Complex.arg (z - 1) ≤ M * Real.pi := by
          calc ξ.im * Complex.arg (z - 1) ≤ |ξ.im * Complex.arg (z - 1)| := le_abs_self _
            _ = |ξ.im| * |Complex.arg (z - 1)| := abs_mul _ _
            _ ≤ M * Real.pi := mul_le_mul ((Complex.abs_im_le_norm ξ).trans hξ) (Complex.abs_arg_le_pi _)
                (abs_nonneg _) (by linarith)
        exact mul_le_mul hpow (Real.exp_le_exp.mpr him_e) (Real.exp_pos _).le
          (le_trans (Real.rpow_nonneg hr0.le _) (le_max_left _ _))
      rw [hg_fac, norm_mul]
      exact mul_le_mul hexp_bd hA_le (norm_nonneg _) (by positivity)
    have hr_pos_lim : Filter.Tendsto (fun n : ℕ => ∫ y in (δSeq n)..r, g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        Filter.atTop (nhds (∫ y in (0 : ℝ)..r, g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine tendsto_integral_Ioc_left_zero hr0 hMbox_nn ?_ ?_ hδ_pos hδ_lim0
      · intro y hy
        have hmem : ((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
          ⟨by simp; linarith, Or.inr (by simp; linarith [hy.1])⟩
        exact ((hg_diff.continuousOn.continuousAt (hopenU.mem_nhds hmem)).comp
          (f := fun t : ℝ => ((1 - r : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
      · intro y hy
        exact hg_near_bd _ (Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith, by simp⟩, ⟨by simp; linarith [hy.1], by simp [hy.2]⟩⟩)
    have hr_neg_lim : Filter.Tendsto (fun n : ℕ => ∫ y in (-r)..(-δSeq n), g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        Filter.atTop (nhds (∫ y in (-r)..(0 : ℝ), g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      refine tendsto_integral_Ico_right_zero hr0 hMbox_nn ?_ ?_ hδ_pos hδ_lim0
      · intro y hy
        have hmem : ((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈
            {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
          ⟨by simp; linarith, Or.inr (by simp; linarith [hy.2])⟩
        exact ((hg_diff.continuousOn.continuousAt (hopenU.mem_nhds hmem)).comp
          (f := fun t : ℝ => ((1 - r : ℝ) : ℂ) + (t : ℂ) * Complex.I)
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).continuousWithinAt
      · intro y hy
        exact hg_near_bd _ (Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith, by simp⟩, ⟨by simp [hy.1], by simp; linarith [hy.2]⟩⟩)
    -- 3. Cut integral limit via DCT
    have hcut_lim : Filter.Tendsto (fun n : ℕ => ∫ x in (1 - η)..(1 - r),
        (g ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) - g ((x : ℂ) + (δSeq n : ℂ) * Complex.I)))
        Filter.atTop (nhds (keyholeCut A ξ η r)) := by
      have hsub_u : ∀ n : ℕ,
          (∫ x in (1 - η)..(1 - r),
            (g ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) - g ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) =
          ∫ u in Set.Ioc r η,
            (g (((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
              g (((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)) := by
        intro n
        have h1 := intervalIntegral.integral_comp_sub_left
          (f := fun x : ℝ => g ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
            g ((x : ℂ) + (δSeq n : ℂ) * Complex.I)) (1 : ℝ) (a := r) (b := η)
        rw [← h1, intervalIntegral.integral_of_le (by linarith)]
      have htarget : keyholeCut A ξ η r = ∫ u in Set.Ioc r η,
          (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
            (Complex.exp (-ξ * (Real.log u : ℂ)) * A (((1 - u : ℝ) : ℂ))) := by
        unfold keyholeCut
        rw [intervalIntegral.integral_of_le (by linarith), integral_const_mul]
      simp_rw [hsub_u]; rw [htarget]
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * M_box) ?_
        (integrableOn_const (C := 2 * M_box) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
      · intro n
        have hcont : ContinuousOn (fun u : ℝ =>
            g (((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
              g (((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)) (Set.Ioc r η) := by
          intro u hu
          have hmem1 : ((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I ∈
              {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
            ⟨by simp; linarith [hu.2], Or.inr (by simp; linarith [hδ_pos n])⟩
          have hmem2 : ((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I ∈
              {s : ℂ | σ₁ < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane} :=
            ⟨by simp; linarith [hu.2], Or.inr (by simp; linarith [hδ_pos n])⟩
          have hc1 : ContinuousAt (fun t : ℝ => g (((1 - t : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)) u :=
            (hg_diff.continuousOn.continuousAt (hopenU.mem_nhds hmem1)).comp
              (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)
              ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).add continuous_const).continuousAt
          have hc2 : ContinuousAt (fun t : ℝ => g (((1 - t : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)) u :=
            (hg_diff.continuousOn.continuousAt (hopenU.mem_nhds hmem2)).comp
              (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)
              ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).add continuous_const).continuousAt
          exact (hc1.sub hc2).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have h1 := hg_near_bd (((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)
          (Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
            ⟨by simp; linarith [hδ_lt n], by simp; linarith [hδ_pos n]⟩⟩)
        have h2 := hg_near_bd (((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)
          (Complex.mem_reProdIm.mpr ⟨⟨by simp; linarith [hu.2], by simp; linarith [hu.1]⟩,
            ⟨by simp; linarith [hδ_pos n], by simp; linarith [hδ_lt n]⟩⟩)
        calc _ ≤ ‖g (((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)‖ +
                  ‖g (((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ ≤ 2 * M_box := by linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hu_pos : 0 < u := hr0.trans hu.1
        have hA_cont : ContinuousAt A (((1 - u : ℝ) : ℂ)) :=
          hA_diff.continuousOn.continuousAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith [hu.2]))
        have hA_m : Filter.Tendsto (fun n : ℕ => A (((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I))
            Filter.atTop (nhds (A (((1 - u : ℝ) : ℂ)))) := by
          have hz : Filter.Tendsto (fun n : ℕ => ((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I)
              Filter.atTop (nhds (((1 - u : ℝ) : ℂ))) := by
            simpa using tendsto_const_nhds.add
              ((Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim0.neg).mul (tendsto_const_nhds (x := Complex.I)))
          exact hA_cont.tendsto.comp hz
        have hA_p : Filter.Tendsto (fun n : ℕ => A (((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I))
            Filter.atTop (nhds (A (((1 - u : ℝ) : ℂ)))) := by
          have hz : Filter.Tendsto (fun n : ℕ => ((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I)
              Filter.atTop (nhds (((1 - u : ℝ) : ℂ))) := by
            simpa using tendsto_const_nhds.add
              ((Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim0).mul (tendsto_const_nhds (x := Complex.I)))
          exact hA_cont.tendsto.comp hz
        have hlog_m : Filter.Tendsto (fun n : ℕ => Complex.log ((((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) - 1))
            Filter.atTop (nhds ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
          have heq : ∀ n : ℕ, (((1 - u : ℝ) : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) - 1 =
              -(u : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I := fun n => by push_cast; ring
          simp_rw [heq]
          exact (tendsto_log_neg_sub_mul_I hu_pos).comp hδ_lim
        have hlog_p : Filter.Tendsto (fun n : ℕ => Complex.log ((((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I) - 1))
            Filter.atTop (nhds ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
          have heq : ∀ n : ℕ, (((1 - u : ℝ) : ℂ) + (δSeq n : ℂ) * Complex.I) - 1 =
              -(u : ℂ) + (δSeq n : ℂ) * Complex.I := fun n => by push_cast; ring
          simp_rw [heq]
          exact (tendsto_log_neg_add_mul_I hu_pos).comp hδ_lim
        have hg_fac : ∀ z : ℂ, g z = Complex.exp (-ξ * Complex.log (z - 1)) * A z := fun z => by
          dsimp only [g, A]; unfold zetaPow
          rw [mul_sub, Complex.exp_sub, show Complex.exp (ξ * logRegZeta z) / Complex.exp (ξ * Complex.log (z - 1)) =
              Complex.exp (-ξ * Complex.log (z - 1)) * Complex.exp (ξ * logRegZeta z) by
            rw [neg_mul, Complex.exp_neg, div_eq_mul_inv, mul_comm] ]
          ring
        simp_rw [hg_fac]
        have hlim_m := (Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := -ξ)).mul hlog_m)).mul hA_m
        have hlim_p := (Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x := -ξ)).mul hlog_p)).mul hA_p
        have hdiff := hlim_m.sub hlim_p
        have hsimp : Complex.exp (-ξ * ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I)) * A (((1 - u : ℝ) : ℂ)) -
            Complex.exp (-ξ * ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I)) * A (((1 - u : ℝ) : ℂ)) =
            (Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))) *
              (Complex.exp (-ξ * (Real.log u : ℂ)) * A (((1 - u : ℝ) : ℂ))) := by
          rw [show -ξ * ((Real.log u : ℂ) - (Real.pi : ℂ) * Complex.I) =
                -ξ * (Real.log u : ℂ) + ξ * ((Real.pi : ℂ) * Complex.I) by ring,
              show -ξ * ((Real.log u : ℂ) + (Real.pi : ℂ) * Complex.I) =
                -ξ * (Real.log u : ℂ) + (-ξ * ((Real.pi : ℂ) * Complex.I)) by ring,
              Complex.exp_add, Complex.exp_add]
          ring
        rwa [hsimp] at hdiff
    -- Combine `five_rect_identity` and let `n → ∞`
    have hL_adj : (∫ y in (-T)..(0 : ℝ), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ y in (0 : ℝ)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (-T)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_L.intervalIntegrable (a := -T) (b := 0)) (hint_L.intervalIntegrable (a := 0) (b := T))
    have h5_eq : ∀ n : ℕ,
        Complex.I * (∫ y in (-T)..T, g (2 + (y : ℂ) * Complex.I)) =
          Complex.I * (∫ y in (δSeq n)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-T)..(-δSeq n), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
          (∫ x in (1 - η)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
          (∫ x in (1 - η)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
          (∫ x in (1 - η)..(1 - r), (g ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
            g ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) +
          (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-r)..r, g (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + (r : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (δSeq n)..r, g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-r)..(-δSeq n), g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := fun n => by
      have h := five_rect_identity (f := g) (σ₁ := σ₁) (σL := 1 - η) (σR := 2) (r := r) (δ := δSeq n) (T := T)
        hσ₁_lt (by linarith) (hδ_pos n) (hδ_lt n) (by linarith) (by linarith) hg_diff
      simpa using h
    have hrhs_lim : Filter.Tendsto (fun n : ℕ =>
        Complex.I * (∫ y in (δSeq n)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..(-δSeq n), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in (1 - η)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (1 - η)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
        (∫ x in (1 - η)..(1 - r), (g ((x : ℂ) + ((-δSeq n : ℝ) : ℂ) * Complex.I) -
          g ((x : ℂ) + (δSeq n : ℂ) * Complex.I))) +
        (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-r)..r, g (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + (r : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (δSeq n)..r, g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-r)..(-δSeq n), g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        Filter.atTop (nhds (
        Complex.I * (∫ y in (0 : ℝ)..T, g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..(0 : ℝ), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in (1 - η)..2, g ((x : ℂ) + (T : ℂ) * Complex.I)) -
        (∫ x in (1 - η)..2, g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) +
        keyholeCut A ξ η r +
        (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-r)..r, g (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ x in (1 - r)..(1 + r), g ((x : ℂ) + (r : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..r, g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-r)..(0 : ℝ), g (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) :=
      (((((((((tendsto_const_nhds.mul hL_pos).add (tendsto_const_nhds.mul hL_neg)).add
        tendsto_const_nhds).sub tendsto_const_nhds).add hcut_lim).add tendsto_const_nhds).add
        tendsto_const_nhds).sub tendsto_const_nhds).sub (tendsto_const_nhds.mul hr_pos_lim)).sub
        (tendsto_const_nhds.mul hr_neg_lim)
    have hconst : Filter.Tendsto (fun _ : ℕ => Complex.I * (∫ y in (-T)..T, g (2 + (y : ℂ) * Complex.I)))
        Filter.atTop (nhds (Complex.I * (∫ y in (-T)..T, g (2 + (y : ℂ) * Complex.I)))) := tendsto_const_nhds
    have heq := tendsto_nhds_unique hconst (hrhs_lim.congr fun n => (h5_eq n).symm)
    unfold keyholeBox
    linear_combination heq + Complex.I * hL_adj
  -- Step B: Let `T = (m : ℝ) + 2 → ∞`!
  let TSeq : ℕ → ℝ := fun m => (m : ℝ) + 2
  have hT_atTop : Filter.Tendsto TSeq Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hnegT_atBot : Filter.Tendsto (fun m : ℕ => -TSeq m) Filter.atTop Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hT_atTop
  have hlim_2 : Filter.Tendsto (fun m : ℕ => Complex.I * ∫ y in (-TSeq m)..(TSeq m), g (2 + (y : ℂ) * Complex.I))
      Filter.atTop (nhds (Complex.I * ∫ t : ℝ, g (2 + (t : ℂ) * Complex.I))) :=
    tendsto_const_nhds.mul (MeasureTheory.intervalIntegral_tendsto_integral hint_2 hnegT_atBot hT_atTop)
  have hlim_L : Filter.Tendsto (fun m : ℕ => Complex.I * ∫ y in (-TSeq m)..(TSeq m), g (((1 - η : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (nhds (Complex.I * ∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    tendsto_const_nhds.mul (MeasureTheory.intervalIntegral_tendsto_integral hint_L hnegT_atBot hT_atTop)
  have hcap_lim : ∀ sgn : ℝ, |sgn| = 1 →
      Filter.Tendsto (fun m : ℕ => ∫ x in (1 - η)..2, g ((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I))
        Filter.atTop (nhds 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ m : ℕ, ‖∫ x in (1 - η)..2, g ((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I)‖ ≤
        (2 * C_vert) * (1 + (TSeq m) ^ 2)⁻¹ := by
      intro m
      have hTge : 2 ≤ TSeq m := by dsimp only [TSeq]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpt : ∀ x ∈ Set.uIoc (1 - η) 2, ‖g ((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I)‖ ≤
          C_vert * (1 + (TSeq m) ^ 2)⁻¹ := by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        have hdist : η ≤ ‖((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I) - 1‖ := by
          have h1 := Complex.abs_im_le_norm (((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I) - 1)
          have him : (((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I) - 1).im = sgn * TSeq m := by simp
          rw [him, abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at h1; linarith
        have hgb := hg_bd x (sgn * TSeq m) hx.1.le hx.2 hdist
        have hsq : (sgn * TSeq m) ^ 2 = (TSeq m) ^ 2 := by
          rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
        rwa [hsq] at hgb
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - η) (b := 2)
        (f := fun x : ℝ => g ((x : ℂ) + ((sgn * TSeq m : ℝ) : ℂ) * Complex.I))
        (C := C_vert * (1 + (TSeq m) ^ 2)⁻¹) hpt
      have hlen : |2 - (1 - η)| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
      calc _ ≤ C_vert * (1 + (TSeq m) ^ 2)⁻¹ * |2 - (1 - η)| := h1
        _ ≤ C_vert * (1 + (TSeq m) ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (2 * C_vert) * (1 + (TSeq m) ^ 2)⁻¹ := by ring
    have h0 : Filter.Tendsto (fun m : ℕ => (2 * C_vert) * (1 + (TSeq m) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun m : ℕ => 1 + (TSeq m) ^ 2) Filter.atTop Filter.atTop := by
        have hsq : Filter.Tendsto (fun m : ℕ => (TSeq m) ^ 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hT_atTop
        simpa [add_comm] using Filter.tendsto_atTop_add_const_right _ 1 hsq
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * C_vert)).div_atTop hden
    exact squeeze_zero (fun _ => norm_nonneg _) hbd h0
  have hcap_p := hcap_lim 1 (by norm_num)
  have hcap_m := hcap_lim (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at hcap_p hcap_m
  have hrhs_T := (((hlim_L.add hcap_p).sub hcap_m).add (tendsto_const_nhds (x := keyholeCut A ξ η r))).add
    (tendsto_const_nhds (x := keyholeBox g r))
  simp only [add_zero, sub_zero] at hrhs_T
  have heq_I : Complex.I * (∫ t : ℝ, g (2 + (t : ℂ) * Complex.I)) =
      Complex.I * (∫ t : ℝ, g (((1 - η : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
      (keyholeCut A ξ η r + keyholeBox g r) := by
    have h := tendsto_nhds_unique hlim_2 (hrhs_T.congr fun m => (hfixed_T (TSeq m) (by dsimp only [TSeq]; linarith [Nat.cast_nonneg (α := ℝ) m])).symm)
    linear_combination h
  -- Divide by `2 * π * I`
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdiv := congrArg (· / (2 * (Real.pi : ℂ) * Complex.I)) heq_I
  simp only [Complex.real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
  rw [add_div] at hdiv
  have hsimp_I : ∀ z : ℂ, Complex.I * z / (2 * (Real.pi : ℂ) * Complex.I) = 1 / (2 * (Real.pi : ℂ)) * z := fun z => by
    field_simp [hpi_ne, Complex.I_ne_zero]
  rw [hsimp_I, hsimp_I] at hdiv
  exact hdiv

/-! ### Part 2: Exact Evaluation of the Main Keyhole Term -/

/-- Exact change of variables `w = (s - 1) * log X` evaluating the main keyhole integral
for `g₀(s) = exp (-ξ * log (s - 1)) * X^s` up to the exponential Hankel tail. -/
lemma keyhole_main_term_error {M : ℝ} (hM : 1 ≤ M) :
    ∃ C_t : ℝ, 1 ≤ C_t ∧ ∀ (X η : ℝ), Real.exp 4 ≤ X →
      let L : ℝ := Real.log X
      let r : ℝ := 1 / L
      2 * r < η → η ≤ 1 / 4 → ∀ ξ : ℂ, ‖ξ‖ ≤ M →
      let g₀ : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * (X : ℂ) ^ s
      let A₀ : ℂ → ℂ := fun s => (X : ℂ) ^ s
      ‖(keyholeCut A₀ ξ η r + keyholeBox g₀ r) / (2 * (Real.pi : ℂ) * Complex.I) -
        (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) / Complex.Gamma ξ‖ ≤
        C_t * X * Real.exp ((ξ.re - 1) * Real.log L) * Real.exp (-(η * L) / 2) := by
  obtain ⟨C₀, hC₀, htail⟩ := hankel_tail_bound M (by linarith)
  refine ⟨max 1 (Real.exp (M * Real.pi) * C₀), le_max_left _ _, ?_⟩
  intro X η hX L r h2r hη14 ξ hξ g₀ A₀
  have hL4 : 4 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 4) hX; rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  have hX_ne : (X : ℂ) ≠ 0 := by exact_mod_cast hX_pos.ne'
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast hL_pos.ne'
  have hηL_ge1 : 1 ≤ η * L := by
    have h1 : 2 * (1 / L) * L < η * L := mul_lt_mul_of_pos_right h2r hL_pos
    rw [show 2 * (1 / L) * L = 2 by field_simp [hL_pos.ne'] ] at h1
    linarith
  -- Identity `g₀ (1 + w / L) = X * exp (ξ * log L) * wIntegrand ξ w` for `w ≠ 0`
  have hg₀_sub : ∀ w : ℂ, w ≠ 0 →
      g₀ (1 + w / (L : ℂ)) = (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) * wIntegrand ξ w := by
    intro w hw
    dsimp only [g₀]; unfold wIntegrand
    have h1 : (1 : ℂ) + w / (L : ℂ) - 1 = w / (L : ℂ) := by ring
    rw [h1, log_div_ofReal_pos hw hL_pos]
    have hXpow : (X : ℂ) ^ (1 + w / (L : ℂ)) = (X : ℂ) * Complex.exp w := by
      rw [Complex.cpow_def_of_ne_zero hX_ne, ← Complex.ofReal_log hX_pos.le]
      change Complex.exp ((L : ℂ) * (1 + w / (L : ℂ))) = (X : ℂ) * Complex.exp w
      rw [show (L : ℂ) * (1 + w / (L : ℂ)) = (L : ℂ) + w by field_simp [hL_ne],
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hX_pos]
    rw [hXpow, mul_sub, Complex.exp_sub, show -ξ * (Real.log L : ℂ) = -(ξ * (Real.log L : ℂ)) by ring,
      Complex.exp_neg, div_inv_eq_mul]
    ring
  have hscale_factor : (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) * ((L : ℂ)⁻¹) =
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) := by
    rw [sub_mul, one_mul, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hL_pos, div_eq_mul_inv]
    ring
  -- Change of variables on each of the 5 box edges gives `keyholeBox g₀ r = X * exp((ξ-1) log L) * squareHankelBox 1 ξ`
  have hbox_eq : keyholeBox g₀ r = (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * squareHankelBox 1 ξ := by
    have hedge_x : ∀ c : ℝ, c ≠ 0 →
        (∫ x in (1 - r)..(1 + r), g₀ ((x : ℂ) + ((c * r : ℝ) : ℂ) * Complex.I)) =
          (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) *
            ∫ u in (-1 : ℝ)..1, wIntegrand ξ ((u : ℂ) + (c : ℂ) * Complex.I) := by
      intro c hc
      have h2 := intervalIntegral.integral_comp_add_left
        (f := fun x : ℝ => g₀ ((x : ℂ) + ((c * r : ℝ) : ℂ) * Complex.I)) (1 : ℝ) (a := -r) (b := r)
      have hr_ne : r ≠ 0 := by dsimp only [r]; positivity
      have hcomb : (∫ x in (1 - r)..(1 + r), g₀ ((x : ℂ) + ((c * r : ℝ) : ℂ) * Complex.I)) =
          (r : ℂ) * ∫ u in (-1 : ℝ)..1, g₀ ((1 : ℂ) + (((u : ℂ) + (c : ℂ) * Complex.I) / (L : ℂ))) := by
        have ha : 1 + -r = 1 - r := by ring
        rw [ha] at h2
        rw [← h2]
        have h3 : (∫ x in (-r)..r, g₀ ((1 + (x : ℂ)) + ((c * r : ℝ) : ℂ) * Complex.I)) =
            (r : ℂ) * ∫ u in (-1 : ℝ)..1, g₀ ((1 + ((r * u : ℝ) : ℂ)) + ((c * r : ℝ) : ℂ) * Complex.I) := by
          have h1' := intervalIntegral.integral_comp_mul_left
            (f := fun x : ℝ => g₀ ((1 + (x : ℂ)) + ((c * r : ℝ) : ℂ) * Complex.I)) (c := r) (a := -1) (b := 1) hr_ne
          simp only [mul_neg, mul_one, Complex.real_smul, ofReal_inv] at h1'
          have h4 := congrArg ((r : ℂ) * ·) h1'
          have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_ne
          rw [← mul_assoc, mul_inv_cancel₀ hrC, one_mul] at h4
          exact h4.symm
        have hcongr1 : (∫ x in (-r)..r, g₀ (((1 + x : ℝ) : ℂ) + ((c * r : ℝ) : ℂ) * Complex.I)) =
            ∫ x in (-r)..r, g₀ ((1 + (x : ℂ)) + ((c * r : ℝ) : ℂ) * Complex.I) :=
          intervalIntegral.integral_congr fun x _ => by push_cast; rfl
        rw [hcongr1, h3]
        exact congrArg ((r : ℂ) * ·) (intervalIntegral.integral_congr fun u _ =>
          congrArg g₀ (by dsimp only [r]; push_cast; field_simp [hL_ne]; ring))
      rw [hcomb]
      have hcongr2 : (∫ u in (-1 : ℝ)..1, g₀ ((1 : ℂ) + (((u : ℂ) + (c : ℂ) * Complex.I) / (L : ℂ)))) =
          ∫ u in (-1 : ℝ)..1, (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) *
            wIntegrand ξ ((u : ℂ) + (c : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun u _ => hg₀_sub _ fun h0 => ?_
        have him := congrArg Complex.im h0; simp [hc] at him
      rw [hcongr2, intervalIntegral.integral_const_mul, ← mul_assoc,
        show (r : ℂ) * ((X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ))) =
          (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) * (L : ℂ)⁻¹ by dsimp only [r]; push_cast; ring,
        hscale_factor]
    have hedge_y : ∀ (c a b : ℝ), c ≠ 0 →
        (∫ y in (a * r)..(b * r), g₀ (((1 + c * r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) *
            ∫ v in a..b, wIntegrand ξ ((c : ℂ) + (v : ℂ) * Complex.I) := by
      intro c a b hc
      have hr_ne : r ≠ 0 := by dsimp only [r]; positivity
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_ne
      have h1' := intervalIntegral.integral_comp_mul_left
        (f := fun y : ℝ => g₀ (((1 + c * r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (c := r) (a := a) (b := b) hr_ne
      simp only [Complex.real_smul, ofReal_inv] at h1'
      have h2 := congrArg ((r : ℂ) * ·) h1'
      rw [← mul_assoc, mul_inv_cancel₀ hrC, one_mul, mul_comm r a, mul_comm r b] at h2
      rw [← h2]
      have hcongr : (∫ v in a..b, g₀ (((1 + c * r : ℝ) : ℂ) + ((r * v : ℝ) : ℂ) * Complex.I)) =
          ∫ v in a..b, (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) *
            wIntegrand ξ ((c : ℂ) + (v : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun v _ => ?_
        rw [show ((1 + c * r : ℝ) : ℂ) + ((r * v : ℝ) : ℂ) * Complex.I =
            (1 : ℂ) + (((c : ℂ) + (v : ℂ) * Complex.I) / (L : ℂ)) by
          dsimp only [r]; push_cast; field_simp [hL_ne]; ring]
        exact hg₀_sub _ fun h0 => by have hre := congrArg Complex.re h0; simp [hc] at hre
      rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
        show (r : ℂ) * ((X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ))) =
          (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) * (L : ℂ)⁻¹ by dsimp only [r]; push_cast; ring,
        hscale_factor]
    have hb := hedge_x (-1) (by norm_num)
    have ht := hedge_x 1 (by norm_num)
    have hr' := hedge_y 1 (-1) 1 (by norm_num)
    have hlp := hedge_y (-1) 0 1 (by norm_num)
    have hln := hedge_y (-1) (-1) 0 (by norm_num)
    simp only [neg_one_mul, one_mul, zero_mul, show 1 + -r = 1 - r by ring] at hb ht hr' hlp hln
    unfold keyholeBox squareHankelBox
    rw [hb, ht, hr', hlp, hln]
    simp only [ofReal_neg, ofReal_one]
    ring
  -- Change of variables `v = L * u` on `keyholeCut A₀ ξ η r`
  have hcut_eq : keyholeCut A₀ ξ η r =
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) *
        (hankelCut 1 ξ - hankelCut (η * L) ξ) := by
    unfold keyholeCut hankelCut
    have hsub : (∫ u in r..η, Complex.exp (-ξ * (Real.log u : ℂ)) * A₀ (((1 - u : ℝ) : ℂ))) =
        (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) *
          ∫ v in (1 : ℝ)..(η * L), Complex.exp (-ξ * (Real.log v : ℂ)) * Complex.exp (-(v : ℂ)) := by
      have hr_ne : r ≠ 0 := by dsimp only [r]; positivity
      have h1 := intervalIntegral.integral_comp_mul_left
        (f := fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * A₀ (((1 - u : ℝ) : ℂ)))
        (c := r) (a := 1) (b := η * L) hr_ne
      have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr_ne
      have hr1 : r * 1 = r := mul_one r
      have hr2 : r * (η * L) = η := by dsimp only [r]; field_simp [hL_pos.ne']
      rw [hr1, hr2, Complex.real_smul, ofReal_inv] at h1
      have h2 := congrArg ((r : ℂ) * ·) h1
      rw [← mul_assoc, mul_inv_cancel₀ hrC, one_mul] at h2
      rw [← h2]
      have hcongr : (∫ v in (1 : ℝ)..(η * L), Complex.exp (-ξ * (Real.log (r * v) : ℂ)) * A₀ (((1 - r * v : ℝ) : ℂ))) =
          ∫ v in (1 : ℝ)..(η * L), (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) *
            (Complex.exp (-ξ * (Real.log v : ℂ)) * Complex.exp (-(v : ℂ))) := by
        refine intervalIntegral.integral_congr fun v hv => ?_
        rw [Set.uIcc_of_le hηL_ge1] at hv
        have hv_pos : 0 < v := by linarith [hv.1]
        dsimp only [A₀]
        have hlog_rv : Real.log (r * v) = Real.log v - Real.log L := by
          dsimp only [r]; rw [one_div_mul_eq_div, Real.log_div hv_pos.ne' hL_pos.ne']
        have hXpow : (X : ℂ) ^ ((1 - r * v : ℝ) : ℂ) = (X : ℂ) * Complex.exp (-(v : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hX_ne, ← Complex.ofReal_log hX_pos.le]
          change Complex.exp ((L : ℂ) * ((1 - r * v : ℝ) : ℂ)) = (X : ℂ) * Complex.exp (-(v : ℂ))
          have hexp : (L : ℂ) * ((1 - r * v : ℝ) : ℂ) = (L : ℂ) + (-(v : ℂ)) := by
            dsimp only [r]; push_cast; field_simp [hL_ne]; ring
          rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hX_pos]
        rw [hlog_rv, ofReal_sub, hXpow, mul_sub, Complex.exp_sub,
          show -ξ * (Real.log L : ℂ) = -(ξ * (Real.log L : ℂ)) by ring, Complex.exp_neg, div_inv_eq_mul]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
        show (r : ℂ) * ((X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ))) =
          (X : ℂ) * Complex.exp (ξ * (Real.log L : ℂ)) * (L : ℂ)⁻¹ by dsimp only [r]; push_cast; ring,
        hscale_factor]
    have hsplit_int : (∫ v in (1 : ℝ)..(η * L), Complex.exp (-ξ * (Real.log v : ℂ)) * Complex.exp (-(v : ℂ))) =
        (∫ u in Set.Ioi (1 : ℝ), Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) -
        (∫ u in Set.Ioi (η * L), Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) := by
      have h1 : Set.Ioi (1 : ℝ) = Set.Ioc 1 (η * L) ∪ Set.Ioi (η * L) := (Set.Ioc_union_Ioi_eq_Ioi hηL_ge1).symm
      have hi1 := (integrableOn_hankel_Ioi one_pos ξ).mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc 1 (η * L) ⊆ Set.Ioi 1)
      have hi2 := integrableOn_hankel_Ioi (lt_of_lt_of_le one_pos hηL_ge1) ξ
      have hunion : (∫ u in Set.Ioi (1 : ℝ), Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) =
          (∫ u in Set.Ioc 1 (η * L), Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ))) +
          ∫ u in Set.Ioi (η * L), Complex.exp (-ξ * (Real.log u : ℂ)) * Complex.exp (-(u : ℂ)) := by
        rw [h1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2]
      rw [intervalIntegral.integral_of_le hηL_ge1]
      linear_combination -hunion
    rw [hsub, hsplit_int]
    ring
  -- Substitute `squareHankelRecipGamma_eq_inv_Gamma ξ` and bound the tail!
  rw [hcut_eq, hbox_eq]
  have hcomb : ((X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * (hankelCut 1 ξ - hankelCut (η * L) ξ) +
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * squareHankelBox 1 ξ) /
        (2 * (Real.pi : ℂ) * Complex.I) -
      (X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) / Complex.Gamma ξ =
      -((X : ℂ) * Complex.exp ((ξ - 1) * (Real.log L : ℂ)) * (hankelCut (η * L) ξ / (2 * (Real.pi : ℂ) * Complex.I))) := by
    have hsq := squareHankelRecipGamma_eq_inv_Gamma ξ
    rw [div_eq_mul_inv ((X : ℂ) * _), ← hsq]
    ring
  rw [hcomb, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX_pos.le,
    Complex.norm_exp, show ((ξ - 1) * (Real.log L : ℂ)).re = (ξ.re - 1) * Real.log L by simp]
  -- Bound `‖hankelCut (η * L) ξ / (2 * π * I)‖`
  have htail_bd := (htail (η * L) hηL_ge1 ξ hξ).2
  have hcut_norm : ‖hankelCut (η * L) ξ / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
      (Real.exp (M * Real.pi) * C₀) * Real.exp (-(η * L) / 2) := by
    unfold hankelCut
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hpre : ‖Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))‖ ≤
        2 * Real.exp (M * Real.pi) := by
      have h1 : ‖Complex.exp (ξ * (Real.pi * Complex.I))‖ ≤ Real.exp (M * Real.pi) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (ξ * (Real.pi * Complex.I)).re ≤ ‖ξ * (Real.pi * Complex.I)‖ := Complex.re_le_norm _
          _ = ‖ξ‖ * Real.pi := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          _ ≤ M * Real.pi := mul_le_mul_of_nonneg_right hξ Real.pi_pos.le
      have h2 : ‖Complex.exp (-ξ * (Real.pi * Complex.I))‖ ≤ Real.exp (M * Real.pi) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (-ξ * (Real.pi * Complex.I)).re ≤ ‖-ξ * (Real.pi * Complex.I)‖ := Complex.re_le_norm _
          _ = ‖ξ‖ * Real.pi := by rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          _ ≤ M * Real.pi := mul_le_mul_of_nonneg_right hξ Real.pi_pos.le
      exact (norm_sub_le _ _).trans (by linarith)
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc _ ≤ (2 * Real.exp (M * Real.pi) * (C₀ * Real.exp (-(η * L) / 2))) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (mul_le_mul hpre htail_bd (norm_nonneg _) (by positivity)) (by positivity)
      _ ≤ (2 * Real.exp (M * Real.pi) * (C₀ * Real.exp (-(η * L) / 2))) / 2 :=
          div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
      _ = Real.exp (M * Real.pi) * C₀ * Real.exp (-(η * L) / 2) := by ring
  calc X * Real.exp ((ξ.re - 1) * Real.log L) * ‖hankelCut (η * L) ξ / (2 * (Real.pi : ℂ) * Complex.I)‖
      ≤ X * Real.exp ((ξ.re - 1) * Real.log L) * (Real.exp (M * Real.pi) * C₀ * Real.exp (-(η * L) / 2)) :=
        mul_le_mul_of_nonneg_left hcut_norm (by positivity)
    _ ≤ X * Real.exp ((ξ.re - 1) * Real.log L) * (max 1 (Real.exp (M * Real.pi) * C₀) * Real.exp (-(η * L) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (by positivity)
    _ = _ := by ring

/-! ### Part 3: Keyhole Perturbation Bounds and Elementary Super-Polynomial Decay -/

/-- Super-polynomial decay helper: for any `A ≥ 0`, there is `X₁ ≥ exp (exp 4)` such that
for all `X ≥ X₁` with `L = log X`, `η = 1 / log (2 L)`:
`exp (-η * L / 2) ≤ L ^ (-A)`. -/
lemma exp_neg_eta_log_le_rpow (A : ℝ) (hA : 0 ≤ A) :
    ∃ X₁ : ℝ, Real.exp (Real.exp 4) ≤ X₁ ∧ ∀ X : ℝ, X₁ ≤ X →
      Real.exp (-(1 / Real.log (2 * Real.log X)) * Real.log X / 2) ≤ (Real.log X) ^ (-A) := by
  -- Use `u ≤ exp (u / 4)`? Even simpler: `log (2 L) ≤ L ^ (1/2)` and `(2 A + 2) * log L ≤ L ^ (1/2)` for large `L`!
  -- Specifically, `Real.log y ≤ 4 * y ^ (1 / 4)` for all `y > 0`!
  have hlog_qtr : ∀ y : ℝ, 0 < y → Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
    intro y hy
    have h1 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy _)
    rw [Real.log_rpow hy] at h1
    linarith
  let L₁ : ℝ := max (Real.exp 4) ((32 * (A + 1) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 + 1)
  refine ⟨Real.exp L₁, Real.exp_le_exp.mpr (le_max_left _ _), fun X hX => ?_⟩
  have hL_ge : L₁ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  have hL4 : Real.exp 4 ≤ Real.log X := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 4) hL4
  have h2L_ge : 2 ≤ 2 * Real.log X := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hlog2L_pos : 0 < Real.log (2 * Real.log X) := Real.log_pos (by linarith)
  have h1 : Real.log (2 * Real.log X) ≤ 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log X) ^ (1 / 4 : ℝ) := by
    have := hlog_qtr (2 * Real.log X) (by linarith)
    rw [Real.mul_rpow (by norm_num) hL_pos.le] at this
    linarith
  have h2 : Real.log (Real.log X) ≤ 4 * (Real.log X) ^ (1 / 4 : ℝ) := hlog_qtr (Real.log X) hL_pos
  have hprod : Real.log (2 * Real.log X) * (2 * A * Real.log (Real.log X)) ≤ Real.log X := by
    have hsqrt : 32 * (A + 1) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (Real.log X) ^ (1 / 2 : ℝ) := by
      have hsq : (32 * (A + 1) * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ Real.log X :=
        le_trans (by linarith) ((le_max_right _ _).trans hL_ge)
      have h3 := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)] at h3
      norm_num at h3
      exact h3
    have hhalf_eq : (Real.log X) ^ (1 / 4 : ℝ) * (Real.log X) ^ (1 / 4 : ℝ) = (Real.log X) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hfull_eq : (Real.log X) ^ (1 / 2 : ℝ) * (Real.log X) ^ (1 / 2 : ℝ) = Real.log X := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have hlogL_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith [Real.add_one_le_exp (4 : ℝ)])
    calc Real.log (2 * Real.log X) * (2 * A * Real.log (Real.log X))
        ≤ (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log X) ^ (1 / 4 : ℝ)) *
            (2 * (A + 1) * (4 * (Real.log X) ^ (1 / 4 : ℝ))) := by
          refine mul_le_mul h1 ?_ (by positivity) (by positivity)
          calc 2 * A * Real.log (Real.log X) ≤ 2 * (A + 1) * Real.log (Real.log X) := by nlinarith
            _ ≤ 2 * (A + 1) * (4 * (Real.log X) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (32 * (A + 1) * (2 : ℝ) ^ (1 / 4 : ℝ)) * ((Real.log X) ^ (1 / 4 : ℝ) * (Real.log X) ^ (1 / 4 : ℝ)) := by ring
      _ = (32 * (A + 1) * (2 : ℝ) ^ (1 / 4 : ℝ)) * (Real.log X) ^ (1 / 2 : ℝ) := by rw [hhalf_eq]
      _ ≤ (Real.log X) ^ (1 / 2 : ℝ) * (Real.log X) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hL_pos.le _)
      _ = Real.log X := hfull_eq
  rw [Real.rpow_def_of_pos hL_pos]
  refine Real.exp_le_exp.mpr ?_
  have hdiv : A * Real.log (Real.log X) ≤ (1 / Real.log (2 * Real.log X)) * Real.log X / 2 := by
    rw [one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- Uniform bound on `keyholeCut + keyholeBox` when `A_err(s)` is uniformly bounded on the keyhole
by `(B_lin * ‖s - 1‖ + B_const) * X^{s.re}` (used both for the main-term perturbation and the difference kernel!). -/
lemma keyhole_perturbation_bound {M : ℝ} (hM : 1 ≤ M) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ (X η B_lin B_const : ℝ), Real.exp 4 ≤ X →
      let L : ℝ := Real.log X
      let r : ℝ := 1 / L
      2 * r < η → η ≤ 1 / 4 → 0 ≤ B_lin → 0 ≤ B_const →
      ∀ (ξ : ℂ), ‖ξ‖ ≤ M →
      ∀ (A_err : ℂ → ℂ),
        (∀ s : ℂ, 1 - η ≤ s.re → s.re ≤ 1 + r → |s.im| ≤ r →
          ‖A_err s‖ ≤ (B_lin * ‖s - 1‖ + B_const) * X ^ s.re) →
        let g_err : ℂ → ℂ := fun s => Complex.exp (-ξ * Complex.log (s - 1)) * A_err s
        ‖(keyholeCut A_err ξ η r + keyholeBox g_err r) / (2 * (Real.pi : ℂ) * Complex.I)‖ ≤
          C_p * X * (B_lin * Real.exp ((ξ.re - 2) * Real.log L) +
            B_const * Real.exp ((ξ.re - 1) * Real.log L)) := by
  -- Use `rpow_mul_exp_neg_half_le (M + 1)` to bound `v^{M+1} e^{-v/2}` and `v^M e^{-v/2}` for `v ≥ 1`
  obtain ⟨C₀, hC₀, hpoly⟩ := rpow_mul_exp_neg_half_le (M + 1) (by linarith)
  let C_box : ℝ := 16 * (2 : ℝ) ^ M * Real.exp (M * Real.pi + 1)
  let C_cut : ℝ := 2 * C₀ * Real.exp (M * Real.pi)
  refine ⟨max 1 (C_box + C_cut), le_max_left _ _, ?_⟩
  intro X η B_lin B_const hX L r h2r hη14 hBlin hBconst ξ hξ A_err hAerr g_err
  have hL4 : 4 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 4) hX; rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hX
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  -- Helper: bound `‖Complex.exp (-ξ * Complex.log w)‖` for `r ≤ ‖w‖ ≤ 2 r`
  have hexp_box : ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ ≤ 2 * r →
      ‖Complex.exp (-ξ * Complex.log w)‖ ≤ (2 : ℝ) ^ M * Real.exp (M * Real.pi) * L ^ ξ.re := by
    intro w hw1 hw2
    have hw_pos : 0 < ‖w‖ := hr_pos.trans_le hw1
    rw [Complex.norm_exp]
    have hre : (-ξ * Complex.log w).re = -ξ.re * Real.log ‖w‖ + ξ.im * Complex.arg w := by
      rw [mul_re, neg_re, neg_im, Complex.log_re, Complex.log_im]; ring
    rw [hre, Real.exp_add, show Real.exp (-ξ.re * Real.log ‖w‖) = ‖w‖ ^ (-ξ.re) by
      rw [Real.rpow_def_of_pos hw_pos, mul_comm] ]
    have hpow : ‖w‖ ^ (-ξ.re) ≤ (2 : ℝ) ^ M * L ^ ξ.re := by
      have hr_pow : r ^ (-ξ.re) = L ^ ξ.re := by
        dsimp only [r]; rw [one_div, Real.inv_rpow hL_pos.le, Real.rpow_neg hL_pos.le, inv_inv]
      rcases le_total (-ξ.re) 0 with hle | hle
      · calc ‖w‖ ^ (-ξ.re) ≤ r ^ (-ξ.re) := Real.rpow_le_rpow_of_nonpos hr_pos hw1 hle
          _ = L ^ ξ.re := hr_pow
          _ ≤ (2 : ℝ) ^ M * L ^ ξ.re := by
              have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := Real.one_le_rpow (by norm_num) (by linarith)
              nlinarith [Real.rpow_pos_of_pos hL_pos ξ.re]
      · have hξM : -ξ.re ≤ M := by
          have := Complex.abs_re_le_norm ξ; linarith [(abs_le.mp (this.trans hξ)).1]
        calc ‖w‖ ^ (-ξ.re) ≤ (2 * r) ^ (-ξ.re) := Real.rpow_le_rpow hw_pos.le hw2 hle
          _ = (2 : ℝ) ^ (-ξ.re) * r ^ (-ξ.re) := Real.mul_rpow (by norm_num) hr_pos.le
          _ ≤ (2 : ℝ) ^ M * L ^ ξ.re := by
              rw [hr_pow]
              exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hξM)
                (Real.rpow_pos_of_pos hL_pos _).le
    have him : ξ.im * Complex.arg w ≤ M * Real.pi := by
      calc ξ.im * Complex.arg w ≤ |ξ.im * Complex.arg w| := le_abs_self _
        _ = |ξ.im| * |Complex.arg w| := abs_mul _ _
        _ ≤ M * Real.pi := mul_le_mul ((Complex.abs_im_le_norm ξ).trans hξ) (Complex.abs_arg_le_pi _)
            (abs_nonneg _) (by linarith)
    calc ‖w‖ ^ (-ξ.re) * Real.exp (ξ.im * Complex.arg w)
        ≤ ((2 : ℝ) ^ M * L ^ ξ.re) * Real.exp (M * Real.pi) :=
          mul_le_mul hpow (Real.exp_le_exp.mpr him) (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ M * Real.exp (M * Real.pi) * L ^ ξ.re := by ring
  have hL_pow1 : L ^ ξ.re * r = L ^ (ξ.re - 1) := by
    dsimp only [r]
    rw [one_div, show ξ.re - 1 = ξ.re + (-1) by ring, Real.rpow_add hL_pos, Real.rpow_neg_one]
  have hL_pow2 : L ^ (ξ.re - 1) * r = L ^ (ξ.re - 2) := by
    dsimp only [r]
    rw [one_div, show ξ.re - 2 = (ξ.re - 1) + (-1) by ring, Real.rpow_add hL_pos, Real.rpow_neg_one]
  -- Pointwise bound on box boundary `‖g_err s‖ ≤ B_box`
  let B_box : ℝ := (2 : ℝ) ^ M * Real.exp (M * Real.pi + 1) * X *
    (2 * B_lin * L ^ (ξ.re - 1) + B_const * L ^ ξ.re)
  have hg_box : ∀ s : ℂ, 1 - r ≤ s.re → s.re ≤ 1 + r → |s.im| ≤ r → r ≤ ‖s - 1‖ → ‖g_err s‖ ≤ B_box := by
    intro s hs1 hs2 him hr_le
    have hnorm_le : ‖s - 1‖ ≤ 2 * r := by
      calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
        _ = |s.re - 1| + |s.im| := by simp
        _ ≤ r + r := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) him
        _ = 2 * r := by ring
    have hXre : X ^ s.re ≤ Real.exp 1 * X := by
      calc X ^ s.re ≤ X ^ (1 + r) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (4 : ℝ)]) hs2
        _ = X ^ (1 : ℝ) * X ^ r := Real.rpow_add hX_pos 1 r
        _ = X * Real.exp (r * L) := by rw [Real.rpow_one, Real.rpow_def_of_pos hX_pos, mul_comm L r]
        _ = Real.exp 1 * X := by
            have : r * L = 1 := by dsimp only [r]; field_simp [hL_pos.ne']
            rw [this]; ring
    have hA := hAerr s (by linarith) hs2 him
    have hE := hexp_box (s - 1) hr_le hnorm_le
    dsimp only [g_err]
    rw [norm_mul]
    calc ‖Complex.exp (-ξ * Complex.log (s - 1))‖ * ‖A_err s‖
        ≤ ((2 : ℝ) ^ M * Real.exp (M * Real.pi) * L ^ ξ.re) *
            ((B_lin * (2 * r) + B_const) * (Real.exp 1 * X)) := by
          refine mul_le_mul hE ?_ (norm_nonneg _) (by positivity)
          calc ‖A_err s‖ ≤ (B_lin * ‖s - 1‖ + B_const) * X ^ s.re := hA
            _ ≤ (B_lin * (2 * r) + B_const) * (Real.exp 1 * X) :=
                mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hnorm_le hBlin) le_rfl) hXre
                  (Real.rpow_nonneg hX_pos.le _) (by positivity)
      _ = (2 : ℝ) ^ M * (Real.exp (M * Real.pi) * Real.exp 1) * X *
            (2 * B_lin * (L ^ ξ.re * r) + B_const * L ^ ξ.re) := by ring
      _ = B_box := by rw [← Real.exp_add, hL_pow1]
  -- Bound all 5 box integrals
  have hbox_norm : ‖keyholeBox g_err r‖ ≤ 8 * r * B_box := by
    have h1 : ‖∫ x in (1 - r)..(1 + r), g_err ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)‖ ≤ B_box * (2 * r) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - r) (b := 1 + r) (C := B_box)
        (f := fun x : ℝ => g_err ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)) fun x hx => by
          rw [Set.uIoc_of_le (by linarith)] at hx
          refine hg_box _ (by simp; linarith [hx.1]) (by simp [hx.2]) (by simp [abs_of_pos hr_pos]) ?_
          have h' := Complex.abs_im_le_norm (((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1)
          have him : (((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I) - 1).im = -r := by simp
          rw [him, abs_neg, abs_of_pos hr_pos] at h'; exact h'
      rw [show (1 + r) - (1 - r) = 2 * r by ring, abs_of_pos (by linarith)] at h; exact h
    have h2 : ‖∫ y in (-r)..r, g_err (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B_box * (2 * r) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := B_box)
        (f := fun y : ℝ => g_err (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          refine hg_box _ (by simp; linarith) (by simp) (by simp; exact abs_le.mpr ⟨hy.1.le, hy.2⟩) ?_
          have h' := Complex.abs_re_le_norm ((((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)
          have hre : ((((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re = r := by simp
          rw [hre, abs_of_pos hr_pos] at h'; exact h'
      rw [show r - -r = 2 * r by ring, abs_of_pos (by linarith)] at h; exact h
    have h3 : ‖∫ x in (1 - r)..(1 + r), g_err ((x : ℂ) + (r : ℂ) * Complex.I)‖ ≤ B_box * (2 * r) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - r) (b := 1 + r) (C := B_box)
        (f := fun x : ℝ => g_err ((x : ℂ) + (r : ℂ) * Complex.I)) fun x hx => by
          rw [Set.uIoc_of_le (by linarith)] at hx
          refine hg_box _ (by simp; linarith [hx.1]) (by simp [hx.2]) (by simp [abs_of_pos hr_pos]) ?_
          have h' := Complex.abs_im_le_norm (((x : ℂ) + (r : ℂ) * Complex.I) - 1)
          have him : (((x : ℂ) + (r : ℂ) * Complex.I) - 1).im = r := by simp
          rw [him, abs_of_pos hr_pos] at h'; exact h'
      rw [show (1 + r) - (1 - r) = 2 * r by ring, abs_of_pos (by linarith)] at h; exact h
    have h4 : ‖∫ y in (0 : ℝ)..r, g_err (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B_box * r := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (C := B_box)
        (f := fun y : ℝ => g_err (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
          rw [Set.uIoc_of_le hr_pos.le] at hy
          refine hg_box _ (by simp) (by simp; linarith) (by simp; exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) ?_
          have h' := Complex.abs_re_le_norm ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)
          have hre : ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re = -r := by simp
          rw [hre, abs_neg, abs_of_pos hr_pos] at h'; exact h'
      rw [sub_zero, abs_of_pos hr_pos] at h; exact h
    have h5 : ‖∫ y in (-r)..(0 : ℝ), g_err (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B_box * r := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := 0) (C := B_box)
        (f := fun y : ℝ => g_err (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          refine hg_box _ (by simp) (by simp; linarith) (by simp; exact abs_le.mpr ⟨hy.1.le, by linarith [hy.2]⟩) ?_
          have h' := Complex.abs_re_le_norm ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)
          have hre : ((((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1).re = -r := by simp
          rw [hre, abs_neg, abs_of_pos hr_pos] at h'; exact h'
      rw [sub_neg_eq_add, zero_add, abs_of_pos hr_pos] at h; exact h
    unfold keyholeBox
    set t1 := ∫ x in (1 - r)..(1 + r), g_err ((x : ℂ) + ((-r : ℝ) : ℂ) * Complex.I)
    set t2 := ∫ y in (-r)..r, g_err (((1 + r : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    set t3 := ∫ x in (1 - r)..(1 + r), g_err ((x : ℂ) + (r : ℂ) * Complex.I)
    set t4 := ∫ y in (0 : ℝ)..r, g_err (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    set t5 := ∫ y in (-r)..(0 : ℝ), g_err (((1 - r : ℝ) : ℂ) + (y : ℂ) * Complex.I)
    have ha : ‖t1 + Complex.I * t2 - t3 - Complex.I * t4 - Complex.I * t5‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := by
      have e1 := norm_sub_le (t1 + Complex.I * t2 - t3 - Complex.I * t4) (Complex.I * t5)
      have e2 := norm_sub_le (t1 + Complex.I * t2 - t3) (Complex.I * t4)
      have e3 := norm_sub_le (t1 + Complex.I * t2) t3
      have e4 := norm_add_le t1 (Complex.I * t2)
      simp only [norm_mul, Complex.norm_I, one_mul] at e1 e2 e4
      linarith
    linarith
  -- Bound the cut integral `keyholeCut A_err ξ η r` by changing to `v = L * u ∈ [1, η * L]`!
  have hcut_norm : ‖keyholeCut A_err ξ η r‖ ≤
      (2 * Real.exp (M * Real.pi)) *
        (2 * C₀ * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1))) := by
    unfold keyholeCut
    rw [norm_mul]
    have hpre : ‖Complex.exp (ξ * (Real.pi * Complex.I)) - Complex.exp (-ξ * (Real.pi * Complex.I))‖ ≤
        2 * Real.exp (M * Real.pi) := by
      have h1 : ‖Complex.exp (ξ * (Real.pi * Complex.I))‖ ≤ Real.exp (M * Real.pi) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        calc (ξ * (Real.pi * Complex.I)).re ≤ ‖ξ * (Real.pi * Complex.I)‖ := Complex.re_le_norm _
          _ = ‖ξ‖ * Real.pi := by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          _ ≤ M * Real.pi := mul_le_mul_of_nonneg_right hξ Real.pi_pos.le
      have h2 : ‖Complex.exp (-ξ * (Real.pi * Complex.I))‖ ≤ Real.exp (M * Real.pi) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        calc (-ξ * (Real.pi * Complex.I)).re ≤ ‖-ξ * (Real.pi * Complex.I)‖ := Complex.re_le_norm _
          _ = ‖ξ‖ * Real.pi := by rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
          _ ≤ M * Real.pi := mul_le_mul_of_nonneg_right hξ Real.pi_pos.le
      exact (norm_sub_le _ _).trans (by linarith)
    -- Pointwise bound on `u ∈ (r, η]` against `(C₀ * X * (B_lin * L^(ξ.re - 1) + B_const * L^ξ.re)) * exp(-L * u / 2)`
    have hcut_int : ‖∫ u in r..η, Complex.exp (-ξ * (Real.log u : ℂ)) * A_err (((1 - u : ℝ) : ℂ))‖ ≤
        2 * C₀ * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1)) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      let dom : ℝ → ℝ := fun u =>
        (C₀ * X * (B_lin * L ^ (ξ.re - 1) + B_const * L ^ ξ.re)) * Real.exp (-L * u / 2)
      have hdom_int : IntegrableOn dom (Set.Ioc r η) := by
        have hcont : Continuous dom := continuous_const.mul ((continuous_const.mul continuous_id |>.div_const 2).rexp)
        exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hpt : ∀ u ∈ Set.Ioc r η, ‖Complex.exp (-ξ * (Real.log u : ℂ)) * A_err (((1 - u : ℝ) : ℂ))‖ ≤ dom u := by
        intro u hu
        have hu_pos : 0 < u := hr_pos.trans hu.1
        set v : ℝ := L * u
        have hv1 : 1 ≤ v := by
          dsimp only [v]
          have : L * r < L * u := mul_lt_mul_of_pos_left hu.1 hL_pos
          rw [show L * r = 1 by dsimp only [r]; field_simp [hL_pos.ne'] ] at this
          exact this.le
        have hA := hAerr (((1 - u : ℝ) : ℂ)) (by simp; linarith [hu.2]) (by simp; linarith) (by simp [hr_pos.le])
        have hdist_u : ‖(((1 - u : ℝ) : ℂ)) - 1‖ = u := by
          rw [show ((1 - u : ℝ) : ℂ) - 1 = -(u : ℂ) by push_cast; ring,
            norm_neg, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
        rw [hdist_u, ofReal_re] at hA
        have hX1u : X ^ (1 - u) = X * Real.exp (-v) := by
          rw [Real.rpow_sub hX_pos, Real.rpow_one, Real.rpow_def_of_pos hX_pos,
            div_eq_mul_inv, ← Real.exp_neg]
        have hu_pow : ‖Complex.exp (-ξ * (Real.log u : ℂ))‖ = L ^ ξ.re * v ^ (-ξ.re) := by
          rw [Complex.norm_exp, show (-ξ * (Real.log u : ℂ)).re = -ξ.re * Real.log u by simp]
          have hu_eq : u = v / L := by dsimp only [v]; field_simp [hL_pos.ne']
          rw [hu_eq, Real.log_div (by linarith) hL_pos.ne', mul_sub, Real.exp_sub,
            Real.rpow_def_of_pos (by linarith : 0 < v), Real.rpow_def_of_pos hL_pos,
            div_eq_mul_inv, ← Real.exp_neg]
          have : -(-ξ.re * Real.log L) = Real.log L * ξ.re := by ring
          rw [this, mul_comm (-ξ.re), mul_comm]
        have hv_m : v ^ (-ξ.re) ≤ v ^ M :=
          Real.rpow_le_rpow_of_exponent_le hv1 (by
            have := Complex.abs_re_le_norm ξ; linarith [(abs_le.mp (this.trans hξ)).1])
        have hpow_comb : v ^ M * v = v ^ (M + 1) := by
          conv_rhs => rw [Real.rpow_add (by linarith : 0 < v), Real.rpow_one]
        have hv_poly1 : v ^ (-ξ.re) * v * Real.exp (-v / 2) ≤ C₀ := by
          calc v ^ (-ξ.re) * v * Real.exp (-v / 2)
              ≤ v ^ M * v * Real.exp (-v / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv_m (by linarith)) (Real.exp_pos _).le
            _ = v ^ (M + 1) * Real.exp (-v / 2) := by rw [hpow_comb]
            _ ≤ C₀ := hpoly v (by linarith)
        have hv_poly0 : v ^ (-ξ.re) * Real.exp (-v / 2) ≤ C₀ := by
          calc v ^ (-ξ.re) * Real.exp (-v / 2)
              ≤ v ^ (M + 1) * Real.exp (-v / 2) :=
                mul_le_mul_of_nonneg_right (hv_m.trans (Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)))
                  (Real.exp_pos _).le
            _ ≤ C₀ := hpoly v (by linarith)
        have hu_eq : u = v * L⁻¹ := by dsimp only [v]; field_simp [hL_pos.ne']
        have hexp_split : Real.exp (-v) = Real.exp (-v / 2) * Real.exp (-v / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hL_inv1 : L ^ ξ.re * L⁻¹ = L ^ (ξ.re - 1) := by
          rw [show ξ.re - 1 = ξ.re + (-1) by ring, Real.rpow_add hL_pos, Real.rpow_neg_one]
        rw [norm_mul, hu_pow]
        dsimp only [dom]
        calc L ^ ξ.re * v ^ (-ξ.re) * ‖A_err (((1 - u : ℝ) : ℂ))‖
            ≤ L ^ ξ.re * v ^ (-ξ.re) * ((B_lin * (v * L⁻¹) + B_const) * (X * Real.exp (-v))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [hX1u] at hA
              exact hA.trans_eq (by rw [hu_eq])
          _ = X * (B_lin * (L ^ ξ.re * L⁻¹) * (v ^ (-ξ.re) * v * Real.exp (-v / 2)) +
                B_const * L ^ ξ.re * (v ^ (-ξ.re) * Real.exp (-v / 2))) * Real.exp (-v / 2) := by
              rw [hexp_split]; ring
          _ ≤ X * (B_lin * L ^ (ξ.re - 1) * C₀ + B_const * L ^ ξ.re * C₀) * Real.exp (-v / 2) := by
              rw [hL_inv1]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left hv_poly1 (by positivity))
                (mul_le_mul_of_nonneg_left hv_poly0 (by positivity))) hX_pos.le) (Real.exp_pos _).le
          _ = (C₀ * X * (B_lin * L ^ (ξ.re - 1) + B_const * L ^ ξ.re)) * Real.exp (-L * u / 2) := by
              dsimp only [v]; ring_nf
      by_cases hint_err : IntegrableOn (fun u : ℝ => Complex.exp (-ξ * (Real.log u : ℂ)) * A_err (((1 - u : ℝ) : ℂ))) (Set.Ioc r η)
      · have h1 := (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hint_err.norm hdom_int measurableSet_Ioc hpt)
        have hdom_eval : (∫ u in Set.Ioc r η, dom u) ≤
            (C₀ * X * (B_lin * L ^ (ξ.re - 1) + B_const * L ^ ξ.re)) * (2 / L) := by
          dsimp only [dom]
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub_ioi : (∫ u in Set.Ioc r η, Real.exp (-L * u / 2)) ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-L * u / 2) := by
            have hi_all : IntegrableOn (fun u : ℝ => Real.exp (-L * u / 2)) (Set.Ioi 0) := by
              have h0 := integrableOn_exp_mul_Ioi (a := -(L / 2)) (by linarith) 0
              have heq : (fun u : ℝ => Real.exp (-(L / 2) * u)) = fun u : ℝ => Real.exp (-L * u / 2) := by
                funext u; congr 1; ring
              rwa [heq] at h0
            exact setIntegral_mono_set hi_all (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
              (Filter.Eventually.of_forall fun u hu => Set.mem_Ioi.mpr (hr_pos.trans hu.1))
          have heval0 : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-L * u / 2)) = 2 / L := by
            have h0 := integral_exp_mul_Ioi (a := -(L / 2)) (by linarith) 0
            have heq : (fun u : ℝ => Real.exp (-(L / 2) * u)) = fun u : ℝ => Real.exp (-L * u / 2) := by
              funext u; congr 1; ring
            rw [← heq, h0]
            simp only [mul_zero, Real.exp_zero]
            field_simp [hL_pos.ne']
          linarith
        have hL_inv1 : L ^ ξ.re * L⁻¹ = L ^ (ξ.re - 1) := by
          rw [show ξ.re - 1 = ξ.re + (-1) by ring, Real.rpow_add hL_pos, Real.rpow_neg_one]
        have hL_inv2 : L ^ (ξ.re - 1) * L⁻¹ = L ^ (ξ.re - 2) := by
          rw [show ξ.re - 2 = (ξ.re - 1) + (-1) by ring, Real.rpow_add hL_pos, Real.rpow_neg_one]
        calc ‖∫ u in Set.Ioc r η, Complex.exp (-ξ * (Real.log u : ℂ)) * A_err (((1 - u : ℝ) : ℂ))‖
            ≤ ∫ u in Set.Ioc r η, dom u := h1
          _ ≤ (C₀ * X * (B_lin * L ^ (ξ.re - 1) + B_const * L ^ ξ.re)) * (2 / L) := hdom_eval
          _ = 2 * C₀ * X * (B_lin * (L ^ (ξ.re - 1) * L⁻¹) + B_const * (L ^ ξ.re * L⁻¹)) := by
                rw [div_eq_mul_inv]; ring
          _ = 2 * C₀ * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1)) := by rw [hL_inv1, hL_inv2]
      · rw [integral_undef hint_err, norm_zero]; positivity
    exact mul_le_mul hpre hcut_int (norm_nonneg _) (by positivity)
  -- Combine `hcut_norm` and `hbox_norm`, dividing by `2 * π ≥ 2`!
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hbox_clean : 8 * r * B_box ≤
      C_box * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1)) := by
    have heq : 8 * r * B_box =
        8 * (2 : ℝ) ^ M * Real.exp (M * Real.pi + 1) * X *
          (2 * B_lin * (L ^ (ξ.re - 1) * r) + B_const * (L ^ ξ.re * r)) := by
      dsimp only [B_box]; ring
    rw [heq, hL_pow1, hL_pow2]
    dsimp only [C_box]
    have hnn : 0 ≤ B_const * L ^ (ξ.re - 1) := by positivity
    have hpref : 0 ≤ (2 : ℝ) ^ M * Real.exp (M * Real.pi + 1) * X := by positivity
    nlinarith
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hL_exp1 : L ^ (ξ.re - 1) = Real.exp ((ξ.re - 1) * Real.log L) := by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  have hL_exp2 : L ^ (ξ.re - 2) = Real.exp ((ξ.re - 2) * Real.log L) := by
    rw [Real.rpow_def_of_pos hL_pos, mul_comm]
  rw [← hL_exp1, ← hL_exp2]
  have hcomb_nn : 0 ≤ X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1)) := by positivity
  calc ‖keyholeCut A_err ξ η r + keyholeBox g_err r‖ / (2 * Real.pi)
      ≤ (‖keyholeCut A_err ξ η r‖ + ‖keyholeBox g_err r‖) / 2 := by
        calc _ ≤ (‖keyholeCut A_err ξ η r‖ + ‖keyholeBox g_err r‖) / (2 * Real.pi) :=
              div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) two_pos (by linarith)
    _ ≤ ((2 * Real.exp (M * Real.pi)) *
            (2 * C₀ * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1))) +
          C_box * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1))) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hcut_norm (hbox_norm.trans hbox_clean)) two_pos.le
    _ = (C_box / 2 + C_cut) * (X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1))) := by
        dsimp only [C_cut]; ring
    _ ≤ (C_box + C_cut) * (X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ hcomb_nn
        have : 0 ≤ C_box := by dsimp only [C_box]; positivity
        linarith
    _ ≤ max 1 (C_box + C_cut) * (X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hcomb_nn
    _ = max 1 (C_box + C_cut) * X * (B_lin * L ^ (ξ.re - 2) + B_const * L ^ (ξ.re - 1)) := by ring


end
end KcOmegaSD
