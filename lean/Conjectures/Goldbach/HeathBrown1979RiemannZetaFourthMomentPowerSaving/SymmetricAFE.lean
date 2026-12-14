import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Instances.Complex
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.RiemannZetaSmoothedFunctionalEquation
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisVerticalLineShift
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletSeriesOperations

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter
open scoped Topology
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.DirichletSeries

noncomputable section

def xiFac (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * Complex.Gammaℝ s

def G4 (t : ℝ) (w : ℂ) : ℂ :=
  (xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) ^ 2 *
    xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) ^ 2) /
  (xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
    xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) ^ 2)

def V4 (c t x : ℝ) : ℂ :=
  (1 / ((2 * Real.pi : ℝ) : ℂ)) *
    ∫ v : ℝ,
      G4 t ((c : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
        ((c : ℂ) + (v : ℂ) * Complex.I)

def V0 (c t x : ℝ) : ℂ :=
  (1 / ((2 * Real.pi : ℝ) : ℂ)) *
    ∫ v : ℝ,
      (((t / (2 * Real.pi) : ℝ) : ℂ) ^ (2 * ((c : ℂ) + (v : ℂ) * Complex.I))) *
        Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
        ((c : ℂ) + (v : ℂ) * Complex.I)

def diagSum (t : ℝ) : ℝ :=
  2 * (∑' n : ℕ, if n = 0 then (0 : ℂ) else
    ((((n.divisors.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) * V4 1 t ((n * n : ℕ) : ℝ))).re

def offDiagTerm (t : ℝ) (m h : ℕ) : ℂ :=
  ((m.divisors.card * (m + h).divisors.card : ℕ) : ℂ) /
    (Real.sqrt ((m * (m + h) : ℕ) : ℝ) : ℂ) *
    (((((m + h : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
    V4 1 t ((m * (m + h) : ℕ) : ℝ)

def offDiagSum (t : ℝ) : ℝ :=
  4 * (∑' h : ℕ, if h = 0 then (0 : ℂ) else
    ∑' m : ℕ, if m = 0 then (0 : ℂ) else offDiagTerm t m h).re

/-! ### Basic properties of `xiFac`, `G4`, and `V4` -/

lemma xiFac_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : xiFac s ≠ 0 := by
  unfold xiFac
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hhalf hs0) hs1') hG

lemma xiFac_conj (s : ℂ) : xiFac (starRingEnd ℂ s) = starRingEnd ℂ (xiFac s) := by
  simp only [xiFac, Complex.Gammaℝ_conj, map_mul, map_sub, map_div₀, map_one, map_ofNat]

lemma xi_eq_xiFac_mul {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = xiFac s * riemannZeta s := by
  rw [xi_eq_formula_of_re_pos hs hs1]
  unfold xiFac Complex.Gammaℝ
  ring

lemma differentiableAt_xiFac {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ xiFac z := by
  have hG : DifferentiableAt ℂ Complex.Gammaℝ z := by
    have hh := (Complex.differentiable_Gammaℝ_inv z).inv
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz))
    change DifferentiableAt ℂ (fun u => (Complex.Gammaℝ u)⁻¹⁻¹) z at hh
    simpa only [inv_inv] using hh
  unfold xiFac
  exact (((differentiableAt_const (1 / 2 : ℂ)).mul differentiableAt_id).mul
    (differentiableAt_id.sub_const 1)).mul hG

lemma G4_conj (t : ℝ) (w : ℂ) : G4 t (starRingEnd ℂ w) = starRingEnd ℂ (G4 t w) := by
  have h1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + starRingEnd ℂ w =
      starRingEnd ℂ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) := by
    apply Complex.ext <;> simp
  have h2 : (1 / 2 : ℂ) - (t : ℂ) * Complex.I + starRingEnd ℂ w =
      starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) := by
    apply Complex.ext <;> simp
  have h3 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I =
      starRingEnd ℂ ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  have h4 : (1 / 2 : ℂ) - (t : ℂ) * Complex.I =
      starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  unfold G4
  have hd : xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
      xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) ^ 2 =
      starRingEnd ℂ (xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
        xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) ^ 2) := by
    rw [map_mul, map_pow, map_pow, ← xiFac_conj, ← xiFac_conj, ← h3, ← h4]
    ring
  rw [h1, h2, xiFac_conj, xiFac_conj]
  conv_lhs => rw [hd]
  simp only [map_div₀, map_mul, map_pow]
  ring

lemma V4_im_eq_zero (c t x : ℝ) (hx : 0 < x) : (V4 c t x).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  unfold V4
  rw [map_mul, map_div₀, map_one, Complex.conj_ofReal]
  congr 1
  rw [← integral_conj]
  let f : ℝ → ℂ := fun v =>
    G4 t ((c : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
      ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
      ((c : ℂ) + (v : ℂ) * Complex.I)
  have hpt : ∀ v : ℝ, starRingEnd ℂ (f v) = f (-v) := by
    intro v
    dsimp only [f]
    have hw : starRingEnd ℂ ((c : ℂ) + (v : ℂ) * Complex.I) =
        (c : ℂ) + ((-v : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hpow : starRingEnd ℂ ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) =
        (x : ℂ) ^ (-((c : ℂ) + ((-v : ℝ) : ℂ) * Complex.I)) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      rw [Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hxC,
        ← Complex.exp_conj, map_mul, map_neg, hw]
      have hlog : starRingEnd ℂ (Complex.log (x : ℂ)) = Complex.log (x : ℂ) := by
        rw [← Complex.ofReal_log hx.le, Complex.conj_ofReal]
      rw [hlog]
    rw [map_div₀, map_mul, map_mul, ← G4_conj, ← Complex.exp_conj, map_pow, hpow, hw]
  change (∫ v : ℝ, starRingEnd ℂ (f v)) = ∫ v : ℝ, f v
  simp_rw [hpt]
  exact MeasureTheory.integral_neg_eq_self f volume

/-! ### Vertical strip bounds for `xiFac` and `G4` -/

private def archEnv (σ t : ℝ) : ℝ :=
  Real.exp (-(Real.pi / 4) * |t|) * |t| ^ (σ / 2 + 3 / 2)

lemma xiFac_vertical_strip_bounds {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ {σ t : ℝ}, σ ∈ Icc σ₁ σ₂ → 2 ≤ |t| →
      b * archEnv σ t ≤ ‖xiFac ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ∧
      ‖xiFac ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * archEnv σ t := by
  obtain ⟨bG, BG, hbG, hbB, hG⟩ := norm_complex_gamma_strip_bounds (σ₁ / 2) (σ₂ / 2)
  have hBG : 0 < BG := hbG.trans_le hbB
  let aMin : ℝ := (1 / 2 : ℝ) * Real.pi ^ (-σ₂ / 2) * (2 : ℝ) ^ (1 / 2 - σ₂ / 2)
  let aMax : ℝ := (1 / 2 : ℝ) * Real.pi ^ (-σ₁ / 2) * (2 : ℝ) ^ (1 / 2 - σ₁ / 2)
  let M : ℝ := (σ₂ + 1) * (max |σ₁ - 1| |σ₂ - 1| + 1)
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < σ₂ + 1 := by linarith
    have h2 : 0 < max |σ₁ - 1| |σ₂ - 1| + 1 := by
      have : 0 ≤ max |σ₁ - 1| |σ₂ - 1| := le_trans (abs_nonneg _) (le_max_left _ _)
      linarith
    exact mul_pos h1 h2
  refine ⟨aMin * bG, aMax * BG * M, by dsimp [aMin]; positivity,
    by dsimp [aMax]; positivity, ?_⟩
  intro σ t hσm ht
  have hσ0 : 0 < σ := lt_of_lt_of_le hσ₁ hσm.1
  have ht0 : 0 < |t| := by linarith
  have ht1 : 1 ≤ |t| := by linarith
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let e : ℝ := σ / 2 - 1 / 2
  have hhalf : z / 2 = ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [z]; push_cast; ring
  have hp : ‖(Real.pi : ℂ) ^ (-z / 2)‖ = Real.pi ^ (-σ / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp [z]
  have hpi_le : Real.pi ^ (-σ₂ / 2) ≤ Real.pi ^ (-σ / 2) ∧
      Real.pi ^ (-σ / 2) ≤ Real.pi ^ (-σ₁ / 2) := by
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact ⟨Real.rpow_le_rpow_of_exponent_le hpi1 (by linarith [hσm.2]),
      Real.rpow_le_rpow_of_exponent_le hpi1 (by linarith [hσm.1])⟩
  have h2_le : (2 : ℝ) ^ (1 / 2 - σ₂ / 2) ≤ (2 : ℝ) ^ (-e) ∧
      (2 : ℝ) ^ (-e) ≤ (2 : ℝ) ^ (1 / 2 - σ₁ / 2) := by
    have h21 : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
    exact ⟨Real.rpow_le_rpow_of_exponent_le h21 (by dsimp [e]; linarith [hσm.2]),
      Real.rpow_le_rpow_of_exponent_le h21 (by dsimp [e]; linarith [hσm.1])⟩
  have hg := hG (σ := σ / 2) (t := t / 2) ⟨by linarith [hσm.1], by linarith [hσm.2]⟩
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have he : Real.exp (-(Real.pi / 2) * |t / 2|) = Real.exp (-(Real.pi / 4) * |t|) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hpow : |t / 2| ^ e = |t| ^ e * (2 : ℝ) ^ (-e) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.div_rpow (abs_nonneg _) (by norm_num), div_eq_mul_inv,
      Real.rpow_neg (by norm_num)]
  change _ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ e ≤ _ ∧
    _ ≤ _ * Real.exp (-(Real.pi / 2) * |t / 2|) * |t / 2| ^ e at hg
  rw [he, hpow, ← hhalf] at hg
  have hlz : |t| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have hlm : |t| ≤ ‖z - 1‖ := by simpa [z] using Complex.abs_im_le_norm (z - 1)
  have huz : ‖z‖ ≤ (σ₂ + 1) * |t| := by
    have h := norm_add_le (σ : ℂ) ((t : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσ0] at h
    nlinarith [hσm.2, ht1]
  have hum : ‖z - 1‖ ≤ (max |σ₁ - 1| |σ₂ - 1| + 1) * |t| := by
    have hh : z - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [hh]
    have h := norm_add_le ((σ - 1 : ℝ) : ℂ) ((t : ℂ) * Complex.I)
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    have habs : |σ - 1| ≤ max |σ₁ - 1| |σ₂ - 1| := by
      rw [abs_le]
      constructor
      · have : -(max |σ₁ - 1| |σ₂ - 1|) ≤ -|σ₁ - 1| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (σ₁ - 1), hσm.1]
      · have : |σ₂ - 1| ≤ max |σ₁ - 1| |σ₂ - 1| := le_max_right _ _
        linarith [le_abs_self (σ₂ - 1), hσm.2]
    nlinarith [habs, ht1, abs_nonneg (σ - 1)]
  have henv : archEnv σ t = Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2 := by
    unfold archEnv
    rw [show σ / 2 + 3 / 2 = e + 2 by dsimp [e]; ring, Real.rpow_add ht0, Real.rpow_two]
    ring
  change _ ≤ ‖xiFac z‖ ∧ ‖xiFac z‖ ≤ _
  unfold xiFac Complex.Gammaℝ
  simp only [norm_mul, hp, norm_div, norm_one, Complex.norm_ofNat]
  rw [henv]
  obtain ⟨hgl, hgu⟩ := hg
  have ha1 : aMin ≤ (1 / 2 : ℝ) * Real.pi ^ (-σ / 2) * (2 : ℝ) ^ (-e) := by
    dsimp [aMin]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpi_le.1 (by norm_num)) h2_le.1
      (by positivity) (by positivity)
  have ha2 : (1 / 2 : ℝ) * Real.pi ^ (-σ / 2) * (2 : ℝ) ^ (-e) ≤ aMax := by
    dsimp [aMax]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpi_le.2 (by norm_num)) h2_le.2
      (by positivity) (by positivity)
  constructor
  · have hzz : |t| ^ 2 ≤ ‖z‖ * ‖z - 1‖ := by
      rw [sq]
      exact mul_le_mul hlz hlm (abs_nonneg _) (norm_nonneg _)
    have hstep1 : bG * (Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2) * (2 : ℝ) ^ (-e) ≤
        ‖z‖ * ‖z - 1‖ * ‖Complex.Gamma (z / 2)‖ := by
      have h1 := mul_le_mul hzz hgl (by positivity) (by positivity)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep1
      (show 0 ≤ (1 / 2 : ℝ) * Real.pi ^ (-σ / 2) by positivity)
    have hstep3 : aMin * bG * (Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2) ≤
        ((1 / 2 : ℝ) * Real.pi ^ (-σ / 2) * (2 : ℝ) ^ (-e)) * bG *
          (Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha1 hbG.le) (by positivity)
    linarith
  · have hzz : ‖z‖ * ‖z - 1‖ ≤ M * |t| ^ 2 := by
      dsimp [M]
      have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ
      have h1 := mul_le_mul huz hum (norm_nonneg _) (by positivity)
      linarith
    have hstep1 : ‖z‖ * ‖z - 1‖ * ‖Complex.Gamma (z / 2)‖ ≤
        BG * M * (Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2) * (2 : ℝ) ^ (-e) := by
      have h1 := mul_le_mul hzz hgu (norm_nonneg _) (mul_nonneg hMpos.le (sq_nonneg |t|))
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hstep1
      (show 0 ≤ (1 / 2 : ℝ) * Real.pi ^ (-σ / 2) by positivity)
    have hstep3 : ((1 / 2 : ℝ) * Real.pi ^ (-σ / 2) * (2 : ℝ) ^ (-e)) * BG * M *
        (Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2) ≤
        aMax * BG * M * (Real.exp (-(Real.pi / 4) * |t|) * |t| ^ e * |t| ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha2 hBG.le) hMpos.le)
        (by positivity)
    linarith

lemma xiFac_vertical_strip_upper {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    ∃ B : ℝ, 0 < B ∧ ∀ {σ t : ℝ}, σ ∈ Icc σ₁ σ₂ →
      ‖xiFac ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        B * (Real.exp (-(Real.pi / 4) * |t|) * (1 + |t|) ^ (σ / 2 + 3 / 2)) := by
  obtain ⟨_, B, _, hB, hbounds⟩ := xiFac_vertical_strip_bounds hσ₁ hσ
  let S : Set (ℝ × ℝ) := Icc σ₁ σ₂ ×ˢ Icc (-2 : ℝ) 2
  have hScomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSne : S.Nonempty :=
    (nonempty_Icc.mpr hσ).prod (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2))
  let E : ℝ × ℝ → ℝ := fun p => Real.exp (-(Real.pi / 4) * |p.2|) * (1 + |p.2|) ^ (p.1 / 2 + 3 / 2)
  have hEpos : ∀ p : ℝ × ℝ, 0 < E p := fun p => by dsimp [E]; positivity
  have hEcont : Continuous E := by
    dsimp [E]
    refine Continuous.mul (by fun_prop) ?_
    exact Continuous.rpow (by fun_prop) (by fun_prop) (fun p => Or.inl (by positivity))
  let g : ℝ × ℝ → ℂ := fun p => xiFac ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hgcont : ContinuousOn g S := by
    intro p hp
    have hre : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re := by
      simpa using lt_of_lt_of_le hσ₁ hp.1.1
    have hcomp : ContinuousAt g p :=
      (differentiableAt_xiFac hre).continuousAt.comp (f := fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
        (by fun_prop)
    exact hcomp.continuousWithinAt
  obtain ⟨p₀, _, hmax⟩ := hScomp.exists_isMaxOn hSne
    (hgcont.norm.div hEcont.continuousOn (fun p _ => (hEpos p).ne'))
  refine ⟨max B (‖g p₀‖ / E p₀), lt_of_lt_of_le hB (le_max_left _ _), ?_⟩
  intro σ t hσm
  by_cases ht : 2 ≤ |t|
  · have hu := (hbounds hσm ht).2
    have he : archEnv σ t ≤ E (σ, t) := by
      dsimp only [archEnv, E]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by linarith [hσm.1])
    exact hu.trans (mul_le_mul (le_max_left _ _) he (by dsimp [archEnv]; positivity) (by positivity))
  · have htIcc : t ∈ Icc (-2 : ℝ) 2 := abs_le.mp (le_of_lt (not_le.mp ht))
    have H : ‖g (σ, t)‖ / E (σ, t) ≤ ‖g p₀‖ / E p₀ := hmax (show (σ, t) ∈ S from ⟨hσm, htIcc⟩)
    exact (div_le_iff₀ (hEpos (σ, t))).mp (H.trans (le_max_right _ _))

lemma xiFac_ratio_strip_le {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x u v : ℝ}, 2 ≤ t → x ∈ Icc a b → |u| = t →
      ‖xiFac (((1 / 2 + x : ℝ) : ℂ) + ((u + v : ℝ) : ℂ) * Complex.I)‖ /
        ‖xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C * t ^ (x / 2) * ((1 + |v|) ^ (7 / 4 + b / 2) * Real.exp ((Real.pi / 4) * |v|)) := by
  obtain ⟨b₀, _, hb₀, _, hden⟩ := xiFac_vertical_strip_bounds (σ₁ := 1 / 2) (σ₂ := 1 / 2)
    (by norm_num) le_rfl
  obtain ⟨B, hB, hnum⟩ := xiFac_vertical_strip_upper (σ₁ := 1 / 2 + a) (σ₂ := 1 / 2 + b)
    (by linarith) (by linarith)
  let eb : ℝ := 7 / 4 + b / 2
  have heb0 : 0 ≤ eb := by dsimp [eb]; linarith
  refine ⟨B / b₀ * (2 : ℝ) ^ eb, by positivity, ?_⟩
  intro t x u v ht hx hu
  have ht0 : 0 < t := by linarith
  let ex : ℝ := 7 / 4 + x / 2
  have hex0 : 0 ≤ ex := by dsimp [ex]; linarith [hx.1]
  have hexle : ex ≤ eb := by dsimp [ex, eb]; linarith [hx.2]
  have hn := hnum (σ := 1 / 2 + x) (t := u + v) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd := (hden (σ := 1 / 2) (t := t) ⟨le_rfl, le_rfl⟩
    (by simpa [abs_of_pos ht0] using ht)).1
  change _ ≤ ‖xiFac (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ at hd
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hd
  rw [archEnv, abs_of_pos ht0, show (1 / 2 : ℝ) / 2 + 3 / 2 = 7 / 4 by norm_num] at hd
  rw [show (1 / 2 + x) / 2 + 3 / 2 = ex by dsimp [ex]; ring] at hn
  have habs : 1 + |u + v| ≤ (2 * t) * (1 + |v|) := by
    have h := abs_add_le u v
    rw [hu] at h
    nlinarith [abs_nonneg v, mul_nonneg (by linarith : 0 ≤ 2 * t - 1) (abs_nonneg v)]
  have hpow : (1 + |u + v|) ^ ex ≤ (2 : ℝ) ^ eb * t ^ ex * (1 + |v|) ^ eb := by
    calc (1 + |u + v|) ^ ex
        ≤ ((2 * t) * (1 + |v|)) ^ ex := Real.rpow_le_rpow (by positivity) habs hex0
      _ = (2 : ℝ) ^ ex * t ^ ex * (1 + |v|) ^ ex := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) ht0.le]
      _ ≤ (2 : ℝ) ^ eb * t ^ ex * (1 + |v|) ^ eb := by
          have h2 : (2 : ℝ) ^ ex ≤ (2 : ℝ) ^ eb :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexle
          have hv : (1 + |v|) ^ ex ≤ (1 + |v|) ^ eb :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) hexle
          exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hv
            (by positivity) (by positivity)
  have hphase : Real.exp (-(Real.pi / 4) * |u + v|) ≤
      Real.exp (-(Real.pi / 4) * t) * Real.exp ((Real.pi / 4) * |v|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := abs_add_le (u + v) (-v)
    rw [add_neg_cancel_right, abs_neg, hu] at h
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)).mpr
  have hcomp := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ B / b₀ * (2 : ℝ) ^ eb * t ^ (x / 2) *
      ((1 + |v|) ^ eb * Real.exp ((Real.pi / 4) * |v|)) by positivity)
  apply hn.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hphase hpow (by positivity) (by positivity)) hB.le)
  apply hcomp.trans_eq'
  rw [show t ^ ex = t ^ (7 / 4 : ℝ) * t ^ (x / 2) by
    dsimp only [ex]; rw [Real.rpow_add ht0]]
  field_simp

lemma norm_G4_exp_strip_le {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t x v : ℝ}, 2 ≤ t → x ∈ Icc a b →
      ‖G4 t ((x : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ ≤
        K * t ^ (2 * x) * Real.exp (-v ^ 2 / 2) := by
  obtain ⟨C, hC, hrat⟩ := xiFac_ratio_strip_le ha hab
  let eb : ℝ := 7 / 4 + b / 2
  have heb0 : 0 ≤ eb := by dsimp [eb]; linarith
  let A : ℝ := 4 * eb + Real.pi
  let M2 : ℝ := max (a ^ 2) (b ^ 2)
  refine ⟨C ^ 4 * Real.exp (M2 + A ^ 2 / 2), by positivity, ?_⟩
  intro t x v ht hx
  have ht0 : 0 < t := by linarith
  let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let z' : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  let w : ℂ := (x : ℂ) + (v : ℂ) * Complex.I
  have hznorm : ‖xiFac z'‖ = ‖xiFac z‖ := by
    have hconj : z' = starRingEnd ℂ z := by apply Complex.ext <;> simp [z, z']
    rw [hconj, xiFac_conj, norm_conj]
  have h1 : z + w = ((1 / 2 + x : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I := by
    dsimp [z, w]; push_cast; ring
  have h2 : z' + w = ((1 / 2 + x : ℝ) : ℂ) + ((-t + v : ℝ) : ℂ) * Complex.I := by
    dsimp [z', w]; push_cast; ring
  have hr1 := hrat ht hx (u := t) (v := v) (abs_of_pos ht0)
  have hr2 := hrat ht hx (u := -t) (v := v) (by rw [abs_neg, abs_of_pos ht0])
  rw [← h1] at hr1
  rw [← h2] at hr2
  have hpow : (1 + |v|) ^ eb ≤ Real.exp (eb * |v|) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |v|)
    nlinarith [mul_nonneg heb0 (show 0 ≤ |v| - Real.log (1 + |v|) by linarith)]
  have hb1 : ‖xiFac (z + w)‖ / ‖xiFac z‖ ≤ C * t ^ (x / 2) * Real.exp ((eb + Real.pi / 4) * |v|) := by
    apply hr1.trans
    rw [add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
  have hb2 : ‖xiFac (z' + w)‖ / ‖xiFac z‖ ≤ C * t ^ (x / 2) * Real.exp ((eb + Real.pi / 4) * |v|) := by
    apply hr2.trans
    rw [add_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
  have hx2 : x ^ 2 ≤ M2 := by
    dsimp [M2]
    rcases le_total 0 x with hx0 | hx0
    · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
  have hre : (w ^ 2).re = x ^ 2 - v ^ 2 := by simp [w, pow_two]
  have hG4norm : ‖G4 t w‖ = (‖xiFac (z + w)‖ / ‖xiFac z‖) ^ 2 * (‖xiFac (z' + w)‖ / ‖xiFac z‖) ^ 2 := by
    unfold G4
    change ‖(xiFac (z + w) ^ 2 * xiFac (z' + w) ^ 2) / (xiFac z ^ 2 * xiFac z' ^ 2)‖ = _
    simp only [norm_div, norm_mul, norm_pow, hznorm]
    ring
  have hpow4 : (t ^ (x / 2)) ^ 2 * (t ^ (x / 2)) ^ 2 = t ^ (2 * x) := by
    rw [← pow_add, ← Real.rpow_mul_natCast ht0.le]
    congr 1; ring
  have hprod : ‖G4 t w‖ ≤ C ^ 4 * t ^ (2 * x) * Real.exp (A * |v|) := by
    rw [hG4norm]
    have hs1 := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hb1 2
    have hs2 := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hb2 2
    have hm := mul_le_mul hs1 hs2 (by positivity) (by positivity)
    calc (‖xiFac (z + w)‖ / ‖xiFac z‖) ^ 2 * (‖xiFac (z' + w)‖ / ‖xiFac z‖) ^ 2
        ≤ (C * t ^ (x / 2) * Real.exp ((eb + Real.pi / 4) * |v|)) ^ 2 *
            (C * t ^ (x / 2) * Real.exp ((eb + Real.pi / 4) * |v|)) ^ 2 := hm
      _ = C ^ 4 * ((t ^ (x / 2)) ^ 2 * (t ^ (x / 2)) ^ 2) *
            (Real.exp ((eb + Real.pi / 4) * |v|) ^ 4) := by ring
      _ = C ^ 4 * t ^ (2 * x) * Real.exp (A * |v|) := by
            rw [hpow4, ← Real.exp_nat_mul]
            congr 2; dsimp [A]; push_cast; ring
  have hexp : Real.exp (A * |v|) * Real.exp (w ^ 2).re ≤
      Real.exp (M2 + A ^ 2 / 2) * Real.exp (-v ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hre]
    nlinarith [sq_nonneg (|v| - A), sq_abs v, hx2]
  change ‖G4 t w * Complex.exp (w ^ 2)‖ ≤ _
  rw [norm_mul, Complex.norm_exp]
  calc ‖G4 t w‖ * Real.exp (w ^ 2).re
      ≤ (C ^ 4 * t ^ (2 * x) * Real.exp (A * |v|)) * Real.exp (w ^ 2).re :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = C ^ 4 * t ^ (2 * x) * (Real.exp (A * |v|) * Real.exp (w ^ 2).re) := by ring
    _ ≤ C ^ 4 * t ^ (2 * x) * (Real.exp (M2 + A ^ 2 / 2) * Real.exp (-v ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = C ^ 4 * Real.exp (M2 + A ^ 2 / 2) * t ^ (2 * x) * Real.exp (-v ^ 2 / 2) := by ring

lemma norm_G4_exp_div_le {c : ℝ} (hc : -(1 / 2 : ℝ) < c) (hc0 : c ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t v : ℝ}, 2 ≤ t →
      ‖G4 t ((c : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        K * t ^ (2 * c) * Real.exp (-v ^ 2 / 2) := by
  obtain ⟨K0, hK0, hbd⟩ := norm_G4_exp_strip_le hc le_rfl
  have hca : 0 < |c| := abs_pos.mpr hc0
  refine ⟨K0 / |c|, by positivity, ?_⟩
  intro t v ht
  have hw : |c| ≤ ‖(c : ℂ) + (v : ℂ) * Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((c : ℂ) + (v : ℂ) * Complex.I)
  rw [norm_div]
  calc ‖G4 t ((c : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ /
        ‖(c : ℂ) + (v : ℂ) * Complex.I‖
      ≤ (K0 * t ^ (2 * c) * Real.exp (-v ^ 2 / 2)) / |c| :=
        div_le_div₀ (by positivity) (hbd ht ⟨le_rfl, le_rfl⟩) hca hw
    _ = (K0 / |c|) * t ^ (2 * c) * Real.exp (-v ^ 2 / 2) := by ring

lemma integrable_exp_neg_half_sq : Integrable (fun v : ℝ => Real.exp (-v ^ 2 / 2)) := by
  have h : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun v : ℝ => Real.exp (-v ^ 2 / 2)) = fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    ext v; congr 1; ring
  rw [heq]
  exact h

lemma norm_V4_le {c : ℝ} (hc : -(1 / 2 : ℝ) < c) (hc0 : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x : ℝ}, 2 ≤ t → 0 < x →
      ‖V4 c t x‖ ≤ C * (t ^ 2 / x) ^ c := by
  obtain ⟨K, hK, hbd⟩ := norm_G4_exp_div_le hc hc0
  let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 2)
  have hI0 : 0 < I0 :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
      (by fun_prop) integrable_exp_neg_half_sq (fun v => (Real.exp_pos _).le)
      (x := (0 : ℝ)) (Real.exp_pos _).ne'
  refine ⟨K * I0 / (2 * Real.pi), by positivity, ?_⟩
  intro t x ht hx
  have ht0 : 0 < t := by linarith
  unfold V4
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hint_norm : ‖∫ v : ℝ, G4 t ((c : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
        ((c : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      ∫ v : ℝ, (K * t ^ (2 * c) * x ^ (-c)) * Real.exp (-v ^ 2 / 2) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_exp_neg_half_sq.const_mul _) (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hrearr :
        G4 t ((c : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
          ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) /
          ((c : ℂ) + (v : ℂ) * Complex.I) =
        (G4 t ((c : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((c : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((c : ℂ) + (v : ℂ) * Complex.I)) *
          ((x : ℂ) ^ (-((c : ℂ) + (v : ℂ) * Complex.I))) := by ring
    rw [hrearr, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre_neg : (-((c : ℂ) + (v : ℂ) * Complex.I)).re = -c := by simp
    rw [hre_neg]
    have h1 := mul_le_mul_of_nonneg_right (hbd (v := v) ht) (Real.rpow_nonneg hx.le (-c))
    linarith
  rw [MeasureTheory.integral_const_mul] at hint_norm
  have hpow_eq : t ^ (2 * c) * x ^ (-c) = (t ^ 2 / x) ^ c := by
    rw [Real.div_rpow (sq_nonneg t) hx.le, ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht0.le, Real.rpow_neg hx.le, div_eq_mul_inv]
    congr 2
  calc (1 / (2 * Real.pi)) * ‖∫ v : ℝ, _‖
      ≤ (1 / (2 * Real.pi)) * (K * t ^ (2 * c) * x ^ (-c) * I0) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = (K * I0 / (2 * Real.pi)) * (t ^ (2 * c) * x ^ (-c)) := by ring
    _ = (K * I0 / (2 * Real.pi)) * (t ^ 2 / x) ^ c := by rw [hpow_eq]

lemma differentiableAt_G4 (t : ℝ) {w : ℂ} (hw : -(1 / 2 : ℝ) < w.re) :
    DifferentiableAt ℂ (G4 t) w := by
  have hre1 : 0 < ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w).re := by simp; linarith
  have hre2 : 0 < ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w).re := by simp; linarith
  have hd1 : DifferentiableAt ℂ (fun u => xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + u)) w :=
    (differentiableAt_xiFac hre1).comp w ((differentiableAt_const _).add differentiableAt_id)
  have hd2 : DifferentiableAt ℂ (fun u => xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + u)) w :=
    (differentiableAt_xiFac hre2).comp w ((differentiableAt_const _).add differentiableAt_id)
  have hnum : DifferentiableAt ℂ
      (fun u => xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + u) ^ 2 *
        xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + u) ^ 2) w :=
    (hd1.pow 2).mul (hd2.pow 2)
  exact hnum.div_const _

private lemma V4_eq_of_pos_le {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (hle : c₁ ≤ c₂) {t x : ℝ}
    (ht : 2 ≤ t) (hx : 0 < x) : V4 c₁ t x = V4 c₂ t x := by
  let F : ℂ → ℂ := fun w => G4 t w * Complex.exp (w ^ 2) * (x : ℂ) ^ (-w) / w
  have hFdiff : DifferentiableOn ℂ F {w : ℂ | w.re ∈ Icc c₁ c₂} := by
    intro w hw
    have hw_pos : 0 < w.re := lt_of_lt_of_le h₁ hw.1
    have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw_pos; exact lt_irrefl 0 hw_pos
    have hG4_diff : DifferentiableAt ℂ (fun u => G4 t u) w :=
      differentiableAt_G4 t (by linarith)
    have hexp_diff : DifferentiableAt ℂ (fun u => Complex.exp (u ^ 2)) w :=
      Complex.differentiableAt_exp.comp w (differentiableAt_id.fun_pow 2)
    have hpow_diff : DifferentiableAt ℂ (fun u => (x : ℂ) ^ (-u)) w := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hEq : (fun u : ℂ => (x : ℂ) ^ (-u)) = fun u => Complex.exp (Complex.log (x : ℂ) * (-u)) := by
        ext u; rw [Complex.cpow_def_of_ne_zero hxC]
      rw [hEq]
      exact Complex.differentiableAt_exp.comp w
        ((differentiableAt_const _).fun_mul differentiableAt_id.fun_neg)
    have h12 : DifferentiableAt ℂ (fun u => G4 t u * Complex.exp (u ^ 2)) w :=
      hG4_diff.fun_mul hexp_diff
    have h123 : DifferentiableAt ℂ (fun u => G4 t u * Complex.exp (u ^ 2) * (x : ℂ) ^ (-u)) w :=
      h12.fun_mul hpow_diff
    have hall : DifferentiableAt ℂ F w := h123.fun_div differentiableAt_id hw0
    exact hall.differentiableWithinAt
  obtain ⟨K, hK, hbd⟩ := norm_G4_exp_strip_le (a := c₁) (b := c₂) (by linarith) hle
  let M : ℝ := max (t ^ (2 * c₁)) (t ^ (2 * c₂)) * max (x ^ (-c₁)) (x ^ (-c₂))
  let D : ℝ := 2 * K * M / c₁
  have hD : 0 ≤ D := by dsimp [D, M]; positivity
  have hint : (∫ v : ℝ, F ((c₁ : ℂ) + (v : ℂ) * Complex.I)) =
      ∫ v : ℝ, F ((c₂ : ℂ) + (v : ℂ) * Complex.I) :=
    integral_verticalLine_eq_of_strip (F := F) hle hFdiff hD (fun u hu v => by
      have hu0 : c₁ ≤ ‖(u : ℂ) + (v : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((u : ℂ) + (v : ℂ) * Complex.I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, add_zero,
          sub_self] at this
        exact le_trans hu.1 (le_trans (le_abs_self u) this)
      have htpow : t ^ (2 * u) ≤ max (t ^ (2 * c₁)) (t ^ (2 * c₂)) := by
        have ht1 : (1 : ℝ) ≤ t := by linarith
        exact le_trans (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hu.2])) (le_max_right _ _)
      have hxpow : x ^ (-u) ≤ max (x ^ (-c₁)) (x ^ (-c₂)) := by
        rcases le_total 1 x with hx1 | hx1
        · exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hu.1])) (le_max_left _ _)
        · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hu.2])) (le_max_right _ _)
      have hgauss : Real.exp (-v ^ 2 / 2) ≤ 2 / (1 + v ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := Real.add_one_le_exp (v ^ 2 / 2)
        have h2 : Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have h3 : (1 + v ^ 2) * Real.exp (-v ^ 2 / 2) ≤ 2 * (Real.exp (v ^ 2 / 2) * Real.exp (-v ^ 2 / 2)) := by
          nlinarith [Real.exp_pos (-v ^ 2 / 2)]
        linarith [mul_comm (Real.exp (v ^ 2 / 2)) (Real.exp (-v ^ 2 / 2))]
      dsimp only [F]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_neg : (-((u : ℂ) + (v : ℂ) * Complex.I)).re = -u := by simp
      rw [hre_neg]
      have hnum_bd := mul_le_mul_of_nonneg_right (hbd (v := v) ht hu) (Real.rpow_nonneg hx.le (-u))
      calc ‖G4 t ((u : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((u : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ *
            x ^ (-u) / ‖(u : ℂ) + (v : ℂ) * Complex.I‖
          ≤ (K * t ^ (2 * u) * Real.exp (-v ^ 2 / 2) * x ^ (-u)) / c₁ :=
            div_le_div₀ (by positivity) hnum_bd h₁ hu0
        _ = (K / c₁) * (t ^ (2 * u) * x ^ (-u)) * Real.exp (-v ^ 2 / 2) := by ring
        _ ≤ (K / c₁) * M * (2 / (1 + v ^ 2)) := by
            dsimp [M]
            have hM : t ^ (2 * u) * x ^ (-u) ≤ max (t ^ (2 * c₁)) (t ^ (2 * c₂)) * max (x ^ (-c₁)) (x ^ (-c₂)) :=
              mul_le_mul htpow hxpow (Real.rpow_nonneg hx.le _) (by positivity)
            have hKM := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ K / c₁)
            exact mul_le_mul hKM hgauss (Real.exp_pos _).le (by positivity)
        _ = D / (1 + v ^ 2) := by dsimp [D]; ring)
  unfold V4
  exact congrArg ((1 / ((2 * Real.pi : ℝ) : ℂ)) * ·) hint

lemma V4_eq_of_pos {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) {t x : ℝ}
    (ht : 2 ≤ t) (hx : 0 < x) : V4 c₁ t x = V4 c₂ t x := by
  rcases le_total c₁ c₂ with h | h
  · exact V4_eq_of_pos_le h₁ h ht hx
  · exact (V4_eq_of_pos_le h₂ h ht hx).symm

/-! ### Symmetric approximate functional equation for `‖ζ(1/2 + it)‖^4` -/

private lemma four_xi_gaussian_strip_bound (t : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Icc (-c) c, ∀ v : ℝ,
      ‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((x : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
        xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + ((x : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
        Complex.exp (((x : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ ≤ D / (1 + v ^ 2) := by
  obtain ⟨D₁, hD₁, hb₁⟩ := xi_pow_gaussian_strip_bound ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) 4 hc
  obtain ⟨D₂, hD₂, hb₂⟩ := xi_pow_gaussian_strip_bound ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) 4 hc
  refine ⟨D₁ + D₂, by positivity, ?_⟩
  intro x hx v
  let w : ℂ := (x : ℂ) + (v : ℂ) * Complex.I
  have h1 := hb₁ x hx v
  have h2 := hb₂ x hx v
  have hnorm1 : ‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) ^ 4 * Complex.exp (w ^ 2)‖ =
      ‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w)‖ ^ 4 * Real.exp (w ^ 2).re := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
  have hnorm2 : ‖xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) ^ 4 * Complex.exp (w ^ 2)‖ =
      ‖xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w)‖ ^ 4 * Real.exp (w ^ 2).re := by
    rw [norm_mul, norm_pow, Complex.norm_exp]
  rw [hnorm1] at h1
  rw [hnorm2] at h2
  change ‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w) ^ 2 *
      xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w) ^ 2 * Complex.exp (w ^ 2)‖ ≤ _
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_exp]
  have ham : ‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w)‖ ^ 2 *
      ‖xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w)‖ ^ 2 ≤
      ‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w)‖ ^ 4 +
      ‖xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w)‖ ^ 4 := by
    nlinarith [sq_nonneg (‖xi ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + w)‖ ^ 2 -
      ‖xi ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + w)‖ ^ 2)]
  have hmul := mul_le_mul_of_nonneg_right ham (Real.exp_pos (w ^ 2).re).le
  linarith [add_div D₁ D₂ (1 + v ^ 2)]

lemma norm_zeta_pow_four_eq_contour (t : ℝ) (ht : 2 ≤ t) :
    ((‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 : ℝ) : ℂ) =
      2 * (1 / ((2 * Real.pi : ℝ) : ℂ)) *
        ∫ v : ℝ,
          G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
            Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
            ((1 : ℂ) + (v : ℂ) * Complex.I) *
            (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
              riemannZeta ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2) := by
  let s₁ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let s₂ : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  let F : ℂ → ℂ := fun w => xi (s₁ + w) ^ 2 * xi (s₂ + w) ^ 2 * Complex.exp (w ^ 2)
  have hFdiff : Differentiable ℂ F := by
    have hd1 : Differentiable ℂ (fun w => xi (s₁ + w)) :=
      differentiable_xi.comp ((differentiable_const s₁).fun_add differentiable_id)
    have hd2 : Differentiable ℂ (fun w => xi (s₂ + w)) :=
      differentiable_xi.comp ((differentiable_const s₂).fun_add differentiable_id)
    have hd3 : Differentiable ℂ (fun w => Complex.exp (w ^ 2)) :=
      Complex.differentiable_exp.comp (differentiable_id.fun_pow 2)
    exact ((hd1.fun_pow 2).fun_mul (hd2.fun_pow 2)).fun_mul hd3
  obtain ⟨D, hD, hbd⟩ := four_xi_gaussian_strip_bound t (c := 1) zero_lt_one
  have hvc := verticalCauchyIntegral_add_reflect (F := F) hFdiff (c := 1) zero_lt_one hD hbd
  have heven : ∀ z : ℂ, F (-z) = F z := by
    intro z
    dsimp [F]
    have h1 : 1 - (s₁ + -z) = s₂ + z := by dsimp [s₁, s₂]; ring
    have h2 : 1 - (s₂ + -z) = s₁ + z := by dsimp [s₁, s₂]; ring
    rw [← xi_one_sub (s₁ + -z), ← xi_one_sub (s₂ + -z), h1, h2, neg_sq]
    ring
  simp_rw [heven] at hvc
  have hF0 : F 0 = xi s₁ ^ 2 * xi s₂ ^ 2 := by
    simp [F, zero_pow (by decide : 2 ≠ 0)]
  rw [hF0] at hvc
  set IVC : ℂ := verticalCauchyIntegral F 1 with hIVC_def
  have hs₁_re : 0 < s₁.re := by simp [s₁]
  have hs₂_re : 0 < s₂.re := by simp [s₂]
  have hs₁_ne1 : s₁ ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [s₁] at this
  have hs₂_ne1 : s₂ ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [s₂] at this
  have hD₀ : xiFac s₁ ^ 2 * xiFac s₂ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (xiFac_ne_zero_of_re_pos hs₁_re hs₁_ne1))
      (pow_ne_zero 2 (xiFac_ne_zero_of_re_pos hs₂_re hs₂_ne1))
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hconj : s₂ = starRingEnd ℂ s₁ := by apply Complex.ext <;> simp [s₁, s₂]
  have hzeta_prod : riemannZeta s₁ ^ 2 * riemannZeta s₂ ^ 2 =
      ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ) := by
    rw [hconj, riemannZeta_conj]
    have hmul : riemannZeta s₁ * starRingEnd ℂ (riemannZeta s₁) =
        ((‖riemannZeta s₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc riemannZeta s₁ ^ 2 * starRingEnd ℂ (riemannZeta s₁) ^ 2
        = (riemannZeta s₁ * starRingEnd ℂ (riemannZeta s₁)) ^ 2 := by ring
      _ = (((‖riemannZeta s₁‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by rw [hmul]
      _ = ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have hxi_prod : xi s₁ ^ 2 * xi s₂ ^ 2 =
      (xiFac s₁ ^ 2 * xiFac s₂ ^ 2) * ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ) := by
    rw [xi_eq_xiFac_mul hs₁_re hs₁_ne1, xi_eq_xiFac_mul hs₂_re hs₂_ne1, ← hzeta_prod]
    ring
  have hvc2 : (2 : ℂ) * IVC =
      (((2 * Real.pi : ℝ) : ℂ) * (xiFac s₁ ^ 2 * xiFac s₂ ^ 2)) *
        ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ) := by
    have hvc' : IVC + IVC = 2 * (Real.pi : ℂ) * (xi s₁ ^ 2 * xi s₂ ^ 2) := by
      simpa [hIVC_def] using hvc
    have h2 : (2 : ℂ) * IVC = 2 * (Real.pi : ℂ) * (xi s₁ ^ 2 * xi s₂ ^ 2) := by
      linear_combination hvc'
    rw [h2, hxi_prod]
    push_cast; ring
  have hdiv : ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ) =
      2 * (1 / ((2 * Real.pi : ℝ) : ℂ)) * ((xiFac s₁ ^ 2 * xiFac s₂ ^ 2)⁻¹ * IVC) := by
    calc ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ)
        = (((2 * Real.pi : ℝ) : ℂ) * (xiFac s₁ ^ 2 * xiFac s₂ ^ 2))⁻¹ *
            ((((2 * Real.pi : ℝ) : ℂ) * (xiFac s₁ ^ 2 * xiFac s₂ ^ 2)) *
              ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ)) := by
          rw [inv_mul_cancel_left₀ (mul_ne_zero hpi_ne hD₀)]
      _ = (((2 * Real.pi : ℝ) : ℂ) * (xiFac s₁ ^ 2 * xiFac s₂ ^ 2))⁻¹ * ((2 : ℂ) * IVC) := by
          rw [← hvc2]
      _ = 2 * (1 / ((2 * Real.pi : ℝ) : ℂ)) * ((xiFac s₁ ^ 2 * xiFac s₂ ^ 2)⁻¹ * IVC) := by
          rw [mul_inv]; ring
  have hmain_int : (xiFac s₁ ^ 2 * xiFac s₂ ^ 2)⁻¹ * IVC =
      ∫ v : ℝ,
        G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
          ((1 : ℂ) + (v : ℂ) * Complex.I) *
          (riemannZeta (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
            riemannZeta (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2) := by
    rw [hIVC_def, verticalCauchyIntegral, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [Complex.ofReal_one]
    let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
    have hw1_re : 0 < (s₁ + w).re := by simp [s₁, w]; norm_num
    have hw2_re : 0 < (s₂ + w).re := by simp [s₂, w]; norm_num
    have hw1_ne1 : s₁ + w ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [s₁, w] at this
    have hw2_ne1 : s₂ + w ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [s₂, w] at this
    have hFw : F w = (xiFac (s₁ + w) ^ 2 * xiFac (s₂ + w) ^ 2) *
        (riemannZeta (s₁ + w) ^ 2 * riemannZeta (s₂ + w) ^ 2) * Complex.exp (w ^ 2) := by
      dsimp only [F]
      rw [xi_eq_xiFac_mul hw1_re hw1_ne1, xi_eq_xiFac_mul hw2_re hw2_ne1]
      ring
    have hG4w : G4 t w = (xiFac (s₁ + w) ^ 2 * xiFac (s₂ + w) ^ 2) / (xiFac s₁ ^ 2 * xiFac s₂ ^ 2) := rfl
    change (xiFac s₁ ^ 2 * xiFac s₂ ^ 2)⁻¹ * (F w / w) =
      G4 t w * Complex.exp (w ^ 2) / w * (riemannZeta (s₁ + w) ^ 2 * riemannZeta (s₂ + w) ^ 2)
    rw [hFw, hG4w]
    ring
  rw [hdiv, hmain_int]

private lemma summable_divisors_rpow_three_halves :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n.divisors.card : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hs := (LSeriesSummable_sigma_zero_iff (s := (3 / 2 : ℂ))).mpr (by norm_num)
  have hnorm := hs.norm
  refine hnorm.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte, norm_div, Complex.norm_natCast,
      ArithmeticFunction.sigma_zero_apply,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    congr 2; norm_num

private lemma summable_divisors_sq_div_cube :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ)) := by
  let f : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n.divisors.card : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hf : Summable f := summable_divisors_rpow_three_halves
  have hnonneg : ∀ n : ℕ, 0 ≤ f n := fun n => by dsimp [f]; split_ifs <;> positivity
  obtain ⟨C, hC⟩ := hf.tendsto_atTop_zero.bddAbove_range
  have hsq : Summable (fun n : ℕ => f n * f n) := by
    refine (hf.mul_left C).of_nonneg_of_le (fun n => mul_nonneg (hnonneg n) (hnonneg n)) (fun n => ?_)
    have hle : f n ≤ C := hC ⟨n, rfl⟩
    rw [mul_comm C (f n)]
    exact mul_le_mul_of_nonneg_left hle (hnonneg n)
  refine hsq.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [f]
  · simp only [f, hn, ↓reduceIte]
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_mul_div_comm, ← sq, ← Real.rpow_add hn0]
    norm_num

private lemma continuous_xiFac_line (z₀ : ℂ) (hz : 0 < z₀.re) :
    Continuous (fun u : ℝ => xiFac (z₀ + (u : ℂ) * Complex.I)) := by
  have hlin : Continuous (fun u : ℝ => z₀ + (u : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hre : 0 < (z₀ + (u : ℂ) * Complex.I).re := by simpa using hz
  exact ContinuousAt.comp (g := xiFac) (f := fun v : ℝ => z₀ + (v : ℂ) * Complex.I)
    (differentiableAt_xiFac hre).continuousAt hlin.continuousAt

private lemma continuous_G4_vert (t : ℝ) {c : ℝ} (hc : -(1 / 2 : ℝ) < c) :
    Continuous (fun v : ℝ => G4 t ((c : ℂ) + (v : ℂ) * Complex.I)) := by
  have hlin : Continuous (fun v : ℝ => (c : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hre : -(1 / 2 : ℝ) < ((c : ℂ) + (v : ℂ) * Complex.I).re := by simpa using hc
  exact ContinuousAt.comp (g := G4 t) (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
    (differentiableAt_G4 t hre).continuousAt hlin.continuousAt

private lemma continuous_G4_horiz (v : ℝ) {c : ℝ} (hc : -(1 / 2 : ℝ) < c) :
    Continuous (fun t : ℝ => G4 t ((c : ℂ) + (v : ℂ) * Complex.I)) := by
  have h1 : Continuous (fun t : ℝ => xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((c : ℂ) + (v : ℂ) * Complex.I))) := by
    have heq : (fun t : ℝ => xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((c : ℂ) + (v : ℂ) * Complex.I))) =
        fun t : ℝ => xiFac (((1 / 2 : ℂ) + (c : ℂ) + (v : ℂ) * Complex.I) + (t : ℂ) * Complex.I) := by
      ext t; congr 1; ring
    rw [heq]; exact continuous_xiFac_line _ (by simp; linarith)
  have h2 : Continuous (fun t : ℝ => xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + ((c : ℂ) + (v : ℂ) * Complex.I))) := by
    have heq : (fun t : ℝ => xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + ((c : ℂ) + (v : ℂ) * Complex.I))) =
        fun t : ℝ => xiFac (((1 / 2 : ℂ) + (c : ℂ) + (v : ℂ) * Complex.I) + ((-t : ℝ) : ℂ) * Complex.I) := by
      ext t; congr 1; push_cast; ring
    rw [heq]; exact (continuous_xiFac_line _ (by simp; linarith)).comp continuous_neg
  have h3 : Continuous (fun t : ℝ => xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_xiFac_line (1 / 2 : ℂ) (by simp)
  have h4 : Continuous (fun t : ℝ => xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) := by
    have heq : (fun t : ℝ => xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
        fun t : ℝ => xiFac ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      ext t; congr 1; push_cast; ring
    rw [heq]; exact (continuous_xiFac_line (1 / 2 : ℂ) (by simp)).comp continuous_neg
  have hnum : Continuous (fun t : ℝ =>
      xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((c : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
      xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I + ((c : ℂ) + (v : ℂ) * Complex.I)) ^ 2) :=
    (h1.pow 2).mul (h2.pow 2)
  have hden : Continuous (fun t : ℝ =>
      xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
      xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) ^ 2) :=
    (h3.pow 2).mul (h4.pow 2)
  have hne : ∀ t : ℝ, xiFac ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
      xiFac ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) ^ 2 ≠ 0 := fun t =>
    mul_ne_zero
      (pow_ne_zero 2 (xiFac_ne_zero_of_re_pos (by simp) (fun h => by
        have := congrArg Complex.re h; simp at this)))
      (pow_ne_zero 2 (xiFac_ne_zero_of_re_pos (by simp) (fun h => by
        have := congrArg Complex.re h; simp at this)))
  exact hnum.div hden hne

theorem norm_zeta_pow_four_eq (t : ℝ) (ht : 2 ≤ t) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 = diagSum t + offDiagSum t := by
  let s₁ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  let s₂ : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
  let K : ℝ → ℂ := fun v =>
    (1 / ((2 * Real.pi : ℝ) : ℂ)) *
      (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        ((1 : ℂ) + (v : ℂ) * Complex.I))
  let a : ℕ → ℂ := fun n => (n.divisors.card : ℂ)
  let g : ℕ × ℕ → ℝ → ℂ := fun p v =>
    if p.1 = 0 ∨ p.2 = 0 then 0
    else K v * (a p.1 / (p.1 : ℂ) ^ (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I))) *
      (a p.2 / (p.2 : ℂ) ^ (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I)))
  -- Pointwise norm bound for `K v`
  obtain ⟨CK, hCK, hKbd⟩ := norm_G4_exp_div_le (c := 1) (by norm_num) one_ne_zero
  have hKnorm : ∀ v : ℝ, ‖K v‖ ≤ (CK * t ^ 2 / (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by
    intro v
    dsimp [K]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h1 := hKbd (v := v) ht
    rw [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] at h1
    calc (1 / (2 * Real.pi)) * ‖G4 t _ * Complex.exp _ / _‖
        ≤ (1 / (2 * Real.pi)) * (CK * t ^ 2 * Real.exp (-v ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (CK * t ^ 2 / (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by ring
  let b : ℕ → ℝ := fun n => if n = 0 then 0 else (n.divisors.card : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n => by dsimp [b]; split_ifs <;> positivity
  have hb_sum : Summable b := summable_divisors_rpow_three_halves
  have hprod_sum : Summable (fun p : ℕ × ℕ => b p.1 * b p.2) :=
    hb_sum.mul_of_nonneg hb_sum hb_nonneg hb_nonneg
  -- Norm bound for `g p v`
  have hg_norm : ∀ p : ℕ × ℕ, ∀ v : ℝ,
      ‖g p v‖ ≤ (CK * t ^ 2 / (2 * Real.pi)) * (b p.1 * b p.2) * Real.exp (-v ^ 2 / 2) := by
    intro ⟨m, n⟩ v
    by_cases hmn : m = 0 ∨ n = 0
    · dsimp [g, b]
      simp only [hmn, ↓reduceIte, norm_zero]
      positivity
    · push Not at hmn
      obtain ⟨hm, hn⟩ := hmn
      have hm0 : 0 < m := Nat.pos_of_ne_zero hm
      have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      dsimp [g, b, a]
      simp only [hm, hn, or_self, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos hm0, Complex.norm_natCast_cpow_of_pos hn0]
      have hre1 : (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I)).re = 3 / 2 := by
        simp [s₁]; norm_num
      have hre2 : (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I)).re = 3 / 2 := by
        simp [s₂]; norm_num
      rw [hre1, hre2]
      have h1 := mul_le_mul_of_nonneg_right (hKnorm v) (by positivity :
        0 ≤ ((m.divisors.card : ℝ) / (m : ℝ) ^ (3 / 2 : ℝ)) *
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)))
      linarith
  -- Measurability & integrability of `g p`
  have hw_cont : Continuous (fun v : ℝ => (1 : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hKcont : Continuous K := by
    have h1 : Continuous (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I)) :=
      continuous_G4_vert t (by norm_num)
    have h2 : Continuous (fun v : ℝ => Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)) :=
      Complex.continuous_exp.comp (hw_cont.pow 2)
    have h12 : Continuous (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)) := h1.mul h2
    have hne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
      have := congrArg Complex.re h; simp at this
    exact continuous_const.mul (h12.div hw_cont hne)
  have hg_cont : ∀ p : ℕ × ℕ, Continuous (g p) := by
    intro ⟨m, n⟩
    by_cases hmn : m = 0 ∨ n = 0
    · dsimp [g]; simp [hmn]; exact continuous_const
    · push Not at hmn
      obtain ⟨hm, hn⟩ := hmn
      dsimp [g]
      simp only [hm, hn, or_self, ↓reduceIte]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hc1 : Continuous (fun v : ℝ => (m : ℂ) ^ (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I))) :=
        Continuous.const_cpow (continuous_const.add hw_cont) (Or.inl hmC)
      have hc2 : Continuous (fun v : ℝ => (n : ℂ) ^ (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I))) :=
        Continuous.const_cpow (continuous_const.add hw_cont) (Or.inl hnC)
      exact (hKcont.mul (continuous_const.div hc1 (fun v => Complex.cpow_ne_zero_iff.mpr (Or.inl hmC)))).mul
        (continuous_const.div hc2 (fun v => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)))
  have hg_int : ∀ p : ℕ × ℕ, Integrable (g p) := by
    intro p
    exact (integrable_exp_neg_half_sq.const_mul _).mono' (hg_cont p).aestronglyMeasurable
      (Filter.Eventually.of_forall (hg_norm p))
  -- Summability of `∫ ‖g p v‖`
  let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 2)
  have hI0_nonneg : 0 ≤ I0 := MeasureTheory.integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hsum_int : Summable (fun p : ℕ × ℕ => ∫ v : ℝ, ‖g p v‖) := by
    refine (hprod_sum.mul_left ((CK * t ^ 2 / (2 * Real.pi)) * I0)).of_nonneg_of_le
      (fun p => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)) (fun p => ?_)
    have hle := MeasureTheory.integral_mono (hg_int p).norm (integrable_exp_neg_half_sq.const_mul _)
      (hg_norm p)
    rw [MeasureTheory.integral_const_mul] at hle
    linarith
  -- Pointwise `∑' p, g p v = K v * ζ(s₁ + 1 + iv)^2 * ζ(s₂ + 1 + iv)^2`
  have hpt_sum : ∀ v : ℝ,
      ∑' p : ℕ × ℕ, g p v =
        K v * (riemannZeta (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
          riemannZeta (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2) := by
    intro v
    let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
    have h1re : 1 < (s₁ + w).re := by simp [s₁, w]
    have h2re : 1 < (s₂ + w).re := by simp [s₂, w]
    have hL1 : LSeries a (s₁ + w) = riemannZeta (s₁ + w) ^ 2 := LSeries_card_divisors_eq h1re
    have hL2 : LSeries a (s₂ + w) = riemannZeta (s₂ + w) ^ 2 := LSeries_card_divisors_eq h2re
    have hs1 : Summable (fun m => ‖LSeries.term a (s₁ + w) m‖) := by
      have h := (LSeriesSummable_sigma_zero_iff (s := s₁ + w)).mpr h1re
      refine h.norm.congr fun m => ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · simp [LSeries.term_of_ne_zero hm, a, ArithmeticFunction.sigma_zero_apply]
    have hs2 : Summable (fun n => ‖LSeries.term a (s₂ + w) n‖) := by
      have h := (LSeriesSummable_sigma_zero_iff (s := s₂ + w)).mpr h2re
      refine h.norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [LSeries.term_of_ne_zero hn, a, ArithmeticFunction.sigma_zero_apply]
    have hmul_tsum := tsum_mul_tsum_of_summable_norm hs1 hs2
    rw [← hL1, ← hL2, LSeries, LSeries, hmul_tsum, ← tsum_mul_left]
    refine tsum_congr fun ⟨m, n⟩ => ?_
    by_cases hm : m = 0
    · subst hm; simp [g]
    · by_cases hn : n = 0
      · subst hn; simp [g]
      · simp only [g, hm, hn, or_self, ↓reduceIte, LSeries.term_of_ne_zero hm,
          LSeries.term_of_ne_zero hn]
        ring
  -- Swap integral and sum
  have hswap : ∫ v : ℝ, ∑' p : ℕ × ℕ, g p v = ∑' p : ℕ × ℕ, ∫ v : ℝ, g p v :=
    MeasureTheory.integral_tsum (fun p => (hg_cont p).aestronglyMeasurable)
      (by
        have hlt : ∑' p : ℕ × ℕ, ∫⁻ v : ℝ, ‖g p v‖ₑ < ⊤ := by
          have heq : ∀ p : ℕ × ℕ, ∫⁻ v : ℝ, ‖g p v‖ₑ = ENNReal.ofReal (∫ v : ℝ, ‖g p v‖) := fun p =>
            (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hg_int p)).symm
          simp_rw [heq]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)) hsum_int]
          exact ENNReal.ofReal_lt_top
        exact hlt.ne)
  -- Compute `∫ v, g (m, n) v` explicitly for `m > 0, n > 0`
  let T : ℕ × ℕ → ℂ := fun p => ∫ v : ℝ, g p v
  have hT_eq : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
      T (m, n) =
        ((m.divisors.card * n.divisors.card : ℕ) : ℂ) / (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ) *
          ((((n : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
          V4 1 t ((m * n : ℕ) : ℝ) := by
    intro m n hm hn
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
    have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
    have hmn0 : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by positivity
    dsimp [T, g, K, V4, a]
    simp only [hm, hn, or_self, ↓reduceIte]
    have hfactor : ∀ v : ℝ,
        (1 / ((2 * Real.pi : ℝ) : ℂ)) *
            (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
              Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((1 : ℂ) + (v : ℂ) * Complex.I)) *
            ((m.divisors.card : ℂ) / (m : ℂ) ^ (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I))) *
            ((n.divisors.card : ℂ) / (n : ℂ) ^ (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I))) =
          (((m.divisors.card * n.divisors.card : ℕ) : ℂ) / (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ) *
            ((((n : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (1 / ((2 * Real.pi : ℝ) : ℂ))) *
          (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
            Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
            ((((m * n : ℕ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I))) /
            ((1 : ℂ) + (v : ℂ) * Complex.I)) := by
      intro v
      let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
      have h1 : (m : ℂ) ^ (s₁ + w) =
          (m : ℂ) ^ (1 / 2 : ℂ) * (m : ℂ) ^ ((t : ℂ) * Complex.I) * (m : ℂ) ^ w := by
        rw [Complex.cpow_add _ _ hmC, show s₁ = (1 / 2 : ℂ) + (t : ℂ) * Complex.I from rfl,
          Complex.cpow_add _ _ hmC]
      have h2 : (n : ℂ) ^ (s₂ + w) =
          (n : ℂ) ^ (1 / 2 : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) * (n : ℂ) ^ w := by
        rw [Complex.cpow_add _ _ hnC, show s₂ = (1 / 2 : ℂ) + (-((t : ℂ) * Complex.I)) by
          dsimp [s₂]; ring, Complex.cpow_add _ _ hnC]
      have hsqrt : (m : ℂ) ^ (1 / 2 : ℂ) * (n : ℂ) ^ (1 / 2 : ℂ) =
          (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hm0.le, ← Complex.ofReal_cpow hn0.le,
          ← Complex.ofReal_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
          ← Real.sqrt_mul hm0.le, Nat.cast_mul]
      have hratio : ((((n : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
          ((m : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ (-((t : ℂ) * Complex.I)))⁻¹ := by
        rw [mul_inv, Complex.cpow_neg, inv_inv,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn0 hm0).ne'),
          Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hnC,
          ← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        have hlog : Complex.log (((n : ℝ) / (m : ℝ) : ℝ) : ℂ) =
            Complex.log (n : ℂ) - Complex.log (m : ℂ) := by
          rw [← Complex.ofReal_log (by positivity), Real.log_div hn0.ne' hm0.ne',
            Complex.ofReal_sub, Complex.ofReal_log hn0.le, Complex.ofReal_log hm0.le]
          simp
        rw [hlog]; ring
      have hmn_pow : ((((m * n : ℕ) : ℝ) : ℂ) ^ (-w)) = ((m : ℂ) ^ w * (n : ℂ) ^ w)⁻¹ := by
        rw [Complex.cpow_neg, mul_inv, Nat.cast_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hm0.le hn0.le, mul_inv]
        simp
      have hne_s : (Real.sqrt ((m * n : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hmn0).ne'
      have hne_m1 : (m : ℂ) ^ ((t : ℂ) * Complex.I) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hmC)
      have hne_n1 : (n : ℂ) ^ (-((t : ℂ) * Complex.I)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
      have hne_mw : (m : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hmC)
      have hne_nw : (n : ℂ) ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
      have hne_m2 : (m : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hmC)
      have hne_n2 : (n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
      rw [h1, h2, hratio, hmn_pow, ← hsqrt]
      push_cast
      field_simp [hne_m1, hne_n1, hne_mw, hne_nw, hne_m2, hne_n2]
    simp_rw [hfactor]
    rw [MeasureTheory.integral_const_mul]
    simp only [Complex.ofReal_natCast]
    ring
  have hT_zero : ∀ p : ℕ × ℕ, p.1 = 0 ∨ p.2 = 0 → T p = 0 := by
    intro p hp; dsimp [T, g]; simp [hp]
  have hT_sum : Summable T := by
    refine Summable.of_norm ?_
    exact hsum_int.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => MeasureTheory.norm_integral_le_integral_norm _)
  -- Relate `‖ζ(1/2 + it)‖^4` to `2 * (∑' p, T p).re`
  have hmain : ‖riemannZeta s₁‖ ^ 4 = 2 * (∑' p : ℕ × ℕ, T p).re := by
    have hC := norm_zeta_pow_four_eq_contour t ht
    have hC' : ((‖riemannZeta s₁‖ ^ 4 : ℝ) : ℂ) = 2 * ∑' p : ℕ × ℕ, T p := by
      rw [hC, ← hswap]
      have heq : (1 / ((2 * Real.pi : ℝ) : ℂ)) *
          ∫ v : ℝ, G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
              Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              ((1 : ℂ) + (v : ℂ) * Complex.I) *
              (riemannZeta (s₁ + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2 *
                riemannZeta (s₂ + ((1 : ℂ) + (v : ℂ) * Complex.I)) ^ 2) =
          ∫ v : ℝ, ∑' p : ℕ × ℕ, g p v := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        dsimp only
        rw [hpt_sum v]; dsimp [K]; ring
      rw [mul_assoc, heq]
    have hre := congrArg Complex.re hC'
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] using hre
  -- Split `∑' p : ℕ × ℕ, T p` into `m = n`, `m < n`, `n < m`
  have hT_diag : ∀ n : ℕ, T (n, n) =
      if n = 0 then 0 else ((((n.divisors.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) * V4 1 t ((n * n : ℕ) : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · exact hT_zero (0, 0) (Or.inl rfl)
    · simp only [hn, ↓reduceIte]
      rw [hT_eq n n hn hn]
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [div_self hn0.ne', Complex.ofReal_one, Complex.one_cpow, mul_one]
      have hsq : Real.sqrt ((n * n : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul_self hn0.le]
      rw [hsq]
      push_cast; ring
  have hT_swap : ∀ m h : ℕ, m ≠ 0 → h ≠ 0 →
      T (m, m + h) = offDiagTerm t m h ∧ T (m + h, m) = starRingEnd ℂ (offDiagTerm t m h) := by
    intro m h hm hh
    have hmh : m + h ≠ 0 := by omega
    have h1 : T (m, m + h) = offDiagTerm t m h := by
      rw [hT_eq m (m + h) hm hmh]; rfl
    refine ⟨h1, ?_⟩
    rw [hT_eq (m + h) m hmh hm]
    unfold offDiagTerm
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hmh0 : (0 : ℝ) < ((m + h : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmh)
    have hmn0 : (0 : ℝ) < ((m * (m + h) : ℕ) : ℝ) := by positivity
    have hV4_conj : starRingEnd ℂ (V4 1 t ((m * (m + h) : ℕ) : ℝ)) =
        V4 1 t ((m * (m + h) : ℕ) : ℝ) :=
      Complex.conj_eq_iff_im.mpr (V4_im_eq_zero 1 t _ hmn0)
    have hpow_conj : starRingEnd ℂ (((((m + h : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
        ((((m : ℝ) / ((m + h : ℕ) : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) := by
      have hpos1 : (0 : ℝ) < ((m + h : ℕ) : ℝ) / (m : ℝ) := div_pos hmh0 hm0
      have hpos2 : (0 : ℝ) < (m : ℝ) / ((m + h : ℕ) : ℝ) := div_pos hm0 hmh0
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos1.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos2.ne'),
        ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hpos1.le, Complex.conj_ofReal,
        ← Complex.ofReal_log hpos2.le]
      have hlog : Real.log ((m : ℝ) / ((m + h : ℕ) : ℝ)) = -Real.log (((m + h : ℕ) : ℝ) / (m : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog]; simp
    rw [map_mul, map_mul, map_div₀, map_natCast, Complex.conj_ofReal, hV4_conj, hpow_conj]
    rw [mul_comm (m + h) m, mul_comm (m + h).divisors.card m.divisors.card]
  -- Partition `ℕ × ℕ` via indicators for `p.1 = p.2`, `p.1 < p.2`, `p.2 < p.1`
  let T_eq : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then T p else 0
  let T_lt : ℕ × ℕ → ℂ := fun p => if p.1 < p.2 then T p else 0
  let T_gt : ℕ × ℕ → ℂ := fun p => if p.2 < p.1 then T p else 0
  have hT_norm_sum : Summable (fun p : ℕ × ℕ => ‖T p‖) :=
    hsum_int.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => MeasureTheory.norm_integral_le_integral_norm _)
  have hsum_eq : Summable T_eq := hT_norm_sum.of_norm_bounded (fun p => by
    dsimp [T_eq]; split_ifs <;> simp)
  have hsum_lt : Summable T_lt := hT_norm_sum.of_norm_bounded (fun p => by
    dsimp [T_lt]; split_ifs <;> simp)
  have hsum_gt : Summable T_gt := hT_norm_sum.of_norm_bounded (fun p => by
    dsimp [T_gt]; split_ifs <;> simp)
  have hdecomp : ∀ p : ℕ × ℕ, T p = T_eq p + T_lt p + T_gt p := by
    intro ⟨m, n⟩
    dsimp [T_eq, T_lt, T_gt]
    rcases lt_trichotomy m n with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have htsum_split : ∑' p : ℕ × ℕ, T p = (∑' p, T_eq p) + (∑' p, T_lt p) + (∑' p, T_gt p) := by
    simp_rw [hdecomp]
    rw [(hsum_eq.add hsum_lt).tsum_add hsum_gt, hsum_eq.tsum_add hsum_lt]
  -- Evaluate each piece
  have hpiece_eq : ∑' p : ℕ × ℕ, T_eq p =
      ∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((((n.divisors.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) * V4 1 t ((n * n : ℕ) : ℝ)) := by
    have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => (Prod.mk.inj h).1
    have hsupp : Function.support T_eq ⊆ Set.range (fun n : ℕ => (n, n)) := by
      intro ⟨m, n⟩ hp
      dsimp [T_eq] at hp
      by_cases h : m = n
      · exact ⟨m, by simp [h]⟩
      · simp [h] at hp
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    simp [T_eq, hT_diag]
  let f_off : ℕ × ℕ → ℂ := fun q =>
    if q.1 = 0 ∨ q.2 = 0 then 0 else offDiagTerm t q.2 q.1
  have hsum_off : Summable f_off := by
    let e : ℕ × ℕ → ℕ × ℕ := fun q => (q.2, q.2 + q.1)
    have he_inj : Function.Injective e := by
      intro ⟨h₁, m₁⟩ ⟨h₂, m₂⟩ heq
      have hfst := (Prod.mk.inj heq).1
      have hsnd := (Prod.mk.inj heq).2
      dsimp [e] at hfst hsnd
      exact Prod.ext (by omega) hfst
    refine (hT_norm_sum.comp_injective he_inj).of_norm_bounded (fun ⟨h, m⟩ => ?_)
    dsimp [f_off, e]
    split_ifs with h0
    · simp
    · push Not at h0
      rw [(hT_swap m h h0.2 h0.1).1]
  have hpiece_lt : ∑' p : ℕ × ℕ, T_lt p =
      ∑' h : ℕ, if h = 0 then (0 : ℂ) else ∑' m : ℕ, if m = 0 then (0 : ℂ) else offDiagTerm t m h := by
    let e : ℕ × ℕ → ℕ × ℕ := fun q => (q.2, q.2 + q.1)
    have he_inj : Function.Injective e := by
      intro ⟨h₁, m₁⟩ ⟨h₂, m₂⟩ heq
      have hfst := (Prod.mk.inj heq).1
      have hsnd := (Prod.mk.inj heq).2
      dsimp [e] at hfst hsnd
      exact Prod.ext (by omega) hfst
    have hsupp : Function.support T_lt ⊆ Set.range e := by
      intro ⟨m, n⟩ hp
      dsimp [T_lt] at hp
      by_cases h : m < n
      · exact ⟨(n - m, m), by dsimp [e]; exact Prod.ext rfl (by omega)⟩
      · simp [h] at hp
    rw [← he_inj.tsum_eq hsupp]
    have hcongr : (fun q : ℕ × ℕ => T_lt (e q)) = f_off := by
      ext ⟨h, m⟩
      dsimp [T_lt, e, f_off]
      by_cases hh : h = 0
      · simp [hh]
      · by_cases hm : m = 0
        · simp [hm, hT_zero (0, h) (Or.inl rfl)]
        · have hlt : m < m + h := by omega
          simp [hh, hm, hlt, (hT_swap m h hm hh).1]
    rw [hcongr, hsum_off.tsum_prod]
    refine tsum_congr fun h => ?_
    by_cases hh : h = 0
    · simp [hh, f_off]
    · simp only [hh, ↓reduceIte, f_off, false_or]
  have hpiece_gt : ∑' p : ℕ × ℕ, T_gt p = starRingEnd ℂ (∑' p : ℕ × ℕ, T_lt p) := by
    let sw : ℕ × ℕ ≃ ℕ × ℕ := Equiv.prodComm ℕ ℕ
    rw [← Equiv.tsum_eq sw]
    rw [Complex.conj_tsum]
    refine tsum_congr fun ⟨m, n⟩ => ?_
    dsimp [T_gt, T_lt, sw]
    by_cases hlt : m < n
    · simp only [hlt, ↓reduceIte]
      by_cases hm : m = 0
      · subst hm; simp [hT_zero (n, 0) (Or.inr rfl), hT_zero (0, n) (Or.inl rfl)]
      · have hh : n - m ≠ 0 := by omega
        have hn : n = m + (n - m) := by omega
        rw [hn, (hT_swap m (n - m) hm hh).2, (hT_swap m (n - m) hm hh).1]
    · simp [hlt]
  -- Combine real parts
  rw [hmain, htsum_split, hpiece_gt, hpiece_eq, hpiece_lt]
  unfold diagSum offDiagSum
  simp only [Complex.add_re, Complex.conj_re]
  ring

theorem continuous_norm_zeta_half_pow_four :
    Continuous (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4) := by
  have hc : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ => (1 / 2 : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  exact hc.norm.pow 4

lemma continuousOn_V4_one (x : ℝ) (hx : 0 < x) :
    ContinuousOn (fun t : ℝ => V4 1 t x) (Set.Ici (2 : ℝ)) := by
  intro t₀ ht₀
  have hIcc : ContinuousOn (fun t : ℝ => V4 1 t x) (Set.Icc (2 : ℝ) (t₀ + 1)) := by
    unfold V4
    refine continuousOn_const.mul ?_
    obtain ⟨K, hK, hbd⟩ := norm_G4_exp_div_le (c := 1) (by norm_num) one_ne_zero
    let R : ℝ := t₀ + 1
    have hR0 : 0 < R := by dsimp [R]; linarith [show (2 : ℝ) ≤ t₀ from ht₀]
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun v : ℝ => (K * R ^ 2 / x) * Real.exp (-v ^ 2 / 2)) ?_ ?_
      (integrable_exp_neg_half_sq.const_mul _) ?_
    · intro t ht
      have hw_cont : Continuous (fun v : ℝ => (1 : ℂ) + (v : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h1 : Continuous (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I)) :=
        continuous_G4_vert t (by norm_num)
      have h2 : Continuous (fun v : ℝ => Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)) :=
        Complex.continuous_exp.comp (hw_cont.pow 2)
      have h3 : Continuous (fun v : ℝ => (x : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I))) :=
        Continuous.const_cpow hw_cont.neg (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      have hne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
        have := congrArg Complex.re h; simp at this
      exact (((h1.mul h2).mul h3).div hw_cont hne).aestronglyMeasurable
    · intro t ht
      refine Filter.Eventually.of_forall fun v => ?_
      simp only [Complex.ofReal_one]
      have hrearr :
          G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
            Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
            ((x : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I))) /
            ((1 : ℂ) + (v : ℂ) * Complex.I) =
          (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
            Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
            ((1 : ℂ) + (v : ℂ) * Complex.I)) *
            ((x : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I))) := by ring
      rw [hrearr, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_neg : (-((1 : ℂ) + (v : ℂ) * Complex.I)).re = -1 := by simp
      rw [hre_neg, Real.rpow_neg_one]
      have h1 := hbd (v := v) ht.1
      simp only [Complex.ofReal_one, show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] at h1
      have htR : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2]
      calc ‖G4 t _ * Complex.exp _ / _‖ * x⁻¹
          ≤ (K * t ^ 2 * Real.exp (-v ^ 2 / 2)) * x⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hx.le)
        _ ≤ (K * R ^ 2 * Real.exp (-v ^ 2 / 2)) * x⁻¹ := by
            have h1' := mul_le_mul_of_nonneg_left htR hK.le
            have h2' := mul_le_mul_of_nonneg_right h1' (Real.exp_pos (-v ^ 2 / 2)).le
            exact mul_le_mul_of_nonneg_right h2' (inv_nonneg.mpr hx.le)
        _ = (K * R ^ 2 / x) * Real.exp (-v ^ 2 / 2) := by ring
    · refine Filter.Eventually.of_forall fun v => ?_
      have h1 : ContinuousOn (fun t : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I)) (Set.Icc (2 : ℝ) R) :=
        (continuous_G4_horiz v (by norm_num)).continuousOn
      let c_fac : ℂ := Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) *
        ((x : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I))) / ((1 : ℂ) + (v : ℂ) * Complex.I)
      have h2 : ContinuousOn (fun t : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) * c_fac) (Set.Icc (2 : ℝ) R) :=
        h1.mul continuousOn_const
      refine h2.congr fun t _ => ?_
      simp only [Complex.ofReal_one, c_fac]
      ring
  have hmem : Set.Icc (2 : ℝ) (t₀ + 1) ∈ 𝓝[Set.Ici (2 : ℝ)] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio (t₀ + 1), Iio_mem_nhds (by linarith), ?_⟩
    intro y hy
    exact ⟨hy.2, le_of_lt hy.1⟩
  exact (hIcc t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin hmem

theorem continuousOn_diagSum : ContinuousOn diagSum (Set.Ici (2 : ℝ)) := by
  intro t₀ ht₀
  let R : ℝ := t₀ + 1
  have hIcc : ContinuousOn diagSum (Set.Icc (2 : ℝ) R) := by
    unfold diagSum
    refine continuousOn_const.mul (Complex.continuous_re.comp_continuousOn ?_)
    obtain ⟨CV, hCV, hVbd⟩ := norm_V4_le (c := 1) (by norm_num) one_ne_zero
    let u : ℕ → ℝ := fun n =>
      CV * R ^ 2 * (if n = 0 then 0 else (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ))
    have hu_sum : Summable u := summable_divisors_sq_div_cube.mul_left (CV * R ^ 2)
    refine continuousOn_tsum (u := u) (fun n => ?_) hu_sum (fun n t ht => ?_)
    · by_cases hn : n = 0
      · simp [hn]; exact continuousOn_const
      · simp only [hn, ↓reduceIte]
        have hpos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
        exact continuousOn_const.mul
          ((continuousOn_V4_one _ hpos).mono (fun t ht => ht.1))
    · by_cases hn : n = 0
      · simp [hn, u]
      · simp only [hn, ↓reduceIte, u, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hpos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
        rw [abs_of_nonneg (by positivity)]
        have h1 := hVbd (t := t) (x := ((n * n : ℕ) : ℝ)) ht.1 hpos
        rw [Real.rpow_one] at h1
        have htR : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2]
        have hpow3 : (n : ℝ) * ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (3 : ℝ) := by
          rw [Nat.cast_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        calc (n.divisors.card : ℝ) ^ 2 / (n : ℝ) * ‖V4 1 t ((n * n : ℕ) : ℝ)‖
            ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) * (CV * (t ^ 2 / ((n * n : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) * (CV * (R ^ 2 / ((n * n : ℕ) : ℝ))) := by
              gcongr
          _ = CV * R ^ 2 * ((n.divisors.card : ℝ) ^ 2 / ((n : ℝ) * ((n * n : ℕ) : ℝ))) := by ring
          _ = CV * R ^ 2 * ((n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ)) := by rw [hpow3]
  have hmem : Set.Icc (2 : ℝ) R ∈ 𝓝[Set.Ici (2 : ℝ)] t₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio R, Iio_mem_nhds (by dsimp [R]; linarith), ?_⟩
    intro y hy
    exact ⟨hy.2, le_of_lt hy.1⟩
  exact (hIcc t₀ ⟨ht₀, by dsimp [R]; linarith⟩).mono_of_mem_nhdsWithin hmem

end

end HeathBrown1979

