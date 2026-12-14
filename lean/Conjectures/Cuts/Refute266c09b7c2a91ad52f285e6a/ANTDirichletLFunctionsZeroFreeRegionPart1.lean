import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.Order
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesEulerProduct
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesOperations
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTRiemannZetaFunctionalEquation
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTRiemannZetaPoleAndBounds
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsCharacters
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsCharacterSums
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsFunctionalEquation

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions

section BoundaryAndGrowth

theorem LFunction_ne_zero_on_re_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 ≤ s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ h hs

theorem LFunction_one_ne_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DirichletCharacter.LFunction χ 1 ≠ 0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero hχ

theorem abscissaOfAbsConv_dirichletChar_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ χ n) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ ↦ ?_
  have hσ1 : 1 < σ := hσ
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.2 hσ1
  refine Summable.of_norm_bounded hsum fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, Real.zero_rpow (by linarith : σ ≠ 0)]
  · have hpos : (0 : ℝ) < (n : ℝ) ^ σ :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
    rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.ofReal_re, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (norm_char_le_one χ (n : ZMod q)) hpos.le

private lemma lseries_summable_of_one_lt_re_bound {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s ∧ ‖LSeries f s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hs_ne0 : s.re ≠ 0 := by linarith
  have hsum_nat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s.re)⁻¹) :=
    Real.summable_nat_rpow_inv.2 hs
  have hls : LSeriesSummable f s := by
    refine Summable.of_norm_bounded hsum_nat fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow hs_ne0]
    · have hpos : (0 : ℝ) < (n : ℝ) ^ s.re :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        inv_eq_one_div]
      exact div_le_div_of_nonneg_right (hf n) hpos.le
  have hls_one : LSeriesSummable (1 : ℕ → ℂ) (s.re : ℂ) := by
    refine Summable.of_norm_bounded hsum_nat fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow hs_ne0]
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, inv_eq_one_div]
      simp
  have hnorm : ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ := by
    refine (norm_tsum_le_tsum_norm hls.norm).trans ?_
    refine hls.norm.tsum_le_tsum (fun n ↦ ?_) hls_one.norm
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hpos : (0 : ℝ) < (n : ℝ) ^ s.re :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _
      simp only [LSeries.term_of_ne_zero hn, norm_div,
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re, Pi.one_apply, norm_one]
      exact div_le_div_of_nonneg_right (hf n) hpos.le
  have hzeta_eq : (∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖) =
      ‖riemannZeta (s.re : ℂ)‖ := by
    have hre_term : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n‖ =
        (LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n).re := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, one_div,
          norm_inv, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
        have hcpow : ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        rw [hcpow, ← Complex.ofReal_inv, Complex.ofReal_re]
    simp_rw [hre_term]
    have htsum_re : (∑' n : ℕ, (LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n).re) =
        (LSeries (1 : ℕ → ℂ) (s.re : ℂ)).re := by
      simpa [LSeries] using (Complex.reCLM.map_tsum hls_one).symm
    have hzeta_s : LSeries (1 : ℕ → ℂ) (s.re : ℂ) = riemannZeta (s.re : ℂ) := by
      have h1 : (1 : ℝ) < ((s.re : ℂ)).re := by simpa using hs
      rw [zeta_eq_tsum_one_div_nat_cpow h1, LSeries]
      refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hs_ne0)]
      · simp [LSeries.term_of_ne_zero hn]
    have him0 : (LSeries (1 : ℕ → ℂ) (s.re : ℂ)).im = 0 := by
      have htsum_im : (LSeries (1 : ℕ → ℂ) (s.re : ℂ)).im =
          ∑' n : ℕ, (LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n).im := by
        simpa [LSeries] using Complex.imCLM.map_tsum hls_one
      have hall0 : ∀ n : ℕ, (LSeries.term (1 : ℕ → ℂ) (s.re : ℂ) n).im = 0 := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · have hcpow : ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
          simp [LSeries.term_of_ne_zero hn, hcpow, ← Complex.ofReal_inv]
      simp [htsum_im, hall0]
    have hre_nn : 0 ≤ (LSeries (1 : ℕ → ℂ) (s.re : ℂ)).re := by
      rw [← htsum_re]
      exact tsum_nonneg fun n ↦ by rw [← hre_term n]; exact norm_nonneg _
    have hlim_cast : LSeries (1 : ℕ → ℂ) (s.re : ℂ) =
        ((LSeries (1 : ℕ → ℂ) (s.re : ℂ)).re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [htsum_re, ← hzeta_s]
    conv_rhs => rw [hlim_cast, Complex.norm_real, Real.norm_of_nonneg hre_nn]
  refine ⟨hls, hnorm.trans ?_⟩
  rw [hzeta_eq]
  have hz := AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_le_of_one_lt_re hs 0
  have hz_eq : ((s.re : ℂ) + ((0 : ℝ) : ℂ) * I) = (s.re : ℂ) := by simp
  rw [hz_eq] at hz
  have hfrac : s.re / (s.re - 1) = 1 + 1 / (s.re - 1) := by
    have hne : s.re - 1 ≠ 0 := sub_ne_zero.mpr hs.ne'
    field_simp [hne]
    ring
  linarith [hz]

theorem norm_LFunction_le_one_add_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (lseries_summable_of_one_lt_re_bound (fun n ↦ norm_char_le_one χ (n : ZMod q)) hs).2

theorem norm_inv_LFunction_le_one_add_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(DirichletCharacter.LFunction χ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hmul
  have hinv : (DirichletCharacter.LFunction χ s)⁻¹ =
      LSeries (fun n : ℕ ↦ χ n * ((μ n : ℤ) : ℂ)) s :=
    inv_eq_of_mul_eq_one_right (by simpa [Pi.mul_def] using hmul)
  rw [hinv]
  refine (lseries_summable_of_one_lt_re_bound (fun n ↦ ?_) hs).2
  rw [norm_mul]
  have h1 : ‖χ n‖ ≤ 1 := norm_char_le_one χ (n : ZMod q)
  have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one

theorem norm_LFunction_re_ge_half_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (|s.im| + 2) ^ 2 := by
  have him2 : 1 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
  have him_sq : 1 ≤ (|s.im| + 2) ^ 2 := one_le_pow₀ him2
  by_cases hs2 : s.re ≤ 2
  · have hbd := norm_LFunction_strip_poly_le hχ (by linarith : -(1 / 2 : ℝ) ≤ s.re) hs2
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith
  · push Not at hs2
    have hbd := norm_LFunction_le_one_add_inv χ (by linarith : 1 < s.re)
    have hinv : 1 / (s.re - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h2 : ‖DirichletCharacter.LFunction χ s‖ ≤ 2 := by linarith
    have hq_nn : (0 : ℝ) ≤ q + 48 * (q : ℝ) ^ 2 := by positivity
    calc
      ‖DirichletCharacter.LFunction χ s‖ ≤ 2 := h2
      _ = 2 * 1 := by ring
      _ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (|s.im| + 2) ^ 2 :=
        mul_le_mul (by linarith) him_sq zero_le_one (by positivity)

end BoundaryAndGrowth

section LogDerivAndThreeFourOne

private noncomputable def charHomWithZero {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else χ (n : ℕ)
  map_zero' := rfl
  map_one' := by simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    simp [ha, hb, Nat.cast_mul, map_mul]

private lemma charHomWithZero_apply_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ}
    (hn : n ≠ 0) : charHomWithZero χ n = χ n :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

private lemma charHomWithZero_abscissa_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv (charHomWithZero χ : ℕ → ℂ) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ ↦ ?_
  have hsum := (lseries_summable_of_one_lt_re_bound (f := fun n : ℕ ↦ χ n)
    (fun n ↦ norm_char_le_one χ (n : ZMod q)) (s := (σ : ℂ)) (by simpa using hσ)).1
  refine hsum.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp [LSeries.term_of_ne_zero hn, charHomWithZero_apply_ne_zero χ hn]

theorem neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ χ n * (Λ n : ℂ)) s ∧
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
        LSeries (fun n ↦ χ n * (Λ n : ℂ)) s := by
  have habs : LSeries.abscissaOfAbsConv (charHomWithZero χ : ℕ → ℂ) < s.re := by
    exact_mod_cast (charHomWithZero_abscissa_le_one χ).trans_lt (by exact_mod_cast hs)
  obtain ⟨hsum, heq⟩ :=
    AnalyticNumberTheory.DirichletSeries.LSeries_mul_vonMangoldt_eq_neg_logDeriv
      (charHomWithZero χ) habs
  have hloc : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries (charHomWithZero χ : ℕ → ℂ) := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with w hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw, LSeries, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn, charHomWithZero_apply_ne_zero χ hn]
  have hderiv : deriv (DirichletCharacter.LFunction χ) s =
      deriv (LSeries (charHomWithZero χ : ℕ → ℂ)) s := hloc.deriv_eq
  have hval : DirichletCharacter.LFunction χ s = LSeries (charHomWithZero χ : ℕ → ℂ) s :=
    hloc.eq_of_nhds
  have hterm_eq : ∀ n : ℕ, LSeries.term (fun k ↦ (charHomWithZero χ) k * (Λ k : ℂ)) s n =
      LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn, charHomWithZero_apply_ne_zero χ hn]
  have hsum' : LSeriesSummable (fun n ↦ χ n * (Λ n : ℂ)) s :=
    hsum.congr hterm_eq
  have hl_eq : LSeries (fun n ↦ (charHomWithZero χ) n * (Λ n : ℂ)) s =
      LSeries (fun n ↦ χ n * (Λ n : ℂ)) s := tsum_congr hterm_eq
  refine ⟨hsum', ?_⟩
  rw [hderiv, hval, ← heq, hl_eq]

theorem neg_logDeriv_riemannZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Λ n : ℂ)) s ∧
      -deriv riemannZeta s / riemannZeta s = LSeries (fun n ↦ (Λ n : ℂ)) s := by
  have hmain := neg_logDeriv_LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs
  have hloc : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 s] riemannZeta := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with w hw
    have hw1 : w ≠ 1 := fun h ↦ by subst h; simp at hw
    rw [LFunction_one_eq_mul_riemannZeta hw1]
    simp
  have hderiv : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s =
      deriv riemannZeta s := hloc.deriv_eq
  have hval : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = riemannZeta s :=
    hloc.eq_of_nhds
  rw [hderiv, hval] at hmain
  simpa using hmain

private lemma term_three_four_one_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (_hσ : 1 < σ) (t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re +
        4 * (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re +
        (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow_re : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
  have hterm_zeta : (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re = Λ n * (n : ℝ) ^ (-σ) := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsplit1 : (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    rw [show -((σ : ℂ) + (t : ℂ) * I) = (-(σ : ℂ)) + (-(t : ℂ) * I) by ring,
      Complex.cpow_add _ _ hnc, hpow_re]
  have hsplit2 : (n : ℂ) ^ (-((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) ^ 2 := by
    have h2 : -((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
        (-(σ : ℂ)) + ((-(t : ℂ) * I) + (-(t : ℂ) * I)) := by push_cast; ring
    rw [h2, Complex.cpow_add _ _ hnc, Complex.cpow_add _ _ hnc, hpow_re, sq]
  let u : ℂ := χ n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hterm_chi : (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re =
      Λ n * (n : ℝ) ^ (-σ) * u.re := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hsplit1]
    have heq : χ n * (Λ n : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * u := by
      dsimp only [u]
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul]
  have hterm_chi2 : (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I) n).re =
      Λ n * (n : ℝ) ^ (-σ) * (u ^ 2).re := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hsplit2]
    have hsq : (χ ^ 2) n = (χ n) ^ 2 := by simp [sq]
    have heq : (χ ^ 2) n * (Λ n : ℂ) *
        ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(t : ℂ) * I)) ^ 2) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * (u ^ 2) := by
      rw [hsq]
      dsimp only [u]
      push_cast
      ring
    rw [heq, Complex.re_ofReal_mul]
  rw [hterm_zeta, hterm_chi, hterm_chi2]
  have hfac_nn : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
  have htrig : 0 ≤ 3 + 4 * u.re + (u ^ 2).re := by
    by_cases hcop : Nat.Coprime n q
    · have h1 : ‖χ n‖ = 1 := norm_char_eq_one_of_coprime χ hcop
      have h2 : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
        rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp
      have h2' : ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by simpa [neg_mul] using h2
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_mul, h1, h2, mul_one]
      have hsq_sum : u.re ^ 2 + u.im ^ 2 = 1 := by
        have hns : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
        rw [Complex.normSq_apply, hu, one_pow, ← sq, ← sq] at hns
        exact hns
      have hu2_re : (u ^ 2).re = 2 * u.re ^ 2 - 1 := by
        rw [sq, Complex.mul_re]
        linarith
      rw [hu2_re]
      nlinarith
    · have h0 : χ n = 0 := (char_nat_eq_zero_iff_not_coprime χ n).2 hcop
      simp [u, h0]
  have hcombine : 3 * (Λ n * (n : ℝ) ^ (-σ)) + 4 * (Λ n * (n : ℝ) ^ (-σ) * u.re) +
      Λ n * (n : ℝ) ^ (-σ) * (u ^ 2).re =
      (Λ n * (n : ℝ) ^ (-σ)) * (3 + 4 * u.re + (u ^ 2).re) := by ring
  rw [hcombine]
  exact mul_nonneg hfac_nn htrig

theorem three_four_one_neg_logDeriv_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta σ / riemannZeta σ).re +
        4 * (-deriv (DirichletCharacter.LFunction χ) (σ + t * I) /
          DirichletCharacter.LFunction χ (σ + t * I)).re +
        (-deriv (DirichletCharacter.LFunction (χ ^ 2)) (σ + (2 * t : ℝ) * I) /
          DirichletCharacter.LFunction (χ ^ 2) (σ + (2 * t : ℝ) * I)).re := by
  have h0 := neg_logDeriv_riemannZeta_eq_LSeries (s := (σ : ℂ)) (by simpa using hσ)
  have h1 := neg_logDeriv_LFunction_eq_LSeries χ (s := (σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
  have h2 := neg_logDeriv_LFunction_eq_LSeries (χ ^ 2) (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)
    (by simpa using hσ)
  rw [h0.2, h1.2, h2.2]
  have hs0 : Summable (fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re) :=
    (Complex.reCLM.summable h0.1)
  have hs1 : Summable (fun n ↦ (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re) :=
    (Complex.reCLM.summable h1.1)
  have hs2 : Summable (fun n ↦ (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ))
      (σ + (2 * t : ℝ) * I) n).re) :=
    (Complex.reCLM.summable h2.1)
  have hre0 : (LSeries (fun k ↦ (Λ k : ℂ)) σ).re =
      ∑' n, (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re := by
    simpa [LSeries] using Complex.reCLM.map_tsum h0.1
  have hre1 : (LSeries (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I)).re =
      ∑' n, (LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (σ + t * I) n).re := by
    simpa [LSeries] using Complex.reCLM.map_tsum h1.1
  have hre2 : (LSeries (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I)).re =
      ∑' n, (LSeries.term (fun k ↦ (χ ^ 2) k * (Λ k : ℂ)) (σ + (2 * t : ℝ) * I) n).re := by
    simpa [LSeries] using Complex.reCLM.map_tsum h2.1
  rw [hre0, hre1, hre2, ← hs0.tsum_mul_left 3, ← hs1.tsum_mul_left 4,
    ← (hs0.mul_left 3).tsum_add (hs1.mul_left 4),
    ← ((hs0.mul_left 3).add (hs1.mul_left 4)).tsum_add hs2]
  exact tsum_nonneg fun n ↦ term_three_four_one_nonneg χ hσ t n

end LogDerivAndThreeFourOne

section RealCharactersAndZetaEstimates

private lemma differentiable_conj_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z : ℂ ↦ star (f (star z))) := by
  intro z
  have hfz : HasDerivAt f (deriv f (star z)) (star z) := (hf (star z)).hasDerivAt
  have ho_star : (fun w : ℂ ↦ star (f (star w)) - star (f (star z)) -
      (w - z) • star (deriv f (star z))) =o[𝓝 z] (fun w : ℂ ↦ w - z) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' := Asymptotics.isLittleO_iff.mp hfz.isLittleO hc
    filter_upwards [(continuous_star.continuousAt.tendsto : Tendsto star (𝓝 z) (𝓝 (star z))).eventually hc'] with w hw
    have h1 : ‖star (f (star w)) - star (f (star z)) - (w - z) • star (deriv f (star z))‖ =
        ‖f (star w) - f (star z) - (star w - star z) • deriv f (star z)‖ := by
      rw [show star (f (star w)) - star (f (star z)) - (w - z) • star (deriv f (star z)) =
          star (f (star w) - f (star z) - (star w - star z) • deriv f (star z)) by
        simp [smul_eq_mul, star_sub, star_mul, mul_comm]]
      exact norm_star _
    have h2 : ‖star w - star z‖ = ‖w - z‖ := by
      rw [← star_sub, norm_star]
    rwa [h1, ← h2]
  exact ((hasDerivAt_iff_isLittleO).2 ho_star).differentiableAt

theorem LFunction_conj_of_isReal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal : IsReal χ) (s : ℂ) :
    DirichletCharacter.LFunction χ (star s) = star (DirichletCharacter.LFunction χ s) := by
  have hstar_eq : star χ = χ := (isReal_iff_star_eq χ).mp hreal
  have hf1 : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hf2 : Differentiable ℂ (fun z : ℂ ↦ star (DirichletCharacter.LFunction χ (star z))) :=
    differentiable_conj_conj hf1
  have hagree : ∀ w ∈ {z : ℂ | 1 < z.re},
      DirichletCharacter.LFunction χ w = star (DirichletCharacter.LFunction χ (star w)) := by
    intro w hw
    have hw' : 1 < (star w).re := by simpa using hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw,
      DirichletCharacter.LFunction_eq_LSeries χ hw']
    have hconj : star (∑' n : ℕ, LSeries.term (fun n : ℕ ↦ χ n) (star w) n) =
        ∑' n : ℕ, star (LSeries.term (fun n : ℕ ↦ χ n) (star w) n) := by
      simpa using Complex.conjCLE.map_tsum (f := fun n : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) (star w) n)
    rw [LSeries, LSeries, hconj]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have harg : Complex.arg (n : ℂ) ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn_pos.le]
      exact Real.pi_ne_zero.symm
    have hcpow : star ((n : ℂ) ^ (star w)) = (n : ℂ) ^ w := by
      have hc := Complex.cpow_conj (n : ℂ) (star w) harg
      simpa using hc.symm
    have hchi : star (χ n) = χ n := by
      have := congr_arg (fun ψ : DirichletCharacter ℂ q ↦ ψ n) hstar_eq
      simpa [star_char_apply] using this
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, star_div₀, hchi, hcpow]
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ star (DirichletCharacter.LFunction χ (star z)) := by
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    exact hagree w hw
  have heq := (hf1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf2.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
  simpa using (congr_arg star (heq (Set.mem_univ s))).symm

theorem LFunction_real_im_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal : IsReal χ) (x : ℝ) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  have h := LFunction_conj_of_isReal hχ hreal (x : ℂ)
  have hstar : star (x : ℂ) = (x : ℂ) := by simp
  rw [hstar] at h
  have him := congr_arg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma tsum_inv_sq_ge_two_le :
    (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  have hdom : ∀ k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2 ≤
      1 / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    intro k
    have hk2 : (0 : ℝ) < k + 2 := by positivity
    have hk3 : (0 : ℝ) < k + 3 := by positivity
    rw [one_div_le_one_div (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hsum_tele : HasSum (fun k : ℕ ↦ 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ)) (1 / 2 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ)) =
          1 / 2 - 1 / (N + 2 : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    · intro k
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsum_k3 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2) := by
    have hs : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.2 (by norm_num)
    have hshift := (summable_nat_add_iff 3).2 hs
    refine hshift.congr fun k ↦ ?_
    simp [one_div]
  have hsum_k2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).1 hsum_k3
  have hle_half : (∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [← hsum_tele.tsum_eq]
    refine hsum_k3.tsum_le_tsum (fun k ↦ ?_) hsum_tele.summable
    calc
      (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + 2 : ℝ) * (k + 3 : ℝ)) := hdom k
      _ = 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) := by
          have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
          have hk3 : (k + 3 : ℝ) ≠ 0 := by positivity
          field_simp [hk2, hk3]
          ring
  rw [hsum_k2.tsum_eq_zero_add]
  have hshift_eq : (∑' k : ℕ, (1 : ℝ) / ((k + 1 + 2 : ℕ) : ℝ) ^ 2) =
      ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ 2 := by
    refine tsum_congr fun k ↦ ?_
    rw [show k + 1 + 2 = k + 3 by omega]
  rw [hshift_eq]
  norm_num at hle_half ⊢
  linarith

theorem LFunction_one_pos_of_isReal {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hreal : IsReal χ) :
    0 < (DirichletCharacter.LFunction χ 1).re := by
  have h2_ge : (1 / 4 : ℝ) ≤ (DirichletCharacter.LFunction χ 2).re := by
    have h2_eq := DirichletCharacter.LFunction_eq_LSeries χ (s := (2 : ℂ)) (by norm_num)
    have hsum : LSeriesSummable (fun n : ℕ ↦ χ n) (2 : ℂ) :=
      (lseries_summable_of_one_lt_re_bound (fun n ↦ norm_char_le_one χ (n : ZMod q))
        (by norm_num)).1
    have hsplit : LSeries (fun n : ℕ ↦ χ n) (2 : ℂ) =
        1 + ∑' k : ℕ, LSeries.term (fun n : ℕ ↦ χ n) 2 (k + 2) := by
      rw [LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
      have hsum1 : Summable (fun n : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) 2 (n + 1)) :=
        (summable_nat_add_iff 1).2 hsum
      rw [hsum1.tsum_eq_zero_add]
      have ht1 : LSeries.term (fun n : ℕ ↦ χ n) 2 1 = 1 := by simp [LSeries.term]
      rw [ht1, show (fun k : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) 2 (k + 1 + 1)) =
        fun k : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) 2 (k + 2) by rfl]
    have hsum2 : Summable (fun k : ℕ ↦ LSeries.term (fun n : ℕ ↦ χ n) 2 (k + 2)) :=
      (summable_nat_add_iff 2).2 hsum
    have hsum_bd : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
      have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.2 (by norm_num)
      refine ((summable_nat_add_iff 2).2 hs).congr fun k ↦ ?_
      simp [one_div]
    have htail : ‖∑' k : ℕ, LSeries.term (fun n : ℕ ↦ χ n) 2 (k + 2)‖ ≤ 3 / 4 := by
      refine (norm_tsum_le_tsum_norm hsum2.norm).trans ?_
      refine (hsum2.norm.tsum_le_tsum (fun k ↦ ?_) hsum_bd).trans tsum_inv_sq_ge_two_le
      have hk : k + 2 ≠ 0 := by omega
      rw [LSeries.term_of_ne_zero hk, norm_div,
        show ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ) = (((((k + 2 : ℕ) : ℝ) ^ 2 : ℝ)) : ℂ) by
          norm_cast,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact div_le_div_of_nonneg_right (norm_char_le_one χ _) (sq_nonneg _)
    rw [h2_eq, hsplit, Complex.add_re, Complex.one_re]
    have hre_le : |(∑' k : ℕ, LSeries.term (fun n : ℕ ↦ χ n) 2 (k + 2)).re| ≤ 3 / 4 :=
      (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp hre_le).1]
  by_contra hle
  push Not at hle
  have hne1 : DirichletCharacter.LFunction χ 1 ≠ 0 := LFunction_one_ne_zero hχ
  have him1 : (DirichletCharacter.LFunction χ 1).im = 0 := LFunction_real_im_zero hχ hreal 1
  have h1_lt : (DirichletCharacter.LFunction χ 1).re < 0 := by
    refine lt_of_le_of_ne hle fun hre0 ↦ hne1 ?_
    exact Complex.ext (by simpa using hre0) (by simpa using him1)
  have hcont : ContinuousOn (fun x : ℝ ↦ (DirichletCharacter.LFunction χ (x : ℂ)).re)
      (Set.Icc 1 2) :=
    ((Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
        Complex.continuous_ofReal))).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((DirichletCharacter.LFunction χ (1 : ℂ)).re)
      ((DirichletCharacter.LFunction χ (2 : ℂ)).re) :=
    ⟨by simpa using h1_lt.le, by linarith⟩
  obtain ⟨σ, hσ_mem, hσ_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0_mem
  have hσ_ne : DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 :=
    LFunction_ne_zero_on_re_one χ (by simpa using hσ_mem.1) (Or.inl hχ)
  exact hσ_ne (Complex.ext (by simpa using hσ_zero) (by simpa using LFunction_real_im_zero hχ hreal σ))

noncomputable def zetaOne (s : ℂ) : ℂ :=
  1 + (s - 1) * riemannZeta₀ s

theorem differentiable_zetaOne : Differentiable ℂ zetaOne :=
  (differentiable_const 1).add
    ((differentiable_id.sub_const 1).mul AnalyticNumberTheory.RiemannZeta.differentiable_riemannZeta₀_bridge)

theorem zetaOne_eq_sub_one_mul {s : ℂ} (hs : s ≠ 1) :
    zetaOne s = (s - 1) * riemannZeta s := by
  dsimp only [zetaOne]
  rw [← AnalyticNumberTheory.RiemannZeta.riemannZeta_sub_one_div_eq_riemannZeta₀ hs]
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs']
  ring

@[simp]
theorem zetaOne_one : zetaOne 1 = 1 := by
  simp [zetaOne]

private lemma integral_Ioi_rpow_neg_sub_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ - 1) = 1 / σ := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-σ - 1)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) zero_lt_one
  have htend := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint tendsto_id
  have heval : ∀ᶠ R in atTop, ∫ u in (1 : ℝ)..R, u ^ (-σ - 1) =
      (R ^ (-σ) - 1) / (-σ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 R := by
      rw [Set.uIcc_of_le hR]
      intro hmem
      linarith [hmem.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have hpow_eq : -σ - 1 + 1 = -σ := by ring
    rw [hpow_eq, Real.one_rpow]
  have hlim : Tendsto (fun R : ℝ ↦ (R ^ (-σ) - 1) / (-σ)) atTop (𝓝 (1 / σ)) := by
    have hpow : Tendsto (fun R : ℝ ↦ R ^ (-σ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hσ
    have hsub := hpow.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hdiv := hsub.div_const (-σ)
    have hval : (0 - 1 : ℝ) / (-σ) = 1 / σ := by
      have hne : σ ≠ 0 := hσ.ne'
      field_simp [hne]
      ring
    rwa [hval] at hdiv
  exact tendsto_nhds_unique htend (hlim.congr' (heval.mono fun _ h ↦ h.symm))

theorem riemannZeta_neg_on_Ioo {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (riemannZeta (σ : ℂ)).im = 0 ∧ (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hσ_pos : 0 < σ := hσ.1
  have hσ_lt : σ < 1 := hσ.2
  have hs_pos : (0 : ℝ) < (σ : ℂ).re := by simpa using hσ_pos
  have hs_ne : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ_lt.ne
  rw [AnalyticNumberTheory.RiemannZeta.riemannZeta_eq_eulerMaclaurin_of_re_pos hs_pos hs_ne]
  let f : ℝ → ℝ := fun u ↦
    AnalyticNumberTheory.AnalyticTools.Summation.sawtooth u * u ^ (-σ - 1)
  have hf_eq : ∀ u ∈ Set.Ioi (1 : ℝ),
      (AnalyticNumberTheory.AnalyticTools.Summation.sawtooth u : ℂ) *
        (u : ℂ) ^ (-(σ : ℂ) - 1) = (f u : ℂ) := by
    intro u hu
    have hu1 : (1 : ℝ) < u := Set.mem_Ioi.mp hu
    have hu_pos : (0 : ℝ) < u := by linarith
    have hcp : (u : ℂ) ^ (-(σ : ℂ) - 1) = ((u ^ (-σ - 1) : ℝ) : ℂ) := by
      rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow hu_pos.le]
    dsimp only [f]
    rw [hcp, Complex.ofReal_mul]
  have hdom : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-σ - 1)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) zero_lt_one).const_mul (1 / 2)
  have hsaw_le : ∀ u : ℝ,
      |AnalyticNumberTheory.AnalyticTools.Summation.sawtooth u| ≤ 1 / 2 := by
    intro u
    rw [AnalyticNumberTheory.AnalyticTools.Summation.sawtooth, abs_le]
    constructor <;> linarith [Int.fract_nonneg u, Int.fract_lt_one u]
  have hf_le : ∀ u ∈ Set.Ioi (1 : ℝ), ‖f u‖ ≤ (1 / 2 : ℝ) * u ^ (-σ - 1) := by
    intro u hu
    have hu1 : (1 : ℝ) < u := Set.mem_Ioi.mp hu
    have hu_pos : (0 : ℝ) < u := by linarith
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact mul_le_mul_of_nonneg_right (hsaw_le u) (Real.rpow_nonneg hu_pos.le _)
  have hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-σ - 1)) (Set.Ioi 1) := by
      intro u hu
      have hu1 : (1 : ℝ) < u := Set.mem_Ioi.mp hu
      exact (continuousAt_rpow_const _ _ (Or.inl (by linarith : u ≠ 0))).continuousWithinAt
    have hfl : Measurable (fun u : ℝ ↦ AnalyticNumberTheory.AnalyticTools.Summation.sawtooth u) := by
      have heq : (fun u : ℝ ↦ AnalyticNumberTheory.AnalyticTools.Summation.sawtooth u) =
          fun u ↦ u - (⌊u⌋ : ℝ) - 1 / 2 := by
        ext u
        rw [AnalyticNumberTheory.AnalyticTools.Summation.sawtooth, Int.fract]
      rw [heq]
      exact (measurable_id.sub ((measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp
        Int.measurable_floor)).sub measurable_const
    exact (hfl.aestronglyMeasurable).mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  have hint_f : IntegrableOn f (Set.Ioi 1) :=
    hdom.mono' hf_meas (ae_restrict_of_forall_mem measurableSet_Ioi hf_le)
  have hint_eq : (∫ u in Set.Ioi (1 : ℝ),
      (AnalyticNumberTheory.AnalyticTools.Summation.sawtooth u : ℂ) *
        (u : ℂ) ^ (-(σ : ℂ) - 1)) = ((∫ u in Set.Ioi (1 : ℝ), f u : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf_eq]
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_f
  have hcast : 1 / ((σ : ℂ) - 1) + 1 / 2 -
      (σ : ℂ) * ((∫ u in Set.Ioi (1 : ℝ), f u : ℝ) : ℂ) =
      (((1 / (σ - 1) + 1 / 2 - σ * ∫ u in Set.Ioi (1 : ℝ), f u : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hint_eq, hcast]
  refine ⟨by simp, ?_⟩
  rw [Complex.ofReal_re]
  have hint_abs : |∫ u in Set.Ioi (1 : ℝ), f u| ≤ 1 / (2 * σ) := by
    calc
      |∫ u in Set.Ioi (1 : ℝ), f u| = ‖∫ u in Set.Ioi (1 : ℝ), f u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Set.Ioi (1 : ℝ), ‖f u‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (1 : ℝ), (1 / 2 : ℝ) * u ^ (-σ - 1) :=
        MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (ae_restrict_of_forall_mem measurableSet_Ioi hf_le)
      _ = (1 / 2 : ℝ) * ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ - 1) := MeasureTheory.integral_const_mul _ _
      _ = (1 / 2 : ℝ) * (1 / σ) := by rw [integral_Ioi_rpow_neg_sub_one hσ_pos]
      _ = 1 / (2 * σ) := by ring
  have hint_lo : -(1 / (2 * σ)) ≤ ∫ u in Set.Ioi (1 : ℝ), f u := (abs_le.mp hint_abs).1
  have hmul_le : -(σ * ∫ u in Set.Ioi (1 : ℝ), f u) ≤ 1 / 2 := by
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    calc
      -(σ * ∫ u in Set.Ioi (1 : ℝ), f u) ≤ σ * (1 / (2 * σ)) := by nlinarith
      _ = 1 / 2 := by field_simp [hσ_ne]
  have hfrac : 1 / (σ - 1) + 1 / 2 + 1 / 2 = σ / (σ - 1) := by
    have hne : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ_lt.ne
    field_simp [hne]
    ring
  linarith

theorem norm_zetaOne_re_ge_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → ‖zetaOne s‖ ≤ C * (|s.im| + 3) ^ 2 := by
  let K : Set ℂ := {w : ℂ | 1 / 2 ≤ w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ 2}
  have hK_eq : K = Complex.re ⁻¹' Set.Icc (1 / 2 : ℝ) 2 ∩ Complex.im ⁻¹' Set.Icc (-2 : ℝ) 2 := by
    ext w
    simp [K, abs_le, and_assoc]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨4, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2.1⟩
    calc
      ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 2 + 2 := add_le_add hre hw.2.2
      _ = 4 := by norm_num
  have hK_comp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
  have hK_nonempty : K.Nonempty := ⟨(1 : ℂ), by norm_num, by norm_num, by norm_num⟩
  obtain ⟨w₀, _, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_nonempty
    (differentiable_zetaOne.continuous.norm.continuousOn)
  obtain ⟨C₁, hC₁, hbd₁⟩ := AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_re_ge_one_le
  obtain ⟨C₂, hC₂, hbd₂⟩ :=
    AnalyticNumberTheory.RiemannZeta.norm_riemannZeta_critical_strip_le (ε := 1 / 4) (by norm_num)
  let C : ℝ := max (‖zetaOne w₀‖ + 1) (max C₁ C₂)
  refine ⟨C, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  by_cases him : |s.im| ≤ 2
  · have hsK : s ∈ K := ⟨hs_lo, hs_hi, him⟩
    have h9 : (1 : ℝ) ≤ (|s.im| + 3) ^ 2 := by nlinarith [abs_nonneg s.im]
    calc
      ‖zetaOne s‖ ≤ ‖zetaOne w₀‖ := hw₀_max hsK
      _ ≤ C := le_trans (by linarith) (le_max_left _ _)
      _ = C * 1 := by ring
      _ ≤ C * (|s.im| + 3) ^ 2 := mul_le_mul_of_nonneg_left h9 (by positivity)
  · push Not at him
    have hs1 : s ≠ 1 := fun h ↦ by subst h; norm_num at him
    rw [zetaOne_eq_sub_one_mul hs1, norm_mul]
    have hs_sub : ‖s - 1‖ ≤ |s.im| + 3 := by
      have hre : |s.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
        _ = |s.re - 1| + |s.im| := by simp
        _ ≤ 1 + |s.im| := add_le_add hre le_rfl
        _ ≤ |s.im| + 3 := by linarith
    have hzeta_bd : ‖riemannZeta s‖ ≤ C * (|s.im| + 3) := by
      have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * I := (Complex.re_add_im s).symm
      by_cases hre1 : 1 ≤ s.re
      · have hz : ‖riemannZeta s‖ ≤ C₁ * Real.log (|s.im| + 2) := by
          conv_lhs => rw [hs_eq]
          exact hbd₁ (σ := s.re) (t := s.im) hre1 him.le
        have hlog : Real.log (|s.im| + 2) ≤ |s.im| + 3 := by
          have := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg s.im] : 0 < |s.im| + 2)
          linarith
        calc
          ‖riemannZeta s‖ ≤ C₁ * Real.log (|s.im| + 2) := hz
          _ ≤ C₁ * (|s.im| + 3) := mul_le_mul_of_nonneg_left hlog hC₁.le
          _ ≤ C * (|s.im| + 3) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
              (by linarith [abs_nonneg s.im])
      · push Not at hre1
        have hz : ‖riemannZeta s‖ ≤ C₂ * (|s.im| + 2) ^ ((1 - s.re) / 2 + 1 / 4) := by
          conv_lhs => rw [hs_eq]
          exact hbd₂ (σ := s.re) (t := s.im) ⟨by linarith, hre1.le⟩ (by linarith)
        have hpow_le : (|s.im| + 2) ^ ((1 - s.re) / 2 + 1 / 4) ≤ |s.im| + 3 := by
          have hbase : 1 ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
          have hexp : (1 - s.re) / 2 + 1 / 4 ≤ 1 := by linarith
          calc
            (|s.im| + 2) ^ ((1 - s.re) / 2 + 1 / 4) ≤ (|s.im| + 2) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hbase hexp
            _ = |s.im| + 2 := Real.rpow_one _
            _ ≤ |s.im| + 3 := by linarith
        calc
          ‖riemannZeta s‖ ≤ C₂ * (|s.im| + 2) ^ ((1 - s.re) / 2 + 1 / 4) := hz
          _ ≤ C₂ * (|s.im| + 3) := mul_le_mul_of_nonneg_left hpow_le hC₂.le
          _ ≤ C * (|s.im| + 3) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
              (by linarith [abs_nonneg s.im])
    calc
      ‖s - 1‖ * ‖riemannZeta s‖ ≤ (|s.im| + 3) * (C * (|s.im| + 3)) :=
        mul_le_mul hs_sub hzeta_bd (norm_nonneg _) (by positivity)
      _ = C * (|s.im| + 3) ^ 2 := by ring

theorem neg_logDeriv_riemannZeta_real_le :
    ∃ C_zeta : ℝ, 0 < C_zeta ∧ ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_zeta := by
  have hcomp : IsCompact ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hne : ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2).Nonempty :=
    ⟨(1 : ℂ), 1, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hcont_z : Continuous zetaOne := differentiable_zetaOne.continuous
  have hd_z : Differentiable ℂ (deriv zetaOne) := by
    have ha : AnalyticOnNhd ℂ zetaOne Set.univ :=
      differentiable_zetaOne.differentiableOn.analyticOnNhd isOpen_univ
    exact differentiableOn_univ.mp ha.deriv.differentiableOn
  have hne0 : ∀ z ∈ (Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2, zetaOne z ≠ 0 := by
    rintro _ ⟨σ, hσ, rfl⟩
    rcases eq_or_lt_of_le hσ.1 with rfl | hσ1
    · simp
    · have hne1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
      rw [zetaOne_eq_sub_one_mul hne1]
      refine mul_ne_zero (sub_ne_zero.mpr hne1) ?_
      exact AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ1)
  obtain ⟨z₁, _, hz₁_min⟩ := hcomp.exists_isMinOn hne hcont_z.norm.continuousOn
  obtain ⟨z₂, _, hz₂_max⟩ := hcomp.exists_isMaxOn hne hd_z.continuous.norm.continuousOn
  have hm_pos : 0 < ‖zetaOne z₁‖ :=
    norm_pos_iff.mpr (hne0 z₁ ‹_›)
  let C_zeta : ℝ := (‖deriv zetaOne z₂‖ + 1) / ‖zetaOne z₁‖
  refine ⟨C_zeta, by positivity, fun σ hσ ↦ ?_⟩
  have hσ1 : 1 < σ := hσ.1
  have hσ_mem : (σ : ℂ) ∈ (Complex.ofReal : ℝ → ℂ) '' Set.Icc (1 : ℝ) 2 :=
    ⟨σ, ⟨hσ.1.le, hσ.2⟩, rfl⟩
  have hne_s : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hloc : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z ↦ zetaOne z / (z - 1) := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds hne_s] with z hz
    rw [zetaOne_eq_sub_one_mul hz]
    have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hz']
  have hld_eq : logDeriv riemannZeta (σ : ℂ) = logDeriv (fun z ↦ zetaOne z / (z - 1)) (σ : ℂ) := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  have hdiv_ld : logDeriv (fun z ↦ zetaOne z / (z - 1)) (σ : ℂ) =
      logDeriv zetaOne (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    let lin : ℂ → ℂ := fun z ↦ z - 1
    have h1 : DifferentiableAt ℂ zetaOne (σ : ℂ) := differentiable_zetaOne _
    have h2 : DifferentiableAt ℂ lin (σ : ℂ) := differentiableAt_id.sub_const 1
    have hld := logDeriv_div (f := zetaOne) (g := lin) (σ : ℂ) (hne0 _ hσ_mem)
      (sub_ne_zero.mpr hne_s) h1 h2
    change logDeriv (zetaOne / lin) (σ : ℂ) = _
    simpa [lin, logDeriv_apply] using hld
  have hneg_ld : -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) =
      ((σ : ℂ) - 1)⁻¹ - logDeriv zetaOne (σ : ℂ) := by
    rw [show -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) = -logDeriv riemannZeta (σ : ℂ) by
      simp [logDeriv_apply]; ring, hld_eq, hdiv_ld]
    ring
  have hinv_re : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  have hld_norm : ‖logDeriv zetaOne (σ : ℂ)‖ ≤ C_zeta := by
    rw [logDeriv_apply, norm_div]
    have hnum : ‖deriv zetaOne (σ : ℂ)‖ ≤ ‖deriv zetaOne z₂‖ + 1 :=
      le_trans (hz₂_max hσ_mem) (by linarith)
    have hden : ‖zetaOne z₁‖ ≤ ‖zetaOne (σ : ℂ)‖ := hz₁_min hσ_mem
    exact div_le_div₀ (by positivity) hnum hm_pos hden
  have hld_re : -(logDeriv zetaOne (σ : ℂ)).re ≤ C_zeta :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hld_norm)
  rw [hneg_ld, Complex.sub_re, hinv_re]
  linarith

private lemma logDeriv_eulerFinset_le (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p)
    {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ p ∈ F, (1 - (p : ℂ) ^ (-w))) s ∧
      (∏ p ∈ F, (1 - (p : ℂ) ^ (-s))) ≠ 0 ∧
      ‖logDeriv (fun w : ℂ ↦ ∏ p ∈ F, (1 - (p : ℂ) ^ (-w))) s‖ ≤ ∑ p ∈ F, Real.log p := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨differentiableAt_const 1, by simp, ?_⟩
    simp [logDeriv_const]
  | @insert p F hpF ih =>
    have hp : Nat.Prime p := hF p (Finset.mem_insert_self p F)
    have ih' := ih (fun q hq ↦ hF q (Finset.mem_insert_of_mem hq))
    let fp : ℂ → ℂ := fun w ↦ 1 - (p : ℂ) ^ (-w)
    let PF : ℂ → ℂ := fun w ↦ ∏ q ∈ F, (1 - (q : ℂ) ^ (-w))
    have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hfp_eq : fp = fun w ↦ 1 - Complex.exp (Complex.log (p : ℂ) * (-w)) := by
      ext w
      simp [fp, Complex.cpow_def_of_ne_zero hp_ne0]
    have hfp_deriv : HasDerivAt fp (Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) s := by
      rw [hfp_eq]
      have harg : HasDerivAt (fun w : ℂ ↦ Complex.log (p : ℂ) * (-w)) (-Complex.log (p : ℂ)) s := by
        simpa using (hasDerivAt_id s).neg.const_mul (Complex.log (p : ℂ))
      have hexp := harg.cexp
      have hsub := (hasDerivAt_const s (1 : ℂ)).sub hexp
      convert hsub using 1
      rw [Complex.cpow_def_of_ne_zero hp_ne0]
      ring
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp_two : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hpow_norm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      rw [norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Real.rpow_neg hp_pos.le]
      have hp_le : (2 : ℝ) ≤ (p : ℝ) ^ s.re := by
        calc
          (2 : ℝ) ≤ (p : ℝ) := hp_two
          _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hfp_norm : 1 / 2 ≤ ‖fp s‖ := by
      have hrev : ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ :=
        norm_sub_norm_le 1 ((p : ℂ) ^ (-s))
      rw [norm_one] at hrev
      exact le_trans (by linarith) hrev
    have hfp_ne : fp s ≠ 0 := norm_pos_iff.mp (by linarith)
    have hlog_p : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    have hfp_ld : ‖logDeriv fp s‖ ≤ Real.log p := by
      rw [logDeriv_apply, hfp_deriv.deriv, norm_div, norm_mul, hlog_p, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
      have hnum : Real.log p * ‖(p : ℂ) ^ (-s)‖ ≤ Real.log p * (1 / 2) :=
        mul_le_mul_of_nonneg_left hpow_norm (Real.log_nonneg (by linarith))
      have hquot : (Real.log p * (1 / 2)) / ‖fp s‖ ≤ (Real.log p * (1 / 2)) / (1 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (Real.log_nonneg (by linarith)) (by norm_num))
          (by norm_num) hfp_norm
      have h1 : (Real.log p * (1 / 2)) / (1 / 2 : ℝ) = Real.log p := by ring
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans (hquot.trans_eq h1)
    have hprod_eq : (fun w : ℂ ↦ ∏ q ∈ insert p F, (1 - (q : ℂ) ^ (-w))) =
        fun w : ℂ ↦ fp w * PF w := by
      ext w
      exact Finset.prod_insert hpF
    have hprod_s : (∏ q ∈ insert p F, (1 - (q : ℂ) ^ (-s))) = fp s * PF s :=
      Finset.prod_insert hpF
    rw [hprod_eq, hprod_s]
    refine ⟨hfp_deriv.differentiableAt.mul ih'.1, mul_ne_zero hfp_ne ih'.2.1, ?_⟩
    change ‖logDeriv (fp * PF) s‖ ≤ _
    rw [logDeriv_mul s hfp_ne ih'.2.1 hfp_deriv.differentiableAt ih'.1, Finset.sum_insert hpF]
    exact (norm_add_le _ _).trans (add_le_add hfp_ld ih'.2.2)

theorem norm_logDeriv_LFunction_one_sub_riemannZeta_le {q : ℕ} [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    ‖logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s -
      logDeriv riemannZeta s‖ ≤ Real.log q := by
  let P : ℂ → ℂ := fun w ↦ ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))
  have hP := logDeriv_eulerFinset_le q.primeFactors
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hs
  have hloc : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) =ᶠ[𝓝 s]
      P * riemannZeta := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds hs] with w hw
    have hw1 : w ≠ 1 := fun h ↦ by subst h; simp at hw
    exact LFunction_one_eq_mul_riemannZeta hw1
  have hz_ne : riemannZeta s ≠ 0 :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hs
  have hz_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta (fun h ↦ by subst h; simp at hs)
  have hld_eq : logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s =
      logDeriv (P * riemannZeta) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  rw [hld_eq, logDeriv_mul s hP.2.1 hz_ne hP.1 hz_diff, add_sub_cancel_right]
  have hsum_log : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    have hprod_ne : ∀ p ∈ q.primeFactors, (p : ℝ) ≠ 0 :=
      fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hprod_ne]
    have hdvd : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
    have hle : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≤ q := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hdvd
    have hle' : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
      simpa [Nat.cast_prod] using hle
    have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) := by
      refine Finset.prod_pos fun p hp ↦ ?_
      exact Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log hpos hle'
  exact hP.2.2.trans hsum_log

theorem norm_re_logDeriv_LFunction_le_neg_logDeriv_zeta {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    |((logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re)| ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have hL := neg_logDeriv_LFunction_eq_LSeries χ (s := (σ : ℂ)) (by simpa using hσ)
  have hZ := neg_logDeriv_riemannZeta_eq_LSeries (s := (σ : ℂ)) (by simpa using hσ)
  have hnorm_le : ‖-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
      DirichletCharacter.LFunction χ (σ : ℂ)‖ ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
    rw [hL.2, hZ.2]
    have hre_eq : (LSeries (fun n ↦ (Λ n : ℂ)) σ).re =
        ∑' n : ℕ, (LSeries.term (fun n ↦ (Λ n : ℂ)) σ n).re := by
      simpa [LSeries] using Complex.reCLM.map_tsum hZ.1
    have hsum_re : Summable (fun n ↦ (LSeries.term (fun n ↦ (Λ n : ℂ)) σ n).re) :=
      Complex.reCLM.summable hZ.1
    rw [hre_eq]
    refine (norm_tsum_le_tsum_norm hL.1.norm).trans ?_
    refine hL.1.norm.tsum_le_tsum (fun n ↦ ?_) hsum_re
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    have hterm_chi : ‖LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) σ n‖ =
        ‖χ n‖ * (Λ n * (n : ℝ) ^ (-σ)) := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow,
        mul_assoc, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg hn_pos.le _))]
    have hterm_zeta : (LSeries.term (fun k ↦ (Λ k : ℂ)) σ n).re = Λ n * (n : ℝ) ^ (-σ) := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hterm_chi, hterm_zeta]
    exact mul_le_of_le_one_left
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
      (norm_char_le_one χ (n : ZMod q))
  have hneg_eq : (logDeriv (DirichletCharacter.LFunction χ) (σ : ℂ)).re =
      -(-deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
        DirichletCharacter.LFunction χ (σ : ℂ)).re := by
    simp [logDeriv_apply, neg_div]
  rw [hneg_eq, abs_neg]
  exact (Complex.abs_re_le_norm _).trans hnorm_le

end RealCharactersAndZetaEstimates

section ClassicalZeroFreeRegion

lemma replayedZeroFreeRegionExists_small_delta (a B C ε : ℝ) (ha : 0 < a) (hB : 0 < B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ δ * C ≤ ε ∧ δ * Real.log (B / δ) ≤ ε := by
  let δ₁ : ℝ := ε / (C + 1)
  let δ₂ : ℝ := (ε / (2 * Real.sqrt B + 1)) ^ 2
  let δ : ℝ := min a (min δ₁ δ₂)
  have hδ₁ : 0 < δ₁ := div_pos hε (by linarith)
  have hδ₂ : 0 < δ₂ := sq_pos_of_pos (div_pos hε (by positivity))
  have hδ_pos : 0 < δ := lt_min ha (lt_min hδ₁ hδ₂)
  have hδ_le_a : δ ≤ a := min_le_left _ _
  have hδ_le_1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_le_a, ?_, ?_⟩
  · calc
      δ * C ≤ δ₁ * C := mul_le_mul_of_nonneg_right hδ_le_1 hC
      _ = ε * (C / (C + 1)) := by dsimp only [δ₁]; ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hε.le
      _ = ε := mul_one ε
  · have hlog_sqrt : Real.log (B / δ) ≤ 2 * Real.sqrt (B / δ) := by
      have hpos : 0 < B / δ := div_pos hB hδ_pos
      have hspos : 0 < Real.sqrt (B / δ) := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt (B / δ) * Real.sqrt (B / δ) = B / δ := Real.mul_self_sqrt hpos.le
      have h2 := Real.log_le_sub_one_of_pos hspos
      calc
        Real.log (B / δ) = Real.log (Real.sqrt (B / δ) * Real.sqrt (B / δ)) := by rw [hsq]
        _ = Real.log (Real.sqrt (B / δ)) + Real.log (Real.sqrt (B / δ)) :=
          Real.log_mul hspos.ne' hspos.ne'
        _ ≤ 2 * Real.sqrt (B / δ) := by linarith
    have hsqrt_le : Real.sqrt δ ≤ ε / (2 * Real.sqrt B + 1) := by
      have h := Real.sqrt_le_sqrt hδ_le_2
      rwa [Real.sqrt_sq (div_pos hε (by positivity)).le] at h
    calc
      δ * Real.log (B / δ) ≤ δ * (2 * Real.sqrt (B / δ)) :=
        mul_le_mul_of_nonneg_left hlog_sqrt hδ_pos.le
      _ = 2 * Real.sqrt B * Real.sqrt δ := by
          rw [Real.sqrt_div hB.le]
          have hsqd : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
          have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
          calc
            δ * (2 * (Real.sqrt B / Real.sqrt δ))
              = (Real.sqrt δ * Real.sqrt δ) * (2 * (Real.sqrt B / Real.sqrt δ)) := by rw [hsqd]
            _ = 2 * Real.sqrt B * Real.sqrt δ := by field_simp [hne]
      _ ≤ 2 * Real.sqrt B * (ε / (2 * Real.sqrt B + 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = ε * ((2 * Real.sqrt B) / (2 * Real.sqrt B + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) hε.le
      _ = ε := mul_one ε

private lemma landau_LFunction_sphere_bound {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (T : ℝ) :
    let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
    let M : ℝ := 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η
    ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖ ≤ M := by
  intro z₀ M w hw
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_im : z₀.im = T := by simp [z₀]
  have hw_re : 1 / 2 ≤ w.re := by
    have hre : |w.re - z₀.re| ≤ 1 / 2 := by
      calc
        |w.re - z₀.re| = |(w - z₀).re| := by simp
        _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
        _ = 1 / 2 := hw
    rw [hz₀_re] at hre
    linarith [(abs_le.mp hre).1]
  have hw_im : |w.im| + 2 ≤ 2 * (|T| + 2) := by
    have him : |w.im - z₀.im| ≤ 1 / 2 := by
      calc
        |w.im - z₀.im| = |(w - z₀).im| := by simp
        _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
        _ = 1 / 2 := hw
    have hw_abs : |w.im| ≤ |T| + 1 / 2 := by
      rw [hz₀_im] at him
      have h1 := (abs_le.mp him).1
      have h2 := (abs_le.mp him).2
      rw [abs_le]
      constructor <;> linarith [neg_abs_le T, le_abs_self T]
    linarith [abs_nonneg T]
  have hLw : ‖DirichletCharacter.LFunction ψ w‖ ≤ 204 * ((q : ℝ) * (|T| + 2)) ^ 2 := by
    have hbd := norm_LFunction_re_ge_half_le hψ hw_re
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq_poly : (q : ℝ) + 48 * (q : ℝ) ^ 2 + 2 ≤ 51 * (q : ℝ) ^ 2 := by nlinarith
    have him_sq : (|w.im| + 2) ^ 2 ≤ 4 * (|T| + 2) ^ 2 := by
      calc
        (|w.im| + 2) ^ 2 ≤ (2 * (|T| + 2)) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg T]) hw_im
        _ = 4 * (|T| + 2) ^ 2 := by ring
    calc
      ‖DirichletCharacter.LFunction ψ w‖ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (|w.im| + 2) ^ 2 := hbd
      _ ≤ (51 * (q : ℝ) ^ 2) * (4 * (|T| + 2) ^ 2) :=
        mul_le_mul hq_poly him_sq (sq_nonneg _) (by positivity)
      _ = 204 * ((q : ℝ) * (|T| + 2)) ^ 2 := by ring
  have hinv : ‖(DirichletCharacter.LFunction ψ z₀)⁻¹‖ ≤ 2 / η := by
    have hz₀_gt1 : 1 < z₀.re := by rw [hz₀_re]; linarith
    have h1 := norm_inv_LFunction_le_one_add_inv ψ hz₀_gt1
    rw [hz₀_re, show 1 + η - 1 = η by ring] at h1
    have h1_le : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 (by linarith)
    have h2 : 1 + 1 / η ≤ 2 / η := by rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]; linarith
    linarith
  rw [div_eq_mul_inv, norm_mul]
  calc
    ‖DirichletCharacter.LFunction ψ w‖ * ‖(DirichletCharacter.LFunction ψ z₀)⁻¹‖
      ≤ (204 * ((q : ℝ) * (|T| + 2)) ^ 2) * (2 / η) :=
        mul_le_mul hLw hinv (norm_nonneg _) (by positivity)
    _ = M := by ring

lemma replayedZeroFreeRegionLandau_LFunction_center_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (T : ℝ) :
    -(logDeriv (DirichletCharacter.LFunction ψ) (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  let M : ℝ := 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_ne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
    LFunction_ne_zero_on_re_one ψ (by rw [hz₀_re]; linarith) (Or.inl hψ)
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le
      (f := DirichletCharacter.LFunction ψ) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      (((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne
      (landau_LFunction_sphere_bound hψ hη_pos hη_le T)
      (fun ρ _ hρ_zero ↦ by
        by_contra hlt
        push Not at hlt
        rw [hz₀_re] at hlt
        exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inl hψ) hρ_zero)
  have hlogM : Real.log M = Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2)) := by
    dsimp only [M]
    have hq_pos : (0 : ℝ) < (q : ℝ) * (|T| + 2) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      positivity
    rw [show 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η = (408 / η) * ((q : ℝ) * (|T| + 2)) ^ 2 by ring,
      Real.log_mul (by positivity) (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M =
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) := by
    rw [hlogM]; ring
  rw [h4] at hlandau
  exact hlandau

lemma landau_LFunction_center_sub_zero_le {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (T : ℝ)
    {ρ : ℂ} (hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (T : ℂ) * I) (1 / 4 : ℝ))
    (hρ_zero : DirichletCharacter.LFunction ψ ρ = 0) :
    -(logDeriv (DirichletCharacter.LFunction ψ) (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) -
        (((((1 + η : ℝ) : ℂ) + (T : ℂ) * I - ρ)⁻¹).re) := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  let M : ℝ := 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_ne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
    LFunction_ne_zero_on_re_one ψ (by rw [hz₀_re]; linarith) (Or.inl hψ)
  have hρ_mem' : ρ ∈ Metric.closedBall z₀ ((1 / 2 : ℝ) / 2) := by
    convert hρ_mem using 2
    norm_num
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le_sub_zero
      (f := DirichletCharacter.LFunction ψ) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      (((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne
      (landau_LFunction_sphere_bound hψ hη_pos hη_le T)
      (fun w _ hw_zero ↦ by
        by_contra hlt
        push Not at hlt
        rw [hz₀_re] at hlt
        exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inl hψ) hw_zero)
      hρ_mem' hρ_zero
  have hlogM : Real.log M = Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2)) := by
    dsimp only [M]
    have hq_pos : (0 : ℝ) < (q : ℝ) * (|T| + 2) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      positivity
    rw [show 408 * ((q : ℝ) * (|T| + 2)) ^ 2 / η = (408 / η) * ((q : ℝ) * (|T| + 2)) ^ 2 by ring,
      Real.log_mul (by positivity) (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M =
      8 * (Real.log (408 / η) + 2 * Real.log ((q : ℝ) * (|T| + 2))) := by
    rw [hlogM]; ring
  rw [h4] at hlandau
  exact hlandau

lemma replayedZeroFreeRegionLandau_LFunction_center_sub_two_zeros_le {q : ℕ} [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ ≠ 1) {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    {ρ₁ ρ₂ : ℂ} (hρ₁_mem : ρ₁ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ))
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ))
    (hρ₁ : DirichletCharacter.LFunction ψ ρ₁ = 0)
    (hρ₂ : (ρ₂ ≠ ρ₁ ∧ DirichletCharacter.LFunction ψ ρ₂ = 0) ∨
      (ρ₂ = ρ₁ ∧ deriv (DirichletCharacter.LFunction ψ) ρ₁ = 0)) :
    -(logDeriv (DirichletCharacter.LFunction ψ) ((1 + η : ℝ) : ℂ)).re ≤
      8 * (Real.log (408 / η) + 2 * Real.log (2 * (q : ℝ))) -
        (((((1 + η : ℝ) : ℂ) - ρ₁)⁻¹).re) - (((((1 + η : ℝ) : ℂ) - ρ₂)⁻¹).re) := by
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ)
  let M : ℝ := 408 * ((q : ℝ) * (|(0 : ℝ)| + 2)) ^ 2 / η
  let g : ℂ → ℂ := dslope (DirichletCharacter.LFunction ψ) ρ₁
  have hf_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ) :=
    DirichletCharacter.differentiable_LFunction hψ
  have hg_diff : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ ρ₁))).mpr
      hf_diff.differentiableOn
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_ne : DirichletCharacter.LFunction ψ z₀ ≠ 0 :=
    LFunction_ne_zero_on_re_one ψ (by rw [hz₀_re]; linarith) (Or.inl hψ)
  have hρ₁_re_lt : ρ₁.re < 1 := by
    by_contra hle
    push Not at hle
    exact LFunction_ne_zero_on_re_one ψ hle (Or.inl hψ) hρ₁
  have hne_z₀ : z₀ ≠ ρ₁ := fun h ↦ by
    have : z₀.re = ρ₁.re := congr_arg Complex.re h
    rw [hz₀_re] at this
    linarith
  have hg_val : ∀ w : ℂ, w ≠ ρ₁ → g w = (w - ρ₁)⁻¹ * DirichletCharacter.LFunction ψ w := by
    intro w hw
    dsimp only [g]
    rw [dslope_of_ne _ hw, slope_def_module, hρ₁, sub_zero, smul_eq_mul]
  have hgz₀_ne : g z₀ ≠ 0 := by
    rw [hg_val z₀ hne_z₀]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne_z₀)) hz₀_ne
  have hg_sphere : ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖g w / g z₀‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hdist1 : ‖z₀ - ρ₁‖ ≤ 1 / 4 := by
      have h := hρ₁_mem
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at h
      exact h
    have hdist2 : 1 / 4 ≤ ‖w - ρ₁‖ := by
      have htri : ‖w - z₀‖ ≤ ‖w - ρ₁‖ + ‖z₀ - ρ₁‖ := by
        calc
          ‖w - z₀‖ = ‖(w - ρ₁) - (z₀ - ρ₁)‖ := by ring_nf
          _ ≤ ‖w - ρ₁‖ + ‖z₀ - ρ₁‖ := norm_sub_le _ _
      linarith
    have hw_ne : w ≠ ρ₁ := fun h ↦ by
      rw [h, sub_self, norm_zero] at hdist2
      linarith
    have hfac : ‖(z₀ - ρ₁) / (w - ρ₁)‖ ≤ 1 := by
      rw [norm_div, div_le_one (by linarith)]
      exact hdist1.trans hdist2
    have hratio : g w / g z₀ = ((z₀ - ρ₁) / (w - ρ₁)) *
        (DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀) := by
      rw [hg_val w hw_ne, hg_val z₀ hne_z₀]
      have h1 : w - ρ₁ ≠ 0 := sub_ne_zero.mpr hw_ne
      have h2 : z₀ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne_z₀
      field_simp [h1, h2, hz₀_ne]
    rw [hratio, norm_mul]
    have hw0 : w ∈ Metric.sphere (((1 + η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) (1 / 2 : ℝ) := by
      simpa [z₀] using hw
    have hLsph := landau_LFunction_sphere_bound hψ hη_pos hη_le 0 w hw0
    have hLsph' : ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖ ≤ M := by
      simpa [z₀, M] using hLsph
    calc
      ‖(z₀ - ρ₁) / (w - ρ₁)‖ * ‖DirichletCharacter.LFunction ψ w / DirichletCharacter.LFunction ψ z₀‖
        ≤ 1 * M := mul_le_mul hfac hLsph' (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hg_zero₂ : g ρ₂ = 0 := by
    rcases hρ₂ with ⟨hne, hz⟩ | ⟨rfl, hd⟩
    · rw [hg_val ρ₂ hne, hz, mul_zero]
    · dsimp only [g]
      rw [dslope_same, hd]
  have hρ₂_mem' : ρ₂ ∈ Metric.closedBall z₀ ((1 / 2 : ℝ) / 2) := by
    convert hρ₂_mem using 2
    norm_num
  have hlandau_g :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le_sub_zero
      (f := g) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      ((hg_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
      hgz₀_ne hg_sphere
      (fun w _ hw_zero ↦ by
        by_contra hlt
        push Not at hlt
        rw [hz₀_re] at hlt
        have hw_gt : 1 < w.re := by linarith
        have hw_ne : w ≠ ρ₁ := fun h ↦ by
          have : w.re = ρ₁.re := congr_arg Complex.re h
          linarith
        rw [hg_val w hw_ne] at hw_zero
        have hLw := (mul_eq_zero.mp hw_zero).resolve_left (inv_ne_zero (sub_ne_zero.mpr hw_ne))
        exact LFunction_ne_zero_on_re_one ψ (by linarith) (Or.inl hψ) hLw)
      hρ₂_mem' hg_zero₂
  have hloc : DirichletCharacter.LFunction ψ =ᶠ[𝓝 z₀] fun w ↦ (w - ρ₁) * g w := by
    filter_upwards with w
    by_cases hw : w = ρ₁
    · subst hw
      simp [hρ₁]
    · rw [hg_val w hw]
      have hne : w - ρ₁ ≠ 0 := sub_ne_zero.mpr hw
      field_simp [hne]
  have hld_f : logDeriv (DirichletCharacter.LFunction ψ) z₀ = (z₀ - ρ₁)⁻¹ + logDeriv g z₀ := by
    let lin : ℂ → ℂ := fun w ↦ w - ρ₁
    have hloc' : DirichletCharacter.LFunction ψ =ᶠ[𝓝 z₀] (lin * g) := hloc
    have h1 : logDeriv (DirichletCharacter.LFunction ψ) z₀ = logDeriv (lin * g) z₀ := by
      simp only [logDeriv_apply, hloc'.deriv_eq, hloc'.eq_of_nhds]
    have hlin : DifferentiableAt ℂ lin z₀ := differentiableAt_id.sub_const ρ₁
    rw [h1, logDeriv_mul (f := lin) (g := g) z₀ (sub_ne_zero.mpr hne_z₀) hgz₀_ne hlin (hg_diff z₀)]
    simp [lin, logDeriv_apply]
  have hlogM : Real.log M = Real.log (408 / η) + 2 * Real.log (2 * (q : ℝ)) := by
    dsimp only [M]
    have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      positivity
    rw [show 408 * ((q : ℝ) * (|(0 : ℝ)| + 2)) ^ 2 / η = (408 / η) * (2 * (q : ℝ)) ^ 2 by
      simp; ring,
      Real.log_mul (by positivity) (pow_ne_zero 2 hq_pos.ne'), Real.log_pow]
    push_cast
    ring
  rw [hld_f, Complex.add_re, neg_add]
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M =
      8 * (Real.log (408 / η) + 2 * Real.log (2 * (q : ℝ))) := by
    rw [hlogM]
    ring
  rw [h4] at hlandau_g
  dsimp only [z₀] at hlandau_g ⊢
  linarith [hlandau_g]

lemma replayedZeroFreeRegionLandau_zetaOne_center_exists :
    ∃ C_z1 : ℝ, 1 ≤ C_z1 ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ,
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) := by
  obtain ⟨C, hC_pos, hbd⟩ := norm_zetaOne_re_ge_half_le
  let C_z1 : ℝ := max 1 (32 * C)
  refine ⟨C_z1, le_max_left _ _, fun {η} hη_pos hη_le T ↦ ?_⟩
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_im : z₀.im = T := by simp [z₀]
  have hz₀_1_lt : 1 < z₀.re := by rw [hz₀_re]; linarith
  have hz₀_ne1 : z₀ ≠ 1 := fun h ↦ by simp [h] at hz₀_1_lt
  have hzeta_ne : riemannZeta z₀ ≠ 0 :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hz₀_1_lt
  have hz₀_ne0 : zetaOne z₀ ≠ 0 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hz₀_ne1) hzeta_ne
  have hinv_z₀ : ‖(zetaOne z₀)⁻¹‖ ≤ 2 / η ^ 2 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1, mul_inv, norm_mul]
    have hsub_ge : η ≤ ‖z₀ - 1‖ := by
      calc
        η = |(z₀ - 1).re| := by simp [hz₀_re, abs_of_pos hη_pos]
        _ ≤ ‖z₀ - 1‖ := Complex.abs_re_le_norm (z₀ - 1)
    have h1 : ‖(z₀ - 1)⁻¹‖ ≤ 1 / η := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hη_pos hsub_ge
    have hzeta_inv : ‖(riemannZeta z₀)⁻¹‖ ≤ 1 + 1 / η := by
      have hz_eq := LFunction_one_eq_mul_riemannZeta (q := 1) hz₀_ne1
      simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul] at hz_eq
      rw [← hz_eq]
      simpa [hz₀_re] using norm_inv_LFunction_le_one_add_inv (1 : DirichletCharacter ℂ 1) hz₀_1_lt
    have h2 : 1 + 1 / η ≤ 2 / η := by
      have : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 (by linarith)
      rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]
      linarith
    calc
      ‖(z₀ - 1)⁻¹‖ * ‖(riemannZeta z₀)⁻¹‖ ≤ (1 / η) * (2 / η) :=
        mul_le_mul h1 (hzeta_inv.trans h2) (norm_nonneg _) (by positivity)
      _ = 2 / η ^ 2 := by ring
  let M : ℝ := C_z1 / η ^ 2 * (|T| + 3) ^ 2
  have hsphere : ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖zetaOne w / zetaOne z₀‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_re_lo : 1 / 2 ≤ w.re := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).1]
    have hw_re_hi : w.re ≤ 2 := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).2]
    have hw_im : |w.im| + 3 ≤ 4 * (|T| + 3) := by
      have him : |w.im - z₀.im| ≤ 1 / 2 := by
        calc
          |w.im - z₀.im| = |(w - z₀).im| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ = 1 / 2 := hw
      have hw_abs : |w.im| ≤ |T| + 1 / 2 := by
        rw [hz₀_im] at him
        have h1 := (abs_le.mp him).1
        have h2 := (abs_le.mp him).2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le T, le_abs_self T]
      linarith [abs_nonneg T]
    have hzw : ‖zetaOne w‖ ≤ C * (4 * (|T| + 3)) ^ 2 := by
      refine (hbd w hw_re_lo hw_re_hi).trans ?_
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg T]) hw_im)
        hC_pos.le
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖zetaOne w‖ * ‖(zetaOne z₀)⁻¹‖
        ≤ (C * (4 * (|T| + 3)) ^ 2) * (2 / η ^ 2) :=
          mul_le_mul hzw hinv_z₀ (norm_nonneg _) (by positivity)
      _ = (32 * C) / η ^ 2 * (|T| + 3) ^ 2 := by ring
      _ ≤ M := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
            (sq_nonneg η)) (sq_nonneg _)
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le
      (f := zetaOne) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      ((differentiable_zetaOne.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne0 hsphere (fun ρ _ hρ_zero ↦ by
        by_contra hlt
        push Not at hlt
        have hρ_gt : 1 < ρ.re := hz₀_1_lt.trans hlt
        have hρ_ne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_gt
        have hζ_ne := AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hρ_gt
        rw [zetaOne_eq_sub_one_mul hρ_ne1] at hρ_zero
        exact hζ_ne ((mul_eq_zero.mp hρ_zero).resolve_left (sub_ne_zero.mpr hρ_ne1)))
  have hlogM : Real.log M = Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3) := by
    dsimp only [M]
    have hpos1 : 0 < C_z1 / η ^ 2 := by positivity
    have hpos2 : 0 < |T| + 3 := by linarith [abs_nonneg T]
    rw [Real.log_mul hpos1.ne' (pow_ne_zero 2 hpos2.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M = 8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) := by
    rw [hlogM]
    ring
  rw [h4] at hlandau
  exact hlandau

private lemma landau_zetaOne_center_sub_zero_exists :
    ∃ C_z1 : ℝ, 1 ≤ C_z1 ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ, ∀ {ρ : ℂ},
      ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (T : ℂ) * I) (1 / 4 : ℝ) →
      zetaOne ρ = 0 →
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) -
          (((((1 + η : ℝ) : ℂ) + (T : ℂ) * I - ρ)⁻¹).re) := by
  obtain ⟨C, hC_pos, hbd⟩ := norm_zetaOne_re_ge_half_le
  let C_z1 : ℝ := max 1 (32 * C)
  refine ⟨C_z1, le_max_left _ _, fun {η} hη_pos hη_le T {ρ} hρ_mem hρ_zero ↦ ?_⟩
  let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (T : ℂ) * I
  have hz₀_re : z₀.re = 1 + η := by simp [z₀]
  have hz₀_im : z₀.im = T := by simp [z₀]
  have hz₀_1_lt : 1 < z₀.re := by rw [hz₀_re]; linarith
  have hz₀_ne1 : z₀ ≠ 1 := fun h ↦ by simp [h] at hz₀_1_lt
  have hz₀_ne0 : zetaOne z₀ ≠ 0 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hz₀_ne1)
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hz₀_1_lt)
  have hinv_z₀ : ‖(zetaOne z₀)⁻¹‖ ≤ 2 / η ^ 2 := by
    rw [zetaOne_eq_sub_one_mul hz₀_ne1, mul_inv, norm_mul]
    have hsub_ge : η ≤ ‖z₀ - 1‖ := by
      calc
        η = |(z₀ - 1).re| := by simp [hz₀_re, abs_of_pos hη_pos]
        _ ≤ ‖z₀ - 1‖ := Complex.abs_re_le_norm (z₀ - 1)
    have h1 : ‖(z₀ - 1)⁻¹‖ ≤ 1 / η := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hη_pos hsub_ge
    have hzeta_inv : ‖(riemannZeta z₀)⁻¹‖ ≤ 1 + 1 / η := by
      have hz_eq := LFunction_one_eq_mul_riemannZeta (q := 1) hz₀_ne1
      simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul] at hz_eq
      rw [← hz_eq]
      simpa [hz₀_re] using norm_inv_LFunction_le_one_add_inv (1 : DirichletCharacter ℂ 1) hz₀_1_lt
    have h2 : 1 + 1 / η ≤ 2 / η := by
      have : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).2 (by linarith)
      rw [show (2 : ℝ) / η = 1 / η + 1 / η by ring]
      linarith
    calc
      ‖(z₀ - 1)⁻¹‖ * ‖(riemannZeta z₀)⁻¹‖ ≤ (1 / η) * (2 / η) :=
        mul_le_mul h1 (hzeta_inv.trans h2) (norm_nonneg _) (by positivity)
      _ = 2 / η ^ 2 := by ring
  let M : ℝ := C_z1 / η ^ 2 * (|T| + 3) ^ 2
  have hsphere : ∀ w ∈ Metric.sphere z₀ (1 / 2 : ℝ), ‖zetaOne w / zetaOne z₀‖ ≤ M := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_re_lo : 1 / 2 ≤ w.re := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).1]
    have hw_re_hi : w.re ≤ 2 := by
      have hre : |w.re - z₀.re| ≤ 1 / 2 := by
        calc
          |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ = 1 / 2 := hw
      rw [hz₀_re] at hre
      linarith [(abs_le.mp hre).2]
    have hw_im : |w.im| + 3 ≤ 4 * (|T| + 3) := by
      have him : |w.im - z₀.im| ≤ 1 / 2 := by
        calc
          |w.im - z₀.im| = |(w - z₀).im| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ = 1 / 2 := hw
      have hw_abs : |w.im| ≤ |T| + 1 / 2 := by
        rw [hz₀_im] at him
        have h1 := (abs_le.mp him).1
        have h2 := (abs_le.mp him).2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le T, le_abs_self T]
      linarith [abs_nonneg T]
    have hzw : ‖zetaOne w‖ ≤ C * (4 * (|T| + 3)) ^ 2 := by
      refine (hbd w hw_re_lo hw_re_hi).trans ?_
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg T]) hw_im)
        hC_pos.le
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖zetaOne w‖ * ‖(zetaOne z₀)⁻¹‖
        ≤ (C * (4 * (|T| + 3)) ^ 2) * (2 / η ^ 2) :=
          mul_le_mul hzw hinv_z₀ (norm_nonneg _) (by positivity)
      _ = (32 * C) / η ^ 2 * (|T| + 3) ^ 2 := by ring
      _ ≤ M := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _)
            (sq_nonneg η)) (sq_nonneg _)
  have hρ_mem' : ρ ∈ Metric.closedBall z₀ ((1 / 2 : ℝ) / 2) := by
    convert hρ_mem using 2
    norm_num
  have hlandau :=
    AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_neg_re_logDeriv_center_le_sub_zero
      (f := zetaOne) (z₀ := z₀) (R := 1 / 2) (M := M)
      (by norm_num)
      ((differentiable_zetaOne.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _))
      hz₀_ne0 hsphere (fun w _ hw_zero ↦ by
        by_contra hlt
        push Not at hlt
        have hw_gt : 1 < w.re := hz₀_1_lt.trans hlt
        have hw_ne1 : w ≠ 1 := fun h ↦ by simp [h] at hw_gt
        have hζ_ne := AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hw_gt
        rw [zetaOne_eq_sub_one_mul hw_ne1] at hw_zero
        exact hζ_ne ((mul_eq_zero.mp hw_zero).resolve_left (sub_ne_zero.mpr hw_ne1)))
      hρ_mem' hρ_zero
  have hlogM : Real.log M = Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3) := by
    dsimp only [M]
    have hpos1 : 0 < C_z1 / η ^ 2 := by positivity
    have hpos2 : 0 < |T| + 3 := by linarith [abs_nonneg T]
    rw [Real.log_mul hpos1.ne' (pow_ne_zero 2 hpos2.ne'), Real.log_pow]
    push_cast
    ring
  have h4 : (4 / (1 / 2 : ℝ)) * Real.log M = 8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)) := by
    rw [hlogM]
    ring
  rw [h4] at hlandau
  exact hlandau

lemma replayedZeroFreeRegionLogDeriv_riemannZeta_eq_zetaOne {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv zetaOne s - (s - 1)⁻¹ := by
  have hloc : riemannZeta =ᶠ[𝓝 s] fun z ↦ zetaOne z / (z - 1) := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    filter_upwards [hopen.mem_nhds hs] with z hz'
    rw [zetaOne_eq_sub_one_mul hz']
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz'
    field_simp [hz1]
  let lin : ℂ → ℂ := fun z ↦ z - 1
  have hloc' : riemannZeta =ᶠ[𝓝 s] (zetaOne / lin) := hloc
  have hld_eq : logDeriv riemannZeta s = logDeriv (zetaOne / lin) s := by
    simp only [logDeriv_apply, hloc'.deriv_eq, hloc'.eq_of_nhds]
  have hz1_ne : zetaOne s ≠ 0 := by
    rw [zetaOne_eq_sub_one_mul hs]
    exact mul_ne_zero (sub_ne_zero.mpr hs) hz
  have hlin : DifferentiableAt ℂ lin s := differentiableAt_id.sub_const 1
  rw [hld_eq, logDeriv_div (f := zetaOne) (g := lin) s hz1_ne (sub_ne_zero.mpr hs)
    (differentiable_zetaOne s) hlin]
  simp [lin, logDeriv_apply]

lemma replayedZeroFreeRegionRe_inv_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I)⁻¹.re = a / (a ^ 2 + b ^ 2) := by
  have h := Complex.inv_re ((a : ℂ) + (b : ℂ) * I)
  have hns : Complex.normSq ((a : ℂ) + (b : ℂ) * I) = a ^ 2 + b ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  rw [hns] at h
  simpa using h

private lemma zeta_zeroFreeRegion_contradiction
    {C_zeta C_max δ K_const c₀ L η σ₀ β : ℝ}
    (hK_def : K_const = (3 * C_zeta + 80 * (Real.log 4 + 1) + 160) / Real.log 2)
    (hc₀_def : c₀ = δ / 16) (hη_def : η = δ / L) (hσ₀_def : σ₀ = 1 + η)
    (hC_zeta : 0 < C_zeta) (_hC_max : 1 ≤ C_max)
    (hL_ge : Real.log 2 ≤ L) (hδ_pos : 0 < δ)
    (hδ_K : δ * K_const ≤ 1 / 640 * Real.log 2)
    (hδ_log : δ * Real.log ((Real.sqrt C_max + 1) / δ) ≤ 1 / 640 * Real.log 2)
    (hβ_lt1 : β < 1) (hβ_ge : 1 - c₀ / L ≤ β)
    (h_rearrange : 4 / (σ₀ - β) ≤ 3 / η + 3 * C_zeta + 4 / (17 * η) + 1 / (65 * η) +
      80 * Real.log ((Real.sqrt C_max + 1) / δ) + 160 * L + 64 * Real.log 2 + 16 * Real.log 4) :
    False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos hδ_pos hL_pos
  have hη_inv : L / δ = 1 / η := by rw [hη_def, one_div_div]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_part1 : 3 * C_zeta + 160 * L + 64 * Real.log 2 + 16 * Real.log 4 ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hlog2_le_4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have hle0 : 3 * C_zeta + 64 * Real.log 2 + 16 * Real.log 4 ≤
        3 * C_zeta + 80 * (Real.log 4 + 1) := by linarith
    have hpos : 0 ≤ 3 * C_zeta + 80 * (Real.log 4 + 1) := by positivity
    have h2 : 3 * C_zeta + 64 * Real.log 2 + 16 * Real.log 4 ≤
        (3 * C_zeta + 80 * (Real.log 4 + 1)) * (L / Real.log 2) :=
      hle0.trans (le_mul_of_one_le_right hpos h1)
    calc
      3 * C_zeta + 160 * L + 64 * Real.log 2 + 16 * Real.log 4
        = (3 * C_zeta + 64 * Real.log 2 + 16 * Real.log 4) + 160 * L := by ring
      _ ≤ (3 * C_zeta + 80 * (Real.log 4 + 1)) * (L / Real.log 2) + 160 * L := add_le_add h2 le_rfl
      _ = ((3 * C_zeta + 80 * (Real.log 4 + 1) + 160 * Real.log 2) / Real.log 2) * L := by
            field_simp [hlog2.ne']
      _ ≤ ((3 * C_zeta + 80 * (Real.log 4 + 1) + 160) / Real.log 2) * L := by
            refine mul_le_mul_of_nonneg_right ?_ hL_pos.le
            exact div_le_div_of_nonneg_right (by linarith) hlog2.le
      _ = K_const * L := by rw [← hK_def]
  have h_part1_mul : K_const * L ≤ (1 / 8) / η := by
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 640 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 8) / η := by ring
  have h_part2_mul : 80 * Real.log ((Real.sqrt C_max + 1) / δ) ≤ (1 / 8) / η := by
    have hmul : 80 * (δ * Real.log ((Real.sqrt C_max + 1) / δ)) ≤ 1 / 8 * L := by
      calc
        80 * (δ * Real.log ((Real.sqrt C_max + 1) / δ)) ≤ 80 * (1 / 640 * Real.log 2) :=
            mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 1 / 8 * Real.log 2 := by ring
        _ ≤ 1 / 8 * L := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      80 * Real.log ((Real.sqrt C_max + 1) / δ)
        = (80 * (δ * Real.log ((Real.sqrt C_max + 1) / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = 1 / 8 * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have h_upper : 4 / (σ₀ - β) ≤ (15 / 4) / η := by
    have hcoeff : 3 / η + 4 / (17 * η) + 1 / (65 * η) + (1 / 8) / η + (1 / 8) / η ≤ (15 / 4) / η := by
      have hnum : (3 : ℝ) + 4 / 17 + 1 / 65 + 1 / 8 + 1 / 8 ≤ 15 / 4 := by norm_num
      have heq1 : 3 / η + 4 / (17 * η) + 1 / (65 * η) + (1 / 8) / η + (1 / 8) / η =
          (3 + 4 / 17 + 1 / 65 + 1 / 8 + 1 / 8) / η := by ring
      rw [heq1]
      exact div_le_div_of_nonneg_right hnum hη_pos.le
    linarith [h_rearrange, h_part1, h_part1_mul, h_part2_mul, hcoeff]
  have hσ_sub : (16 / 15) * η ≤ σ₀ - β := by
    have hpos : 0 < σ₀ - β := by rw [hσ₀_def]; linarith
    rw [div_le_div_iff₀ hpos hη_pos] at h_upper
    calc
      (16 / 15) * η = (4 / 15) * (4 * η) := by ring
      _ ≤ (4 / 15) * ((15 / 4) * (σ₀ - β)) := mul_le_mul_of_nonneg_left h_upper (by norm_num)
      _ = σ₀ - β := by ring
  have hβ_le : β ≤ 1 - η / 15 := by rw [hσ₀_def] at hσ_sub; linarith [hσ_sub]
  have hc₀_lt : c₀ / L < η / 15 := by
    rw [hc₀_def, hη_def, div_right_comm]
    exact div_lt_div_of_pos_left (div_pos hδ_pos hL_pos) (by norm_num) (by norm_num)
  linarith [hβ_le, hc₀_lt, hβ_ge]

theorem zeta_zeroFreeRegion :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s : ℂ, s ≠ 1 → 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re →
      riemannZeta s ≠ 0 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  obtain ⟨C_z1, hC_z1, hz1_bd⟩ := replayedZeroFreeRegionLandau_zetaOne_center_exists
  obtain ⟨C_z2, hC_z2, hz2_bd⟩ := landau_zetaOne_center_sub_zero_exists
  let C_max : ℝ := max C_z1 C_z2
  have hC_max : 1 ≤ C_max := le_trans hC_z1 (le_max_left _ _)
  have hcont_z1 : Continuous zetaOne := differentiable_zetaOne.continuous
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp (hcont_z1.continuousAt (x := (1 : ℂ)))
    (1 / 2) (by norm_num)
  let r₁ : ℝ := min r₀ (1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by norm_num)
  have hnear1 : ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ < r₁ → riemannZeta s ≠ 0 := by
    intro s hs1 hsdist hzero
    have hnorm_half : 1 / 2 ≤ ‖zetaOne s‖ := by
      have hlt : dist (zetaOne s) (zetaOne 1) < 1 / 2 := hr₀ (by rw [dist_eq_norm]; exact lt_of_lt_of_le hsdist (min_le_left _ _))
      rw [zetaOne_one, dist_eq_norm] at hlt
      have hrev := norm_sub_norm_le 1 (zetaOne s)
      rw [norm_one, norm_sub_rev] at hrev
      linarith
    rw [zetaOne_eq_sub_one_mul hs1, hzero, mul_zero, norm_zero] at hnorm_half
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := (3 * C_zeta + 80 * (Real.log 4 + 1) + 160) / Real.log 2
  have hK_nn : 0 ≤ K_const := by positivity
  let a_bound : ℝ := min (r₁ * Real.log 2 / 8) (Real.log 2 / 8)
  have ha_pos : 0 < a_bound := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    replayedZeroFreeRegionExists_small_delta a_bound (Real.sqrt C_max + 1) K_const (1 / 640 * Real.log 2)
      ha_pos (by positivity) hK_nn (by positivity)
  let c₀ : ℝ := δ / 16
  refine ⟨c₀, by positivity, fun ρ hρ1 hρ_re hρ_zero ↦ ?_⟩
  by_cases hre1 : 1 ≤ ρ.re
  · exact AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_le_re_bridge hre1 hρ_zero
  push Not at hre1
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  let L : ℝ := Real.log (|t| + 2)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hδ_le_eighth : δ ≤ Real.log 2 / 8 := hδ_le_a.trans (min_le_right _ _)
  have hδ_le_r₁ : δ ≤ r₁ * Real.log 2 / 8 := hδ_le_a.trans (min_le_left _ _)
  have hη_le_eighth : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  have hη_le_r₁ : η ≤ r₁ / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith [hr₁_pos]
  have h_one_sub_β : 1 - β ≤ c₀ / L := by linarith
  have hc₀_lt_r1 : c₀ / L < r₁ / 2 := by
    dsimp only [c₀]
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hr₁_pos]
  have ht_ge : r₁ / 2 ≤ |t| := by
    by_contra hlt
    push Not at hlt
    have hdist : ‖ρ - 1‖ < r₁ := by
      calc
        ‖ρ - 1‖ ≤ |(ρ - 1).re| + |(ρ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = (1 - β) + |t| := by
            simp [β, t, abs_of_neg (by linarith : β - 1 < 0)]
        _ < r₁ / 2 + r₁ / 2 := add_lt_add (lt_of_le_of_lt h_one_sub_β hc₀_lt_r1) hlt
        _ = r₁ := by ring
    exact hnear1 ρ hρ1 hdist hρ_zero
  have ht_ge_4η : 4 * η ≤ |t| := by linarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h341 := three_four_one_neg_logDeriv_nonneg (1 : DirichletCharacter ℂ 1) hσ₀_gt1 t
  have h_L1_eq : ∀ s : ℂ, s ≠ 1 →
      -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s =
      -deriv riemannZeta s / riemannZeta s := by
    intro s hs
    have hloc : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) =ᶠ[𝓝 s] riemannZeta := by
      have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      filter_upwards [hopen.mem_nhds hs] with w hw
      rw [LFunction_one_eq_mul_riemannZeta hw]
      simp
    rw [hloc.deriv_eq, hloc.eq_of_nhds]
  have hs1_ne : ((σ₀ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h
    simp [σ₀] at this
    linarith
  have hs2_ne : ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h
    simp [σ₀] at this
    linarith
  rw [one_pow] at h341
  rw [h_L1_eq _ hs1_ne, h_L1_eq _ hs2_ne] at h341
  have hterm1 : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hlog_sub : ∀ c : ℝ, 1 ≤ c → c ≤ C_max →
      Real.log (c / η ^ 2) ≤ 2 * Real.log ((Real.sqrt C_max + 1) / δ) + 2 * L := by
    intro c hc1 hcmax
    have h1 : c / η ^ 2 ≤ ((Real.sqrt C_max + 1) / δ) ^ 2 * L ^ 2 := by
      have hnum : c ≤ (Real.sqrt C_max + 1) ^ 2 := by
        have hsq : C_max = Real.sqrt C_max ^ 2 := (Real.sq_sqrt (by linarith)).symm
        nlinarith [Real.sqrt_nonneg C_max]
      rw [div_eq_mul_inv, show η = δ / L from rfl, div_pow, inv_div, ← mul_div_assoc]
      calc
        c * L ^ 2 / δ ^ 2 ≤ ((Real.sqrt C_max + 1) ^ 2) * L ^ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg L)) (sq_nonneg δ)
        _ = ((Real.sqrt C_max + 1) / δ) ^ 2 * L ^ 2 := by ring
    have hpos : 0 < c / η ^ 2 := by positivity
    have hlog_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    calc
      Real.log (c / η ^ 2) ≤ Real.log (((Real.sqrt C_max + 1) / δ) ^ 2 * L ^ 2) :=
        Real.log_le_log hpos h1
      _ = 2 * Real.log ((Real.sqrt C_max + 1) / δ) + 2 * Real.log L := by
          rw [Real.log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hL_pos.ne'),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 2 * Real.log ((Real.sqrt C_max + 1) / δ) + 2 * L := by linarith
  have hlog_T1 : Real.log (|t| + 3) ≤ L + Real.log 2 := by
    have h1 : |t| + 3 ≤ 2 * (|t| + 2) := by linarith [abs_nonneg t]
    calc
      Real.log (|t| + 3) ≤ Real.log (2 * (|t| + 2)) :=
        Real.log_le_log (by linarith [abs_nonneg t]) h1
      _ = Real.log 2 + L := Real.log_mul (by norm_num) (by linarith [abs_nonneg t])
      _ = L + Real.log 2 := by ring
  have hlog_T2 : Real.log (|2 * t| + 3) ≤ L + Real.log 4 := by
    have h1 : |2 * t| + 3 ≤ 4 * (|t| + 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg t]
    calc
      Real.log (|2 * t| + 3) ≤ Real.log (4 * (|t| + 2)) :=
        Real.log_le_log (by linarith [abs_nonneg (2 * t)]) h1
      _ = Real.log 4 + L := Real.log_mul (by norm_num) (by linarith [abs_nonneg t])
      _ = L + Real.log 4 := by ring
  have hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) = (((β - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hc₀_le_eighth : c₀ / L ≤ 1 / 16 := by
      rw [div_le_iff₀ hL_pos]
      dsimp only [c₀]
      nlinarith
    linarith
  have hζ1_zero : zetaOne ρ = 0 := by
    rw [zetaOne_eq_sub_one_mul hρ1, hρ_zero, mul_zero]
  have hz2_re := hz2_bd hη_pos (by linarith) t hρ_mem hζ1_zero
  have hld1_eq : -deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I) =
      -logDeriv zetaOne (σ₀ + t * I) + ((σ₀ + t * I) - 1)⁻¹ := by
    have h := replayedZeroFreeRegionLogDeriv_riemannZeta_eq_zetaOne hs1_ne
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa [σ₀] using hσ₀_gt1))
    rw [show -deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I) =
      -logDeriv riemannZeta (σ₀ + t * I) by simp [logDeriv_apply]; ring, h]
    ring
  have hinv1_re : (((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹).re ≤ 1 / (17 * η) := by
    have hsub : (σ₀ : ℂ) + (t : ℂ) * I - 1 = (η : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp [σ₀]
    rw [hsub, replayedZeroFreeRegionRe_inv_add_mul_I]
    have hden : 17 * η ^ 2 ≤ η ^ 2 + t ^ 2 := by
      have htsq : 16 * η ^ 2 ≤ t ^ 2 := by
        have hsq := sq_le_sq' (by linarith : -|t| ≤ 4 * η) ht_ge_4η
        rw [sq_abs] at hsq
        linarith
      linarith
    calc
      η / (η ^ 2 + t ^ 2) ≤ η / (17 * η ^ 2) :=
        div_le_div_of_nonneg_left hη_pos.le (by positivity) hden
      _ = 1 / (17 * η) := by
          have hne : η ≠ 0 := hη_pos.ne'
          field_simp [hne]
  have hsub_rho_re : (((((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹).re) = 1 / (σ₀ - β) := by
    have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((σ₀ - β : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [σ₀, β, t]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hterm2 : (-deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I)).re ≤
      8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 2) +
        1 / (17 * η) - 1 / (σ₀ - β) := by
    rw [hld1_eq, Complex.add_re, Complex.neg_re]
    have h1 : 8 * (Real.log (C_z2 / η ^ 2) + 2 * Real.log (|t| + 3)) ≤
        8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 2) := by
      have ha := hlog_sub C_z2 hC_z2 (le_max_right _ _)
      linarith [hlog_T1]
    rw [hsub_rho_re, show (1 + η : ℝ) = σ₀ from rfl] at hz2_re
    have hinv1' : (((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹).re ≤ 1 / (17 * η) := hinv1_re
    linarith [hz2_re, h1, hinv1']
  have hz1_re := hz1_bd hη_pos (by linarith) (2 * t)
  have hld2_eq : -deriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) /
      riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) =
      -logDeriv zetaOne (σ₀ + ((2 * t : ℝ) : ℂ) * I) +
        ((σ₀ + ((2 * t : ℝ) : ℂ) * I) - 1)⁻¹ := by
    have h := replayedZeroFreeRegionLogDeriv_riemannZeta_eq_zetaOne hs2_ne
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa [σ₀] using hσ₀_gt1))
    rw [show -deriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) /
        riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) =
      -logDeriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) by simp [logDeriv_apply]; ring, h]
    ring
  have hinv2_re : (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re ≤ 1 / (65 * η) := by
    have hsub : (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1 = (η : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [σ₀]
    rw [hsub, replayedZeroFreeRegionRe_inv_add_mul_I]
    have hden : 65 * η ^ 2 ≤ η ^ 2 + (2 * t) ^ 2 := by
      have htsq : 16 * η ^ 2 ≤ t ^ 2 := by
        have hsq := sq_le_sq' (by linarith : -|t| ≤ 4 * η) ht_ge_4η
        rw [sq_abs] at hsq
        linarith
      linarith
    calc
      η / (η ^ 2 + (2 * t) ^ 2) ≤ η / (65 * η ^ 2) :=
        div_le_div_of_nonneg_left hη_pos.le (by positivity) hden
      _ = 1 / (65 * η) := by
          have hne : η ≠ 0 := hη_pos.ne'
          field_simp [hne]
  have hterm3 : (-deriv riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I) /
      riemannZeta (σ₀ + ((2 * t : ℝ) : ℂ) * I)).re ≤
      8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 4) +
        1 / (65 * η) := by
    rw [hld2_eq, Complex.add_re, Complex.neg_re]
    have h1 : 8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|2 * t| + 3)) ≤
        8 * (2 * Real.log ((Real.sqrt C_max + 1) / δ) + 4 * L + 2 * Real.log 4) := by
      have ha := hlog_sub C_z1 hC_z1 (le_max_left _ _)
      linarith [hlog_T2]
    rw [show (1 + η : ℝ) = σ₀ from rfl] at hz1_re
    have hinv2' : (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re ≤ 1 / (65 * η) := hinv2_re
    linarith [hz1_re, h1, hinv2']
  have hmul3 : 3 * (1 / η) = 3 / η := by ring
  have hmul4 : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
  have hmul4_17 : 4 * (1 / (17 * η)) = 4 / (17 * η) := by ring
  have h_rearrange : 4 / (σ₀ - β) ≤ 3 / η + 3 * C_zeta + 4 / (17 * η) + 1 / (65 * η) +
      80 * Real.log ((Real.sqrt C_max + 1) / δ) + 160 * L + 64 * Real.log 2 + 16 * Real.log 4 := by
    linarith [h341, hterm1, hterm2, hterm3, hmul3, hmul4, hmul4_17]
  exact zeta_zeroFreeRegion_contradiction rfl rfl rfl rfl hC_zeta hC_max hL_ge hδ_pos hδ_K hδ_log
    hre1 hρ_re h_rearrange

lemma replayedZeroFreeRegionLog_408_div_eta_le {q : ℕ} [NeZero q] (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
    let η : ℝ := δ / L
    Real.log (408 / η) ≤ Real.log (408 / δ) + L ∧
      Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ L + Real.log 2 := by
  intro L η
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqt : 2 ≤ (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL_le : L ≤ (q : ℝ) * (|t| + 2) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h1 : 408 / η ≤ (408 / δ) * ((q : ℝ) * (|t| + 2)) := by
    have heq : 408 / η = (408 / δ) * L := by
      dsimp only [η]
      have hδ_ne : δ ≠ 0 := hδ.ne'
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp [hδ_ne, hL_ne]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hL_le (by positivity)
  have hpart1 : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by dsimp only [η]; positivity) h1
      _ = Real.log (408 / δ) + L :=
        Real.log_mul (by positivity) (by positivity)
  have h2 : (q : ℝ) * (|2 * t| + 2) ≤ 2 * ((q : ℝ) * (|t| + 2)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg t]
  have hpart2 : Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ L + Real.log 2 := by
    calc
      Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ Real.log (2 * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by positivity) h2
      _ = Real.log 2 + L := Real.log_mul (by norm_num) (by positivity)
      _ = L + Real.log 2 := by ring
  exact ⟨hpart1, hpart2⟩

end ClassicalZeroFreeRegion

end AnalyticNumberTheory.DirichletLFunctions
